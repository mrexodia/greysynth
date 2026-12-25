(**************************************************************************)
(*  This file is part of BINSEC.                                          *)
(*                                                                        *)
(*  Copyright (C) 2026-2027                                               *)
(*    CEA (Commissariat à l'énergie atomique et aux énergies              *)
(*         alternatives)                                                  *)
(*                                                                        *)
(*  You can redistribute it and/or modify it under the terms of the GNU   *)
(*  Lesser General Public License as published by the Free Software       *)
(*  Foundation, version 2.1.                                              *)
(*                                                                        *)
(*  It is distributed in the hope that it will be useful,                 *)
(*  but WITHOUT ANY WARRANTY; without even the implied warranty of        *)
(*  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the         *)
(*  GNU Lesser General Public License for more details.                   *)
(*                                                                        *)
(*  See the GNU Lesser General Public License version 2.1                 *)
(*  for more details (enclosed in the file licenses/LGPLv2.1).            *)
(*                                                                        *)
(**************************************************************************)

(* The main GreySynth file

It runs the enabled passes in order -- OES, fast_simplify, global synthesis,
CHS -- then a final OES clean-up, and checks equivalence against the ground
truth.

*)

open Greysynth_utils.Utils
open Logging
open Config
open Oes
open Synthesis

(* Helper that checks equiv of [e] if ground truth is set AND check_equiv is
   enabled *)
let check_equiv gt ~tag (verdict : equiv_t ref) e =
  match gt with
  | Some _ when !c_check_equiv && !g_has_timedout -> verdict := Timeout
  | Some gt when !c_check_equiv ->
      (try
         check_timeout ();
         let result, time, _ = are_equivalent e gt (Some !c_equiv_timeout) in
         verdict := result;
         _log_dim tag "equiv=%s (%.2fs)" (equiv_to_str result) time;
         check_timeout ()
       with Timeout_exception ->
         g_has_timedout := true;
         verdict := Timeout)
  | _ -> verdict := Disabled

let run_normalization ?deadline expression =
  if not !c_normalization_portfolio then Normalization.run ?deadline expression
  else
    let configured = !c_ac_normalization in
    Fun.protect
      ~finally:(fun () -> c_ac_normalization := configured)
      (fun () ->
        let proof = !(Rewrite.journal) in
        let restore state =
          match proof, state with
          | Some builder, Some checkpoint -> Rewrite_proof.restore builder checkpoint
          | _ -> ()
        in
        let initial = Option.map Rewrite_proof.checkpoint proof in
        let initial_cache = Rewrite.checkpoint_caches () in
        c_ac_normalization := false;
        let baseline = Normalization.run ?deadline expression in
        let baseline_proof = Option.map Rewrite_proof.checkpoint proof in
        let baseline_cache = Rewrite.checkpoint_caches () in
        if !g_has_timedout then baseline
        else (
          restore initial;
          Rewrite.restore_caches initial_cache;
          c_ac_normalization := true;
          let alternative = Normalization.run ?deadline expression in
          let alternative_proof = Option.map Rewrite_proof.checkpoint proof in
          let alternative_cache = Rewrite.checkpoint_caches () in
          let baseline_cost = size_of_expr baseline
          and alternative_cost = size_of_expr alternative in
          let choose_alternative =
            alternative_cost < baseline_cost
            || (alternative_cost = baseline_cost
                && Sexpr.Expr.compare alternative baseline < 0)
          in
          let selected_proof =
            if choose_alternative then alternative_proof else baseline_proof
          in
          restore selected_proof;
          Rewrite.restore_caches
            (if choose_alternative then alternative_cache else baseline_cache);
          if choose_alternative then alternative else baseline))

(* One OES pass, without the logging and stats of [oes_with_logs]. *)
let oes_quiet e = fst (linear_simplify e)

let run_cleanup ?(whole = true) expression =
  let standard expression =
    let expression =
      if !c_normalization && not !g_has_timedout then run_normalization expression
      else expression
    in
    let expression =
      if !c_oes && not !g_has_timedout then oes_quiet expression else expression
    in
    let expression =
      if not !g_has_timedout then
        match Normalization.nonlinear_product_identity_candidate expression with
        | Some (candidate, equalities, linear_mba_equalities,
                semilinear_mba_equalities, ring_equalities)
          when Rewrite.accepts_compositional ~pass:"cleanup-product-peel"
                 ~equalities ~ring_equalities ~linear_mba_equalities
                 ~semilinear_mba_equalities expression candidate -> candidate
        | _ -> expression
      else expression
    in
    let size = size_of_expr expression in
    if not !g_has_timedout && size >= 9 && size <= 256 then
      match Normalization.probe_opaque_atoms size_of_expr expression with
      | Some candidate ->
          let accepted =
            Rewrite.accepts_compositional ~pass:"cleanup-opaque-linear"
              ~equalities:[] ~linear_mba_equalities:[ expression, candidate ]
              expression candidate
            || Rewrite.accepts_compositional ~pass:"cleanup-opaque-semilinear"
                 ~equalities:[]
                 ~semilinear_mba_equalities:[ expression, candidate ]
                 expression candidate
            || Rewrite.accepts ~timeout:0.70 ~pass:"cleanup-opaque"
                 expression candidate
          in
          if accepted then candidate else expression
      | None -> expression
    else expression
  in
  if whole && !c_egraph_extraction && not !g_has_timedout then
    let producer_cache = Rewrite.checkpoint_caches () in
    let result = Egraph.optimize expression in
    Rewrite.restore_caches producer_cache;
    standard (if Egraph.fell_back () then expression else result)
  else standard expression

(* Synthesis at increasing horizons (2 .. depth), with an OES pass after
   each horizon when OES is enabled. Updates [best] after every horizon, so a
   timeout keeps validated rewrites from the current partial horizon too. *)
let chs gt best =
  c_current_mode_is_global := false;
  let start = Unix.gettimeofday () in
  let horizon = ref 2 in
  while
    not !g_has_timedout
    && !horizon <= depth_of_expr !best
    && (!c_chs_max_horizon = 0 || !horizon <= !c_chs_max_horizon)
  do
    try
      check_timeout ();
      let before = size_of_expr !best in
      best := simplify_with_horizon !horizon !c_synthesis_timeout !c_synthesis_repeat !best;
      if not !g_has_timedout then (
        let remaining =
          if !g_total_timeout <= 0. then infinity
          else !g_total_timeout -. (Unix.gettimeofday () -. !g_start_time)
        in
        if remaining >= 4. then best := run_cleanup !best
        else if !c_oes then (
          best := oes_quiet !best;
          match Normalization.nonlinear_product_identity_candidate !best with
          | Some (candidate, equalities, linear_mba_equalities,
                  semilinear_mba_equalities, ring_equalities)
            when Rewrite.accepts_compositional ~pass:"chs-product-peel"
                   ~equalities ~ring_equalities ~linear_mba_equalities
                   ~semilinear_mba_equalities !best candidate -> best := candidate
          | _ -> ()));
      if size_of_expr !best < before then horizon := 2 else incr horizon
    with Timeout_exception -> g_has_timedout := true
  done;
  let time = Unix.gettimeofday () -. start in
  log_chs_size_after := size_of_expr !best;
  log_chs_time := time;
  check_equiv gt ~tag:"CHS" log_chs_is_equiv !best;
  _log_ok "CHS" "done  size=%d  (%.2fs)" !log_chs_size_after time

type preprocessing_log = {
  linear_size : int;
  linear_simplifications : int;
  linear_vocab : int;
  local_vocab : int;
  linear_time : float;
  normalization_equiv : equiv_t;
  linear_equiv : equiv_t;
  fast_equiv : equiv_t;
  unique_before : (Sample_evaluator.outhash, int) Hashtbl.t;
  unique_after : (Sample_evaluator.outhash, int) Hashtbl.t;
  unique_semantics : int;
}

let snapshot_preprocessing_log () =
  {
    linear_size = !log_linear_size_after;
    linear_simplifications = !log_linear_number_simplifications;
    linear_vocab = !log_linear_vocab_injected;
    local_vocab = !log_local_extend_injected;
    linear_time = !log_linear_time;
    normalization_equiv = !log_normalization_is_equiv;
    linear_equiv = !log_linear_is_equiv;
    fast_equiv = !log_fast_simplify_is_equiv;
    unique_before = Hashtbl.copy log_linear_number_unique_hash_before;
    unique_after = Hashtbl.copy log_linear_number_unique_hash_after;
    unique_semantics = !tmp_uniq_semantic;
  }

let restore_table target source =
  Hashtbl.clear target;
  Hashtbl.iter (Hashtbl.replace target) source

let restore_preprocessing_log snapshot =
  log_linear_size_after := snapshot.linear_size;
  log_linear_number_simplifications := snapshot.linear_simplifications;
  log_linear_vocab_injected := snapshot.linear_vocab;
  log_local_extend_injected := snapshot.local_vocab;
  log_linear_time := snapshot.linear_time;
  log_normalization_is_equiv := snapshot.normalization_equiv;
  log_linear_is_equiv := snapshot.linear_equiv;
  log_fast_simplify_is_equiv := snapshot.fast_equiv;
  restore_table log_linear_number_unique_hash_before snapshot.unique_before;
  restore_table log_linear_number_unique_hash_after snapshot.unique_after;
  tmp_uniq_semantic := snapshot.unique_semantics

let run_preprocessing gt input =
  let best = ref input in
  try
  let oes_done = ref false and root_decidable_fast = ref false in
  let normalization_deadline () =
    if !g_total_timeout <= 0. || not (!c_oes || !c_chs) then None
    else
      let now = Unix.gettimeofday () in
      let remaining = !g_total_timeout -. (now -. !g_start_time) in
      if remaining <= 0. then None
      else
        let ordinary = now +. (0.60 *. remaining) in
        let reserved =
          if !g_total_timeout >= 4. && size_of_expr !best <= 2048
          then !g_start_time +. !g_total_timeout -. 0.85
          else ordinary
        in
        Some (min ordinary reserved)
  in
  let run_oes () =
    if !c_oes && not !oes_done && not !g_has_timedout then (
      best := oes_with_logs !best;
      oes_done := true;
      check_equiv gt ~tag:"OES" log_linear_is_equiv !best)
  in
  let run_root_complementary_slice () =
    match Normalization.complementary_slice_refine_candidate size_of_expr !best with
    | Some (candidate, equalities, ring_equalities)
      when Rewrite.accepts_compositional ~pass:"root-complementary-slice"
             ~equalities ~ring_equalities !best candidate -> best := candidate
    | _ -> ()
  in
  let run_root_complementary_atoms () =
    match Normalization.pair_complementary_atoms size_of_expr !best with
    | Some (candidate, ring_equalities, linear_mba_equalities)
      when Rewrite.accepts_compositional ~pass:"root-complementary-atoms"
             ~equalities:[] ~ring_equalities ~linear_mba_equalities
             !best candidate -> best := candidate
    | _ -> ()
  in
  let run_root_correlated_null () =
    match Normalization.correlated_null_candidate size_of_expr !best with
    | Some (candidate, ring_equalities, linear_mba_equalities)
      when Rewrite.accepts_compositional ~pass:"root-correlated-null"
             ~equalities:[] ~ring_equalities ~linear_mba_equalities
             !best candidate -> best := candidate
    | _ -> ()
  in
  let run_root_partial_linear_sum () =
    (match Normalization.mask_bucket_linear_sum_candidate size_of_expr !best with
    | Some (candidate, ring_equalities, linear_mba_equalities)
      when Rewrite.accepts_compositional ~pass:"root-mask-bucket-linear"
             ~equalities:[] ~ring_equalities ~linear_mba_equalities
             !best candidate -> best := candidate
    | _ -> ());
    match Normalization.partial_linear_sum_candidate size_of_expr !best with
    | Some (candidate, ring_equalities, linear_mba_equalities)
      when Rewrite.accepts_compositional ~pass:"root-partial-linear-sum"
             ~equalities:[] ~ring_equalities ~linear_mba_equalities
             !best candidate -> best := candidate
    | _ -> ()
  in
  let run_root_disjoint_components () =
    match Normalization.disjoint_component_candidate size_of_expr !best with
    | Some candidate
      when Rewrite.accepts_compositional ~pass:"root-disjoint-components"
             ~equalities:[] ~linear_mba_equalities:[ !best, candidate ]
             !best candidate -> best := candidate
    | _ -> ()
  in
  let run_root_linear_group ?(allow_opaque = false) () =
    let bitwise_memo = Sexpr.BvTbl.create 128 in
    let rec contains_bitwise node =
      match Sexpr.BvTbl.find_opt bitwise_memo node with
      | Some result -> result
      | None ->
          let result =
            match node with
            | Sexpr.Expr.Unary { f = Sexpr.Expr.Not; _ }
            | Sexpr.Expr.Binary {
                f = (Sexpr.Expr.And | Sexpr.Expr.Or | Sexpr.Expr.Xor); _ } -> true
            | Sexpr.Expr.Unary { x; _ } -> contains_bitwise x
            | Sexpr.Expr.Binary { x; y; _ } ->
                contains_bitwise x || contains_bitwise y
            | Sexpr.Expr.Ite { c; t; e; _ } ->
                contains_bitwise c || contains_bitwise t || contains_bitwise e
            | _ -> false
          in
          Sexpr.BvTbl.add bitwise_memo node result;
          result
    in
    if size_of_expr !best >= 15
       && dag_size_bounded ~limit:2048 !best <= 2048
       && (Normalization.linear_mba_compatible !best
           || (allow_opaque && contains_bitwise !best))
    then
      let proposals =
        if size_of_expr input <= 512 && contains_bitwise !best then
          Normalization.linear_candidates_with_rings ~max_atoms:8 size_of_expr !best
        else
          Normalization.linear_candidates ~max_atoms:8 size_of_expr !best
          |> List.map (fun candidate -> candidate, [], !best)
      in
      let proposals =
        proposals
        |> List.sort (fun (left, _, _) (right, _, _) ->
               Int.compare (size_of_expr left) (size_of_expr right))
      in
      (match List.find_opt
         (fun (candidate, ring_equalities, rewritten_source) ->
           Rewrite.accepts_compositional ~pass:"root-linear-group"
             ~equalities:[] ~ring_equalities
             ~linear_mba_equalities:[ rewritten_source, candidate ]
             !best candidate)
         proposals
       with
      | Some (candidate, _, _) -> best := candidate
      | None ->
          Normalization.linear_candidates ~max_atoms:8 size_of_expr !best
          |> List.sort (fun left right ->
                 Int.compare (size_of_expr left) (size_of_expr right))
          |> List.find_opt (fun candidate ->
                 Rewrite.accepts_compositional ~pass:"root-linear-group-fallback"
                   ~equalities:[] ~linear_mba_equalities:[ !best, candidate ]
                   !best candidate)
          |> Option.iter (fun candidate -> best := candidate))
  in
  let run_root_semantic_probes ?(max_size = 2048) ?(timeout = 0.80) () =
    let current_size = size_of_expr !best in
    if current_size > max_size
       || dag_size_bounded ~limit:256 !best > 256
    then ()
    else
      let opaque =
        Normalization.probe_opaque_atoms_list ~max_cost:max_size size_of_expr !best
        |> (fun values ->
             let rec take count = function
               | _ when count = 0 -> []
               | [] -> []
               | head :: tail -> head :: take (count - 1) tail
             in take 3 values)
      and small =
        if current_size > 256 then []
        else
          [ Normalization.probe_low_width_exact size_of_expr !best;
            Normalization.probe_semantic_linear_mba size_of_expr !best;
            Normalization.probe_semantic_poly size_of_expr !best ]
          |> List.filter_map Fun.id
      in
      let candidates =
        opaque @ small
        |> List.sort_uniq Sexpr.Expr.compare
        |> List.sort (fun left right ->
               Int.compare (size_of_expr left) (size_of_expr right))
      in
      let rec try_candidates = function
        | [] -> ()
        | candidate :: rest ->
            let accepted =
              Rewrite.accepts_compositional ~pass:"root-semantic-probe-linear"
                ~equalities:[] ~linear_mba_equalities:[ !best, candidate ]
                !best candidate
              || Rewrite.accepts_compositional ~pass:"root-semantic-probe-semilinear"
                   ~equalities:[] ~semilinear_mba_equalities:[ !best, candidate ]
                   !best candidate
              || Rewrite.accepts ~timeout ~pass:"root-semantic-probe" !best candidate
            in
            if not accepted then try_candidates rest
            else (
              best := candidate;
              (match Normalization.nonlinear_product_identity_candidate !best with
              | Some (peeled, equalities, linear_mba_equalities,
                      semilinear_mba_equalities, ring_equalities)
                when Rewrite.accepts_compositional ~pass:"root-probe-product-peel"
                       ~equalities ~ring_equalities ~linear_mba_equalities
                       ~semilinear_mba_equalities !best peeled -> best := peeled
              | _ -> ());
              (match
                 if size_of_expr input <= 16_384
                 then Normalization.semilinear_mba_candidate size_of_expr !best
                 else Normalization.semilinear_mba_candidate_with_atoms size_of_expr !best
               with
              | Some semilinear
                when Rewrite.accepts_compositional ~pass:"root-probe-semilinear"
                       ~equalities:[]
                       ~semilinear_mba_equalities:[ !best, semilinear ]
                       !best semilinear -> best := semilinear
              | _ -> ());
              best := Normalization.dag_bottom_up_simplify ~zero_smt:true !best)
      in
      try_candidates candidates
  in
  let run_root_semilinear () =
    match
      if size_of_expr !best <= 256
      then
        if size_of_expr input <= 16_384
        then Normalization.semilinear_mba_candidate size_of_expr !best
        else Normalization.semilinear_mba_candidate_with_atoms size_of_expr !best
      else None
    with
    | Some candidate ->
        let accepted =
          Rewrite.accepts_compositional ~pass:"root-semilinear-mba"
            ~equalities:[] ~semilinear_mba_equalities:[ !best, candidate ]
            !best candidate
          || Rewrite.accepts ~pass:"root-semilinear-bridge" !best candidate
        in
        if accepted then best := candidate
    | None -> ()
  in
  let nonlinear_memo = Sexpr.BvTbl.create 128 in
  let rec has_nonlinear_product node =
    match Sexpr.BvTbl.find_opt nonlinear_memo node with
    | Some result -> result
    | None ->
        let result =
          match node with
          | Sexpr.Expr.Binary { f = Sexpr.Expr.Mul; x; y; _ }
            when Option.is_none (Normalization.constant_value x)
                 && Option.is_none (Normalization.constant_value y) -> true
          | Sexpr.Expr.Unary { x; _ } -> has_nonlinear_product x
          | Sexpr.Expr.Binary { x; y; _ } ->
              has_nonlinear_product x || has_nonlinear_product y
          | Sexpr.Expr.Ite { c; t; e; _ } ->
              has_nonlinear_product c || has_nonlinear_product t
              || has_nonlinear_product e
          | _ -> false
        in
        Sexpr.BvTbl.add nonlinear_memo node result;
        result
  in
  let run_root_xor_affine_mask () =
    match Normalization.xor_affine_mask_candidate size_of_expr !best with
    | Some candidate
      when Rewrite.accepts_compositional ~pass:"root-xor-affine-mask"
             ~equalities:[] ~semilinear_mba_equalities:[ !best, candidate ]
             !best candidate -> best := candidate
    | _ -> ()
  in
  let run_root_polysim_poly () =
    match Normalization.polysim_poly_mod2w size_of_expr !best with
    | Some (candidate, linear_mba_equalities, equalities, poly_equalities,
            final_linear_equalities)
      when Rewrite.accepts_compositional ~pass:"root-polysim-poly-mod2w"
             ~equalities ~poly_equalities
             ~linear_mba_equalities:(linear_mba_equalities @ final_linear_equalities)
             !best candidate ->
        best := candidate;
        let candidate_size = size_of_expr candidate in
        let no_masks =
          not (Normalization.has_nonuniform_bitwise_constant candidate)
        in
        if candidate_size <= 3
           || (candidate_size <= 20 && no_masks
               && (size_of_expr input >= 1000
                   || has_nonlinear_product candidate))
        then (
          root_decidable_fast := true;
          g_decidable_root_fast := true)
    | _ -> ()
  in
  let run_root_minterm_poly () =
    match
      if size_of_expr !best > 256
         && (size_of_expr !best <= 32_768
             || size_of_expr !best > 1_000_000
             || Sexpr.Expr.sizeof !best <= 32)
      then
        Normalization.nonlinear_poly_candidate
          ~max_cost:(if size_of_expr input <= 16_384 then 16_384 else 2048)
          size_of_expr !best
      else None
    with
    | Some (candidate, linear_mba_equalities, ring_equalities,
            final_linear_equalities)
      when Rewrite.accepts_compositional ~pass:"root-minterm-ring-poly"
             ~equalities:[] ~ring_equalities
             ~linear_mba_equalities:(linear_mba_equalities @ final_linear_equalities)
             !best candidate -> best := candidate
    | _ -> ()
  in
  let early_low_zero expression =
    let rec visit depth node =
      let reduced =
        if size_of_expr node < 32 then None else
        match Normalization.low_zero_algebra_candidate_decomposed size_of_expr node with
        | Some (candidate, equalities, linear_mba_equalities, ring_equalities)
          when Rewrite.accepts_compositional ~timeout:0.25
                 ~pass:"early-low-zero-algebra" ~equalities
                 ~linear_mba_equalities ~ring_equalities
                 node candidate -> Some candidate
        | _ -> None
      in
      match reduced with Some candidate->candidate|None when depth<2->
        (match node with
        | Sexpr.Expr.Binary { f=(Sexpr.Expr.Xor|Sexpr.Expr.Plus|Sexpr.Expr.Minus as f);x;y;_ }->
            Sexpr.Expr.binary f(visit(depth+1)x)(visit(depth+1)y)
        | _->node)
      |None->node
    in visit 0 expression
  in
  let early_borrow_and_poly expression =
    let rec has_borrow_term=function
      |Sexpr.Expr.Binary { f=(Sexpr.Expr.Plus|Sexpr.Expr.Minus);x;y;_ }->
          has_borrow_term x||has_borrow_term y
      |Sexpr.Expr.Unary { f=Sexpr.Expr.Minus;x;_ }->has_borrow_term x
      |Sexpr.Expr.Binary { f=Sexpr.Expr.Mul;x;y;_ }->
          let scaled coefficient body=match coefficient,body with
            |Sexpr.Expr.Cst value,Sexpr.Expr.Binary { f=Sexpr.Expr.And;_ }->
                Z.equal(Bitvector.value_of value)(Z.of_int 2)
                ||Z.equal(Bitvector.value_of value)
                    (Z.sub(Z.shift_left Z.one(Sexpr.Expr.sizeof body))(Z.of_int 2))
            |_ ->false in scaled x y||scaled y x
      |_ ->false in
    let rec visit depth node =
      if size_of_expr node<256 then node else
      let current=ref node and borrow_changed=ref false in
      (match node with
      |Sexpr.Expr.Binary { f=(Sexpr.Expr.Plus|Sexpr.Expr.Minus);_ }
        when has_borrow_term node->
       (match Normalization.compound_borrow_candidate size_of_expr !current with
      |Some(candidate,ring_equalities,linear_mba_equalities)
        when Rewrite.accepts_compositional ~pass:"early-compound-borrow"
               ~equalities:[] ~ring_equalities ~linear_mba_equalities
               !current candidate->current:=candidate;borrow_changed:=true
       |_ ->())
      |_ ->());
      if !borrow_changed&&size_of_expr !current>=512 then
        (match Normalization.deep_opaque_ring_polynomial_candidate size_of_expr !current with
        |Some(candidate,linear_mba_equalities,ring_equalities)
          when Rewrite.accepts_compositional ~pass:"early-opaque-ring-polynomial"
                 ~equalities:[] ~linear_mba_equalities ~ring_equalities
                 !current candidate->current:=candidate
        |_ ->());
      if not(Sexpr.Expr.is_equal !current node)||depth>=1 then !current else
      match node with
      |Sexpr.Expr.Binary { f=Sexpr.Expr.Xor as f;x;y;_ }->
          Sexpr.Expr.binary f(visit(depth+1)x)(visit(depth+1)y)
      |_ ->node
    in visit 0 expression
  in
  if not !g_has_timedout then (
    best:=early_low_zero !best;
    best:=early_borrow_and_poly !best;
    if size_of_expr !best>=512 then
      match Normalization.deep_opaque_ring_polynomial_candidate size_of_expr !best with
      |Some(candidate,linear_mba_equalities,ring_equalities)
        when dag_size_bounded ~limit:4096 candidate <= dag_size_bounded ~limit:4096 !best
             && Rewrite.accepts_compositional ~pass:"early-root-opaque-ring-polynomial"
               ~equalities:[] ~linear_mba_equalities ~ring_equalities
               !best candidate->best:=candidate
      |_ ->());
  if !c_oes && size_of_expr !best > 100_000
     && List.length (Sample_evaluator.variables_of_expr !best) <= 2
     && dag_size_bounded ~limit:2048 !best <= 2048
     && not !g_has_timedout
  then (
    g_branch_deadline := Some (Unix.gettimeofday () +. 1.5);
    best := fst (linear_simplify ~seed:false !best);
    g_branch_deadline := None;
    if !g_has_timedout
       && (!g_total_timeout <= 0.
           || Unix.gettimeofday () -. !g_start_time < !g_total_timeout)
    then g_has_timedout := false);
  if size_of_expr !best > 1024
     && dag_size_bounded ~limit:4096 !best <= 4096
     && not !g_has_timedout
  then best := Normalization.dag_constant_cast_simplify !best;
  let has_cast expression =
    let seen = Sexpr.BvTbl.create 128 in
    let rec visit node =
      if Sexpr.BvTbl.mem seen node then false
      else (
        Sexpr.BvTbl.add seen node ();
        match node with
        | Sexpr.Expr.Unary { f = (Sexpr.Expr.Uext _ | Sexpr.Expr.Sext _
                                  | Sexpr.Expr.Restrict _); _ } -> true
        | Sexpr.Expr.Unary { x; _ } -> visit x
        | Sexpr.Expr.Binary { x; y; _ } -> visit x || visit y
        | Sexpr.Expr.Ite { c; t; e; _ } -> visit c || visit t || visit e
        | _ -> false)
    in visit expression
  in
  if not !g_has_timedout && size_of_expr !best <= 1024 && has_cast !best then
    best := Normalization.dag_constant_cast_simplify !best;
  let run_root_gf2_masked_xor ~pass () =
    let original = !best in
    if size_of_expr original > 65_536
       || dag_size_bounded ~limit:8192 original > 8192
    then () else
    let attempt source rebuild =
      match Normalization.gf2_masked_xor_candidate_with_bridges size_of_expr source with
      | Some (candidate, ring_equalities, linear_mba_equalities, rewritten_source) ->
          let full = rebuild candidate in
          if Rewrite.accepts_compositional ~pass ~equalities:[]
               ~ring_equalities ~linear_mba_equalities
               ~semilinear_mba_equalities:[ rewritten_source, candidate ]
               original full
          then (best := full; true) else false
      | None -> false
    in
    if not (attempt original Fun.id) then
      let children = match original with
        | Sexpr.Expr.Unary { f; x; _ } -> [ x, (fun value -> Sexpr.Expr.unary f value) ]
        | Sexpr.Expr.Binary { f = (Sexpr.Expr.Plus | Sexpr.Expr.Minus | Sexpr.Expr.Mul as f); x; y; _ } ->
            [ x, (fun value -> Sexpr.Expr.binary f value y);
              y, (fun value -> Sexpr.Expr.binary f x value) ]
        | _ -> []
      in
      ignore (List.find_opt (fun (child, rebuild) ->
          size_of_expr child >= 128 && attempt child rebuild) children)
  in
  run_root_gf2_masked_xor ~pass:"root-gf2-masked-xor" ();
  if size_of_expr !best > 512 && size_of_expr !best <= 16_384
     && not (Normalization.has_bitwise_operator !best)
     && not !g_has_timedout
  then
    (match Normalization.reduce_modular_polynomial size_of_expr !best with
    | Some (candidate, equalities, poly_equalities)
      when Rewrite.accepts_compositional ~pass:"early-pure-poly"
             ~equalities ~poly_equalities !best candidate -> best := candidate
    | _ -> ());
  let early_dag_size = dag_size_bounded ~limit:4096 !best in
  if size_of_expr !best > 512
     && early_dag_size <= 4096
     && not !g_has_timedout
  then (
    let shared = size_of_expr !best > 8 * early_dag_size in
    let rec has_product_of_linear_mbas depth node =
      if depth > 8 then false
      else
        match node with
        | Sexpr.Expr.Binary { f = Sexpr.Expr.Mul; x; y; _ }
          when size_of_expr x >= 15 && size_of_expr x <= 512
               && size_of_expr y >= 15 && size_of_expr y <= 512 -> true
        | Sexpr.Expr.Unary { x; _ } -> has_product_of_linear_mbas (depth + 1) x
        | Sexpr.Expr.Binary { x; y; _ } ->
            has_product_of_linear_mbas (depth + 1) x
            || has_product_of_linear_mbas (depth + 1) y
        | Sexpr.Expr.Ite { c; t; e; _ } ->
            has_product_of_linear_mbas (depth + 1) c
            || has_product_of_linear_mbas (depth + 1) t
            || has_product_of_linear_mbas (depth + 1) e
        | _ -> false
    in
    let bitwise_memo = Sexpr.BvTbl.create 128 and bitwise_visits = ref 0 in
    let rec contains_bitwise node =
      if !bitwise_visits >= 16 then false
      else
        match Sexpr.BvTbl.find_opt bitwise_memo node with
        | Some result -> result
        | None ->
            incr bitwise_visits;
            let result =
              match node with
              | Sexpr.Expr.Unary { f = Sexpr.Expr.Not; _ }
              | Sexpr.Expr.Binary {
                  f = (Sexpr.Expr.And | Sexpr.Expr.Or | Sexpr.Expr.Xor); _ } -> true
              | Sexpr.Expr.Unary { x; _ } -> contains_bitwise x
              | Sexpr.Expr.Binary { x; y; _ } ->
                  contains_bitwise x || contains_bitwise y
              | Sexpr.Expr.Ite { c; t; e; _ } ->
                  contains_bitwise c || contains_bitwise t || contains_bitwise e
              | _ -> false
            in
            Sexpr.BvTbl.add bitwise_memo node result;
            result
    in
    let exposed_product =
      not shared && size_of_expr !best <= 16_384 && contains_bitwise !best
      && has_product_of_linear_mbas 0 !best
    in
    let local_budget =
      if shared then 1.5
      else if Normalization.has_bitwise_operator !best
              && not (Normalization.linear_mba_compatible !best) then 1.2
      else if exposed_product then 1.0 else 0.0 in
    let local_deadline = Unix.gettimeofday () +. local_budget in
    let rounds = ref 0 and improving = ref true in
    while !rounds < 12 && !improving && not !g_has_timedout
          && Unix.gettimeofday () < local_deadline do
      incr rounds;
      let before_size = size_of_expr !best
      and before_dag = dag_size_of_expr !best in
      best := Normalization.dag_bottom_up_simplify
          ~zero_smt:true ~minimal:(before_size > 32_768)
          ~deadline:local_deadline !best;
      let after_size = size_of_expr !best and after_dag = dag_size_of_expr !best in
      improving := after_size < before_size || after_dag < before_dag
    done);
  run_root_gf2_masked_xor ~pass:"post-dag-gf2-masked-xor" ();
  let run_small_dag () =
    if not !g_has_timedout && size_of_expr !best >= 15
       && size_of_expr !best <= 512
       && dag_size_bounded ~limit:512 !best <= 512
       && not (Normalization.linear_mba_compatible !best)
    then (
      let deadline = Unix.gettimeofday () +. 0.25 in
      let rounds = ref 0 and changing = ref true in
      while !rounds < 4 && !changing && Unix.gettimeofday () < deadline do
        incr rounds;
        let before = !best and before_size = size_of_expr !best in
        best := Normalization.dag_bottom_up_simplify ~zero_smt:true
            ~minimal:false ~deadline !best;
        changing := size_of_expr !best < before_size
                    || not (Sexpr.Expr.is_equal !best before)
      done)
  in
  if List.length (Sample_evaluator.variables_of_expr !best) <= 8 then
    run_small_dag ();
  run_root_minterm_poly ();
  run_root_partial_linear_sum ();
  run_root_semilinear ();
  run_root_xor_affine_mask ();
  run_root_polysim_poly ();
  if !root_decidable_fast then !best else (
  run_root_disjoint_components ();
  if size_of_expr !best <= 10_000
     || size_of_expr !best < size_of_expr input / 4
  then run_root_linear_group
      ~allow_opaque:(size_of_expr !best <= 10_000) ();
  run_root_complementary_slice ();
  run_root_complementary_atoms ();
  run_root_correlated_null ();
  let input_dag_size = dag_size_of_expr !best in
  let narrow_divrem =
    let memo = Sexpr.BvTbl.create 64 in
    let rec visit node =
      match Sexpr.BvTbl.find_opt memo node with
      | Some result -> result
      | None ->
          let result = match node with
            | Sexpr.Expr.Binary {
                f = (Sexpr.Expr.Udiv | Sexpr.Expr.Sdiv | Sexpr.Expr.Umod | Sexpr.Expr.Smod);
                _ } when Sexpr.Expr.sizeof node <= 8 -> true
            | Sexpr.Expr.Unary { x; _ } -> visit x
            | Sexpr.Expr.Binary { x; y; _ } -> visit x || visit y
            | Sexpr.Expr.Ite { c; t; e; _ } -> visit c || visit t || visit e
            | _ -> false
          in Sexpr.BvTbl.add memo node result; result
    in visit !best
  in
  if (size_of_expr !best > 256 || input_dag_size > 128 || narrow_divrem)
     && input_dag_size <= 2048
  then (
    let giant = size_of_expr !best > 100_000 in
    let maximum_rounds = if giant then 12 else 4
    and local_deadline = Unix.gettimeofday () +. (if giant then 4.0 else 10.) in
    let rounds = ref 0 and improving = ref true in
    while !rounds < maximum_rounds && !improving && not !g_has_timedout
          && Unix.gettimeofday () < local_deadline do
      incr rounds;
      let before_size = size_of_expr !best
      and before_dag = dag_size_of_expr !best in
      best :=
        Normalization.dag_bottom_up_simplify ~minimal:(before_size > 32_768)
          ~zero_smt:false ~smt_budget:1.0 ~deadline:local_deadline !best;
      let after_size = size_of_expr !best and after_dag = dag_size_of_expr !best in
      improving := after_size < before_size || after_dag < before_dag
    done);
  if !c_oes && size_of_expr !best > 100_000
     && List.length (Sample_evaluator.variables_of_expr !best) > 2
     && dag_size_bounded ~limit:2048 !best <= 2048
     && not !g_has_timedout
  then (
    let before = !best and deadline = Unix.gettimeofday () +. 0.5 in
    g_branch_deadline := Some deadline;
    let candidate = fst (linear_simplify ~seed:false !best) in
    if size_of_expr candidate < size_of_expr before then best := candidate;
    g_branch_deadline := None;
    if !g_has_timedout
       && (!g_total_timeout <= 0.
           || Unix.gettimeofday () -. !g_start_time < !g_total_timeout)
    then g_has_timedout := false);
  run_root_complementary_slice ();
  run_root_complementary_atoms ();
  run_root_correlated_null ();
  run_root_semilinear ();
  run_root_xor_affine_mask ();
  run_root_polysim_poly ();
  run_root_minterm_poly ();
  run_root_partial_linear_sum ();
  run_root_disjoint_components ();
  run_root_semantic_probes ();
  if not !g_has_timedout && dag_size_of_expr !best <= 4096 then
    best := semantic_dag_cse_pass !best;
  (match
     if size_of_expr !best >= 200
     then Normalization.reduce_modular_polynomial size_of_expr !best
     else None
   with
  | Some (candidate, equalities, poly_equalities)
    when Rewrite.accepts_compositional ~pass:"root-poly-mod2w"
           ~equalities ~poly_equalities !best candidate -> best := candidate
  | _ -> ());
  (match !evaluator.is_node_constant !best with
  | Some value when (!c_oes || !c_normalization) && size_of_expr !best > 1 ->
      let candidate = Sexpr.Expr.constant value in
      if Rewrite.accepts ~pass:"root-constant" !best candidate then best := candidate
  | _ -> ());
  run_root_linear_group ();
  if size_of_expr !best > 768 then run_oes ();
  if not !g_has_timedout && size_of_expr !best >= 9
     && size_of_expr !best <= 2048
     && dag_size_bounded ~limit:256 !best <= 256
  then run_root_semantic_probes ();
  let standard () =
    let preserve_large_dag_budget =
      dag_size_of_expr input > 768 && !oes_done && dag_size_of_expr !best > 768
    in
    if !c_normalization && not preserve_large_dag_budget && not !g_has_timedout then (
      best := run_normalization ?deadline:(normalization_deadline ()) !best;
      check_equiv gt ~tag:"normalization" log_normalization_is_equiv !best);
    if size_of_expr !best > 7 then run_small_dag ();
    if not !g_has_timedout && size_of_expr !best >= 9
       && size_of_expr !best <= 1024
    then run_root_semantic_probes ~max_size:1024 ~timeout:0.75 ();
    run_oes ()
  in
  if !c_egraph_extraction && size_of_expr !best > 128
     && not !g_has_timedout then (
    let before = !best in
    best := Egraph.optimize !best;
    if Egraph.fell_back () || Sexpr.Expr.is_equal !best before then (
      let configured_ac = !c_ac_normalization in
      Fun.protect
        ~finally:(fun () -> c_ac_normalization := configured_ac)
        (fun () -> c_ac_normalization := false; standard ()))
    else check_equiv gt ~tag:"egraph" log_normalization_is_equiv !best)
  else standard ();
  if size_of_expr !best <= 256 && not !g_has_timedout then
    (match Normalization.ring_polynomial_candidate size_of_expr !best with
    | Some candidate
      when Rewrite.accepts_compositional ~pass:"final-ring-polish"
             ~equalities:[] ~ring_equalities:[ !best, candidate ]
             !best candidate -> best := candidate
    | _ -> ());
  (* This relational extension is not part of the CCS'26 paper. *)
  if !c_fast_simplify && not !g_has_timedout then (
    best := fast_simplify_with_logs !best;
    check_equiv gt ~tag:"fast_simplify" log_fast_simplify_is_equiv !best);
  !best)
  with Timeout_exception ->
    g_has_timedout := true;
    !best

let run_preprocessing_portfolio gt input =
  if not !c_preprocessing_portfolio then run_preprocessing gt input
  else
    let configured_ac = !c_ac_normalization in
    let configured_normalization_portfolio = !c_normalization_portfolio in
    let configured_oracle = !c_mba_oracle in
    let proof = !(Rewrite.journal) in
    let proof_initial = Option.map Rewrite_proof.checkpoint proof in
    let cache_initial = Rewrite.checkpoint_caches () in
    let log_initial = snapshot_preprocessing_log () in
    let restore_proof = function
      | Some checkpoint -> Option.iter (fun builder -> Rewrite_proof.restore builder checkpoint) proof
      | None -> ()
    in
    Fun.protect
      ~finally:(fun () ->
        c_ac_normalization := configured_ac;
        c_normalization_portfolio := configured_normalization_portfolio;
        c_mba_oracle := configured_oracle)
      (fun () ->
        c_ac_normalization := false;
        c_normalization_portfolio := false;
        c_mba_oracle := "none";
        let baseline = run_preprocessing gt input in
        let baseline_log = snapshot_preprocessing_log () in
        let baseline_proof = Option.map Rewrite_proof.checkpoint proof in
        let baseline_cache = Rewrite.checkpoint_caches () in
        if !g_has_timedout then baseline
        else (
          restore_preprocessing_log log_initial;
          restore_proof proof_initial;
          Rewrite.restore_caches cache_initial;
          c_ac_normalization := configured_ac;
          c_normalization_portfolio := configured_normalization_portfolio;
          c_mba_oracle := configured_oracle;
          let experimental = run_preprocessing gt input in
          let experimental_log = snapshot_preprocessing_log () in
          let experimental_proof = Option.map Rewrite_proof.checkpoint proof in
          let experimental_cache = Rewrite.checkpoint_caches () in
          let choose_experimental =
            size_of_expr experimental < size_of_expr baseline
            || (size_of_expr experimental = size_of_expr baseline
                && Sexpr.Expr.compare experimental baseline < 0)
          in
          restore_preprocessing_log
            (if choose_experimental then experimental_log else baseline_log);
          restore_proof
            (if choose_experimental then experimental_proof else baseline_proof);
          Rewrite.restore_caches
            (if choose_experimental then experimental_cache else baseline_cache);
          if choose_experimental then experimental else baseline))

let select_pipeline_branches ~run_a ~run_b input =
  let proof = !(Rewrite.journal) in
  let proof_initial = Option.map Rewrite_proof.checkpoint proof in
  let cache_initial = Rewrite.checkpoint_caches () in
  let log_initial = snapshot_preprocessing_log () in
  let timeout_initial = !g_has_timedout in
  let restore_proof = function
    | Some checkpoint ->
        Option.iter (fun builder -> Rewrite_proof.restore builder checkpoint) proof
    | None -> ()
  in
  let snapshot result =
    (result, Option.map Rewrite_proof.checkpoint proof,
     Rewrite.checkpoint_caches (), snapshot_preprocessing_log (), !g_has_timedout)
  in
  let restore (result, proof_state, cache, log, timedout) =
    restore_proof proof_state;
    Rewrite.restore_caches cache;
    restore_preprocessing_log log;
    g_has_timedout := timedout;
    result
  in
  let branch_a = run_a input in
  let state_a = snapshot branch_a in
  if size_of_expr branch_a <= 5 || !g_has_timedout then branch_a
  else (
    restore_proof proof_initial;
    Rewrite.restore_caches cache_initial;
    restore_preprocessing_log log_initial;
    g_has_timedout := timeout_initial;
    let branch_b = run_b input in
    let state_b = snapshot branch_b in
    let choose_b =
      size_of_expr branch_b < size_of_expr branch_a
      || (size_of_expr branch_b = size_of_expr branch_a
          && Sexpr.Expr.compare branch_b branch_a < 0)
    in
    restore (if choose_b then state_b else state_a))

let global_timeout_expired () =
  !g_total_timeout > 0.
  && Unix.gettimeofday () -. !g_start_time >= !g_total_timeout

let run_pipeline_portfolio gt input =
  if not !c_pipeline_portfolio then run_preprocessing_portfolio gt input
  else
    let configured_egraph = !c_egraph_extraction in
    Fun.protect
      ~finally:(fun () ->
        c_egraph_extraction := configured_egraph;
        g_branch_deadline := None)
      (fun () ->
        let run_branch ~egraph ~oes_first ~deadline input =
          c_egraph_extraction := egraph;
          g_branch_deadline := deadline;
          let result =
            try
              let input =
                if oes_first && !c_oes && not !g_has_timedout
                then oes_with_logs input else input
              in
              run_preprocessing gt input
            with Timeout_exception -> g_has_timedout := true; input
          in
          g_branch_deadline := None;
          (* OES, normalization and e-graph retain validated partial work by
             setting the shared timeout flag. A branch-local expiration must
             not suppress the other branch or the remainder of the pipeline. *)
          if !g_has_timedout && not (global_timeout_expired ()) then
            g_has_timedout := false;
          result
        in
        let run_a input =
          let deadline =
            if !g_total_timeout <= 0. then None
            else
              let now = Unix.gettimeofday () in
              let remaining = !g_total_timeout -. (now -. !g_start_time) in
              if remaining <= 0. then Some now
              else Some (now +. (0.55 *. remaining))
          in
          run_branch ~egraph:true ~oes_first:false ~deadline input
        and run_b input =
          run_branch ~egraph:false ~oes_first:true ~deadline:None input
        in
        let result = select_pipeline_branches ~run_a ~run_b input in
        if global_timeout_expired () then g_has_timedout := true;
        result)

(* Run preprocessing, then the enabled synthesis passes. Traversals retain
   validated partial results when the budget expires. *)
let run_passes gt obf =
  let best = ref obf in
  (try
     best := run_pipeline_portfolio gt !best;
     if !c_global_synthesis && not !g_has_timedout && not !g_decidable_root_fast then (
       c_current_mode_is_global := true;
       best := simplify_global !c_synthesis_timeout !c_synthesis_repeat !best;
       check_equiv gt ~tag:"global" log_global_is_equiv !best);
     if !c_chs && not !g_has_timedout && not !g_decidable_root_fast then chs gt best
   with Timeout_exception ->
     g_has_timedout := true;
     _log_warn "greysynth" "timeout reached");
  if size_of_expr !best >= 3 && size_of_expr !best <= 256
     && dag_size_bounded ~limit:256 !best <= 256
  then (
    let saved_timeout = !g_has_timedout and saved_total = !g_total_timeout
    and saved_branch = !g_branch_deadline in
    Fun.protect
      ~finally:(fun () ->
        g_has_timedout := saved_timeout;
        g_total_timeout := saved_total;
        g_branch_deadline := saved_branch)
      (fun () ->
        g_has_timedout := false;
        g_total_timeout := 0.;
        g_branch_deadline := None;
        let deadline = Unix.gettimeofday () +. 1.00 in
        let rounds = ref 0 and improving = ref true in
        while !rounds < 3 && !improving && Unix.gettimeofday () < deadline do
          incr rounds;
          let before = !best in
          best := Normalization.dag_bottom_up_simplify ~zero_smt:false
              ~smt_budget:0.15 ~minimal:false ~deadline !best;
          improving := not (Sexpr.Expr.is_equal !best before)
        done));
  if not !g_has_timedout then
    (match Normalization.nonlinear_product_identity_candidate !best with
    | Some (candidate, equalities, linear_mba_equalities,
            semilinear_mba_equalities, ring_equalities)
      when Rewrite.accepts_compositional ~pass:"final-product-peel"
             ~equalities ~ring_equalities ~linear_mba_equalities
             ~semilinear_mba_equalities !best candidate -> best := candidate
    | _ -> ());
  let post_complement expression =
    let memo = Sexpr.BvTbl.create 128 in
    let rec visit node = match Sexpr.BvTbl.find_opt memo node with
      | Some value -> value
      | None ->
          let rebuilt = match node with
            | Sexpr.Expr.Unary { f; x; _ } -> Sexpr.Expr.unary f (visit x)
            | Sexpr.Expr.Binary { f; x; y; _ } -> Sexpr.Expr.binary f (visit x) (visit y)
            | Sexpr.Expr.Ite { c; t; e; _ } -> Sexpr.Expr.ite (visit c) (visit t) (visit e)
            | value -> value
          in
          let result =
            if size_of_expr rebuilt < 32 then rebuilt else
            match Normalization.deep_opaque_ring_polynomial_candidate size_of_expr rebuilt with
            |Some(candidate,linear_mba_equalities,ring_equalities)
              when Rewrite.accepts_compositional ~pass:"final-opaque-ring-polynomial"
                     ~equalities:[] ~linear_mba_equalities ~ring_equalities
                     rebuilt candidate->candidate
            |_ ->rebuilt
          in
          let result = match Normalization.high_shift_xor_candidate size_of_expr result with
            |Some candidate when Rewrite.accepts ~timeout:0.15
                 ~pass:"final-high-shift-xor" result candidate->candidate
            |_ ->result
          in
          let result = match Normalization.ideal_complement_factor_candidate size_of_expr result with
            | Some (candidate, linear_mba_equalities, semilinear_mba_equalities,
                    ring_equalities)
              when Rewrite.accepts_compositional ~pass:"final-ideal-complement-factor"
                     ~equalities:[] ~linear_mba_equalities ~semilinear_mba_equalities
                     ~ring_equalities result candidate -> candidate
            | _ -> result
          in
          let result = match Normalization.conjugate_nilpotent_product_candidate size_of_expr result with
            | Some candidate
              when Rewrite.accepts_compositional ~pass:"final-conjugate-nilpotent"
                     ~equalities:[] ~ring_equalities:[result,candidate]
                     result candidate->candidate
            | _->result
          in
          let result = match Normalization.common_factor_ring_cancel_candidate size_of_expr result with
            | Some candidate
              when Rewrite.accepts_compositional ~pass:"final-common-factor-ring-cancel"
                     ~equalities:[] ~ring_equalities:[result,candidate]
                     result candidate -> candidate
            | _ -> result
          in
          let result = match Normalization.high_mask_ideal_cancel_candidate size_of_expr result with
            | Some (candidate, equalities, linear_mba_equalities, ring_equalities)
              when Rewrite.accepts_compositional ~pass:"final-high-mask-ideal"
                     ~equalities ~linear_mba_equalities ~ring_equalities
                     result candidate -> candidate
            | _ -> result
          in
          let result =
            if size_of_expr result >= 5 && size_of_expr result <= 1024 then
              match Normalization.ring_polynomial_candidate size_of_expr result with
              | Some candidate
                when Rewrite.accepts_compositional ~pass:"final-ring-mod2w"
                       ~equalities:[] ~ring_equalities:[ result, candidate ]
                       result candidate -> candidate
              | _ -> result
            else result
          in
          let result = match Normalization.masked_complement_delta_candidate size_of_expr result with
            | Some (candidate, linear_mba_equalities)
              when Rewrite.accepts_compositional ~pass:"final-masked-complement-delta"
                     ~equalities:[] ~linear_mba_equalities result candidate -> candidate
            | _ -> result
          in
          let result = match Normalization.arithmetic_mux_candidate size_of_expr result with
            | Some (candidate, linear_mba_equalities)
              when Rewrite.accepts_compositional ~pass:"final-arithmetic-mux"
                     ~equalities:[] ~linear_mba_equalities result candidate -> candidate
            | _ -> result
          in
          let result = match Normalization.disjoint_mask_selector_candidate size_of_expr result with
            | Some (candidate, linear_mba_equalities, ring_equalities)
              when Rewrite.accepts_compositional ~pass:"final-disjoint-mask-selector"
                     ~equalities:[] ~linear_mba_equalities ~ring_equalities
                     result candidate -> candidate
            | _ -> result
          in
          let result = match Normalization.shannon_davio_linear_candidate size_of_expr result with
            | Some (candidate, ring_equalities, linear_mba_equalities)
              when Rewrite.accepts_compositional ~pass:"final-shannon-davio"
                     ~equalities:[] ~ring_equalities ~linear_mba_equalities
                     result candidate -> candidate
            | _ -> result
          in
          let result = match Normalization.complement_offset_candidate size_of_expr result with
            | Some (candidate, ring_equalities, linear_mba_equalities)
              when Rewrite.accepts_compositional ~allow_equal_cost:true
                     ~pass:"final-complement-offset" ~equalities:[]
                     ~ring_equalities ~linear_mba_equalities result candidate -> candidate
            | _ -> result
          in
          let result = match result with
            | Sexpr.Expr.Binary { f = Sexpr.Expr.Plus;
                  x = Sexpr.Expr.Unary { f = Sexpr.Expr.Minus; x = sub; _ };
                  y = add; _ }
            | Sexpr.Expr.Binary { f = Sexpr.Expr.Plus; x = add;
                  y = Sexpr.Expr.Unary { f = Sexpr.Expr.Minus; x = sub; _ }; _ } ->
                let candidate = Sexpr.Expr.binary Sexpr.Expr.Minus add sub in
                if Rewrite.accepts_compositional ~pass:"final-signed-add-cleanup"
                     ~equalities:[] ~ring_equalities:[ result, candidate ] result candidate
                then candidate else result
            | _ -> result
          in
          let result = match Normalization.three_xor_delta_candidate size_of_expr result with
            | Some (candidate, linear_mba_equalities, ring_equalities)
              when Rewrite.accepts_compositional ~pass:"final-three-xor-delta"
                     ~equalities:[] ~ring_equalities ~linear_mba_equalities result candidate ->
                candidate
            | _ -> result
          in Sexpr.BvTbl.add memo node result; result
    in visit expression
  in
  let saved_timeout = !g_total_timeout
  and saved_deadline = !g_branch_deadline
  and was_timed_out = !g_has_timedout in
  g_total_timeout := 0.;
  g_branch_deadline := None;
  g_has_timedout := false;
  (try
     let rounds=ref 0 and changing=ref true in
     while !rounds<3 && !changing do
       incr rounds;
       let before= !best in
       best:=post_complement !best;
       changing:=not(Sexpr.Expr.is_equal before !best)
     done
   with Timeout_exception -> g_has_timedout := was_timed_out);
  g_total_timeout := saved_timeout;
  g_branch_deadline := saved_deadline;
  !best

(* ── Reporting ─────────────────────────────────────────────────── *)

let print_summary ~initial_size ~total_time gt result =
  _log_header "Result";
  Format.eprintf "  %d -> \027[1;32m%d\027[0m  (%.2fs)%s\n" initial_size
    (size_of_expr result)
    total_time
    (if !g_has_timedout then "  \027[33m[timed out]\027[0m" else "");
  Option.iter
    (fun gt -> Format.eprintf "  ground truth  %d\n" (size_of_expr gt))
    gt;
  Format.eprintf "  expr  %s\n%!" (pp result)

let floats l = `List (List.map (fun x -> `Float x) l)
let ints l = `List (List.map (fun x -> `Int x) l)
let sum_values tbl = Hashtbl.fold (fun _ v acc -> acc + v) tbl 0

(* horizon -> value tables *)
let per_horizon tbl to_json =
  `Assoc (Hashtbl.fold (fun h v acc -> (string_of_int h, to_json v) :: acc) tbl [])

let attempts_json attempts =
  `List
    (List.map
       (fun (attempt : Logging.synthesis_attempt) ->
         `Assoc
           [
             ("input_size", `Int attempt.input_size);
             ("status", `String attempt.status);
             ("success", `Bool (attempt.status = "returned"));
             ("time", `Float attempt.time);
             ("is_simplification", `Bool attempt.is_simplification);
           ])
       attempts)

(* A rewrite found by synthesis, with pass-specific [extra] fields. *)
let rule_json src dst count extra =
  `Assoc
    ([
       ("lhs_expr", `String (pp src));
       ("lhs_size", `Int (size_of_expr src));
       ("rhs_expr", `String (pp dst));
       ("rhs_size", `Int (size_of_expr dst));
       ("count", `Int count);
     ]
    @ extra)

let report_json ~initial_size ~total_time ?proof ?(outside_proof_semantics = false) gt result =
  let equiv r = `String (equiv_to_str !r) in
  let costs expression =
    `Assoc
      [ ("legacy", `Int (cost_of_expr Legacy expression));
        ("paper_ast", `Int (cost_of_expr PaperAst expression));
        ("instruction", `Int (cost_of_expr Instruction expression));
        ("readability", `Int (cost_of_expr Readability expression)) ]
  in
  let ground_truth =
    match gt with
    | Some gt -> [ ("gt_sz", `Int (size_of_expr gt)); ("gt_expr", `String (pp gt)) ]
    | None -> []
  in
  let global_rules =
    Hashtbl.fold
      (fun (src, dst) (count, times) acc ->
        rule_json src dst count [ ("times", floats times) ] :: acc)
      log_global_rules_found []
  in
  let chs_rules =
    Hashtbl.fold
      (fun (src, dst) (count, horizons, times) acc ->
        rule_json src dst count
          [ ("horizons", ints horizons); ("times", floats times) ]
        :: acc)
      log_chs_rules_found []
  in
  `Assoc
    ([
       ("obf_sz", `Int initial_size);
       ("obf_costs", costs !log_obfuscated_expression);
       ("syn_expr", `String (pp result));
       ("syn_sz", `Int (size_of_expr result));
       ("syn_costs", costs result);
       ("equiv", equiv log_final_is_equiv);
       ("time", `Float total_time);
       ("uniq_semantic", `Int !tmp_uniq_semantic);
       ("has_timed_out", `Bool !g_has_timedout);
     ]
    @ ground_truth
    @ (if outside_proof_semantics then
         [ "proof_semantics", `String "outside_proof_semantics" ]
       else [])
    @ (match proof with None -> [] | Some metadata -> ["proof_certificate", metadata])
    @ Config.report_fields ()
    @ [
        ( "rewrite_validation",
          `String
            (if !c_reject_non_equiv_simplifications then "proved" else "sampled") );
        ( "rewrite_checks",
          `Assoc
            [
              ("candidates", `Int !Rewrite.checked);
              ("proved", `Int !Rewrite.proved);
              ("sample_rejections", `Int !Rewrite.sample_rejections);
              ("disproved", `Int !Rewrite.disproved);
              ("inconclusive", `Int !Rewrite.inconclusive);
            ] );
        ("sampling_strategy", `String (string_of_sampling !c_sampling_strategy));
        ("nb_samples", `Int !c_nb_samples);
        ("synthesizer", `String !c_synthesizer_name);
        ("xyntia_grammar", `String !c_xyntia_grammar);
        ("normalization_is_equiv", equiv log_normalization_is_equiv);
        ("fast_simplify_is_equiv", equiv log_fast_simplify_is_equiv);
        (* OES ("linear") pass *)
        ("linear_size_after", `Int !log_linear_size_after);
        ("linear_time", `Float !log_linear_time);
        ("linear_number_simplifications", `Int !log_linear_number_simplifications);
        ( "linear_number_unique_hash_before",
          `Int (Hashtbl.length log_linear_number_unique_hash_before) );
        ( "linear_number_unique_hash_after",
          `Int (Hashtbl.length log_linear_number_unique_hash_after) );
        ("linear_is_equiv", equiv log_linear_is_equiv);
        (* global synthesis *)
        ("global_size_after", `Int !log_global_size_after);
        ("global_time", `Float !log_global_time);
        ("global_number_simplifications", `Int !log_global_number_simplifications);
        ("global_synthesis_attempts", attempts_json !log_global_synthesis_attempts);
        ("global_horizon", `Int !log_global_horizon);
        ("global_rules_found", `List global_rules);
        ("global_is_equiv", equiv log_global_is_equiv);
        (* CHS *)
        ("chs_size_after", `Int !log_chs_size_after);
        ("chs_time", `Float !log_chs_time);
        ("chs_total_cache_hits", `Int (sum_values log_chs_cache_hits_per_horizon));
        ("chs_total_processed", `Int (sum_values log_chs_process_per_horizon));
        ("chs_number_simplifications", `Int !log_chs_number_simplifications);
        ("chs_synthesis_attempts", attempts_json !log_chs_synthesis_attempts);
        ( "chs_time_per_horizon",
          per_horizon log_chs_time_per_horizon (fun t -> `Float t) );
        ( "chs_cache_hits_per_horizon",
          per_horizon log_chs_cache_hits_per_horizon (fun n -> `Int n) );
        ( "chs_process_per_horizon",
          per_horizon log_chs_process_per_horizon (fun n -> `Int n) );
        ("chs_rules_found", `List chs_rules);
        ("chs_is_equiv", equiv log_chs_is_equiv);
      ])

(* ── Entry point ───────────────────────────────────────────────── *)

let contains_load expression =
  let memo = Sexpr.BvTbl.create 128 in
  let rec visit node =
    match Sexpr.BvTbl.find_opt memo node with
    | Some result -> result
    | None ->
        let result =
          match node with
          | Sexpr.Expr.Load _ -> true
          | Sexpr.Expr.Unary { x; _ } -> visit x
          | Sexpr.Expr.Binary { x; y; _ } -> visit x || visit y
          | Sexpr.Expr.Ite { c; t; e; _ } -> visit c || visit t || visit e
          | _ -> false
        in
        Sexpr.BvTbl.add memo node result;
        result
  in
  visit expression

let run ?proof_output obf config gt =
  Greysynth_utils.Utils.reset_solver_session ();
  Logging.reset ();
  load_config_from_json config;
  let outside_proof_semantics = contains_load obf in
  if not outside_proof_semantics then
    evaluator :=
      Sample_evaluator.make ~variables:(Sample_evaluator.variables_of_expr obf)
        ~seed:0 !c_nb_samples;
  log_obfuscated_expression := obf;
  g_start_time := Unix.gettimeofday ();
  g_has_timedout := false;
  g_decidable_root_fast := false;
  g_branch_deadline := None;
  Rewrite.reset ~original:obf ();
  Synthesis.reset_rule_cache ();
  Synthesis.load_learned_rules !c_learned_rules_file;
  if outside_proof_semantics then
    Logging._log_warn "proof" "memory loads are outside the pure-expression proof semantics";
  if not outside_proof_semantics then
    Option.iter (fun _ -> Rewrite.start_recording obf) proof_output;

  let initial_size = size_of_expr obf in
  _log "greysynth" "input size=%d%s" initial_size
    (if !g_total_timeout > 0. then
       Printf.sprintf "  (timeout=%.0fs)" !g_total_timeout
     else "");

  (* Checking does not require a separate ground truth: the input is the
     semantic reference when no ground truth was supplied. *)
  let reference = Some (Option.value gt ~default:obf) in
  let result = if outside_proof_semantics then obf else run_passes reference obf in
  let result =
    if not outside_proof_semantics && not !g_has_timedout
       && not !g_decidable_root_fast then
      try
        let remaining =
          if !g_total_timeout <= 0. then infinity
          else !g_total_timeout -. (Unix.gettimeofday () -. !g_start_time)
        in
        if remaining >= 4. then
          run_cleanup
            ~whole:(!c_global_synthesis || !c_chs || size_of_expr obf <= 2048)
            result
        else if !c_oes then oes_quiet result else result
      with Timeout_exception ->
        g_has_timedout := true;
        result
    else result
  in
  if not outside_proof_semantics then
    check_equiv reference ~tag:"final" log_final_is_equiv result;

  let proof =
    if outside_proof_semantics then None
    else Option.map (fun path -> Rewrite.write_certificate path result) proof_output
  in
  let total_time = Unix.gettimeofday () -. !g_start_time in
  print_summary ~initial_size ~total_time gt result;
  Format.printf "%s\n"
    (Yojson.Basic.pretty_to_string
       (report_json ~initial_size ~total_time ?proof ~outside_proof_semantics gt result));
  Greysynth_utils.Utils.reset_solver_session ()
