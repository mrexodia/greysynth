(* Compiler-style bitvector peepholes, canonical forms, and minterm proof bridges.
Every emitted rewrite remains subject to the common proof gate. *)

open Config
include Norm_common

let low_zero_bits ?(depth = 12) expression =
  let memo = Nodes.create 128 in
  let rec visit depth expression =
    if depth <= 0 then 0 else
    match Nodes.find_opt memo expression with Some value->value|None->
    let width=E.sizeof expression in
    let next value=visit(depth-1)value in
    let low_slice base = function
      |E.Unary { f=E.Uext extension;
          x=E.Unary { f=E.Restrict { lo=0;hi };x;_ };_ }
        when E.is_equal base x&&extension=width-hi-1->Some(hi+1)
      |E.Binary { f=E.And;x;y=E.Cst mask;_ } when E.is_equal base x->
          let value=Bitvector.value_of mask in
          if Z.sign value>0&&Z.popcount(Z.succ value)=1 then Some(Z.trailing_zeros(Z.succ value))else None
      |E.Binary { f=E.And;x=E.Cst mask;y;_ } when E.is_equal base y->
          let value=Bitvector.value_of mask in
          if Z.sign value>0&&Z.popcount(Z.succ value)=1 then Some(Z.trailing_zeros(Z.succ value))else None
      |_ ->None
    in
    let result=match expression with
      |E.Cst value->let value=Bitvector.value_of value in
          if Z.equal value Z.zero then width else min width(Z.trailing_zeros value)
      |E.Unary { f=E.Minus;x;_ }->next x
      |E.Binary { f=E.Mul;x;y;_ }->min width(next x+next y)
      |E.Binary { f=E.Lsl;x;y=E.Cst amount;_ }->min width(next x+bounded_count width amount)
      |E.Binary { f=E.And;x;y;_ }->max(next x)(next y)
      |E.Binary { f=(E.Plus|E.Or|E.Xor);x;y;_ }->min(next x)(next y)
      |E.Binary { f=E.Minus;x;y;_ }->
          let shared_delta shared=function
            |E.Binary { f=E.Xor;x=first;y=second;_ }->
                if E.is_equal first shared then Some second
                else if E.is_equal second shared then Some first else None
            |_ ->None in
          let xor_base=function E.Binary { f=E.Xor;x;y;_ }->[x,y;y,x]|_->[] in
          let slice_result prime slice =
            xor_base prime|>List.find_map(fun(u,base)->match low_slice base slice with
              |Some bits when next u>=bits->Some bits|_->None)in
          let base=min(next x)(next y)in
          (match slice_result x y with Some bits->max base bits|None->
           match slice_result y x with Some bits->max base bits|None->
           match shared_delta y x with Some delta->max base(next delta)|None->
           match shared_delta x y with Some delta->max base(next delta)|None->base)
      |_ ->0
    in Nodes.add memo expression result;result
  in visit depth expression

let top_mask width bits =
  constant width
    (Z.logand
       (Z.shift_left (Z.pred (Z.shift_left Z.one (width - bits))) bits)
       (Z.pred (Z.shift_left Z.one width)))

let rec low_zero_mask_proof_decomposed ?(depth = 12) node bits =
  let width = E.sizeof node in
  if depth <= 0 || bits < 1 || bits >= width || low_zero_bits node < bits then None
  else
    let mask = top_mask width bits in
    let low_mask = E.unary E.Not mask in
    let masked value = E.binary E.And mask value in
    let pow2_k = constant width (Z.shift_left Z.one bits) in
    let shift_k = constant width (Z.of_int bits) in
    (* Abstract-friendly 1-var proof of (2^bits * inner) == mask & (2^bits * inner):
       max common subtree of (inner << bits) and (mask & (2^bits * inner)) is `inner`! *)
    let prove_pow2_masked inner =
      let mul_e = E.binary E.Mul pow2_k inner in
      let sh_e = E.binary E.Lsl inner shift_k in
      ([ sh_e, masked mul_e ], [ mul_e, sh_e ])
    in
    (* Abstract-friendly 1-var proof of (mask & v) == 2^bits * q_v:
       max common subtree of (mask & v) and (uext(bits)(restrict(bits,w-1) v) << bits) is `v`! *)
    let factor_masked v =
      let q = E.unary (E.Uext bits) (E.restrict ~lo:bits ~hi:(width - 1) v) in
      let sh_q = E.binary E.Lsl q shift_k in
      let mul_q = E.binary E.Mul pow2_k q in
      (q, mul_q, [ masked v, sh_q ], [ sh_q, mul_q ])
    in
    (* Prove (op (masked a) (masked b)) == masked (op (masked a) (masked b))
       for op in {Plus, Minus} with 1-var abstracted SMT only! *)
    let prove_arith_masked op a b =
      let qa, mula, sa, la = factor_masked a in
      let qb, mulb, sb, lb = factor_masked b in
      let combined = E.binary op qa qb in
      let mul_comb = E.binary E.Mul pow2_k combined in
      let sp, lp = prove_pow2_masked combined in
      let lhs = E.binary op mula mulb in
      (sa @ sb @ sp, la @ lb @ lp, [ lhs, mul_comb ])
    in
    let next value = low_zero_mask_proof_decomposed ~depth:(depth - 1) value bits in
    let merge (s1, l1, r1) (s2, l2, r2) = (s1 @ s2, l1 @ l2, r1 @ r2) in
    let prove_const_mul value y =
      let v = Bitvector.value_of value in
      if Z.equal v Z.zero then
        Some ([], [ zeros width, masked (zeros width) ], [ node, zeros width ])
      else
        let shift = Z.trailing_zeros v in
        let odd = Z.shift_right v shift in
        let inner =
          if Z.equal odd Z.one then y
          else E.binary E.Mul (constant width odd) y
        in
        let pow2_s = constant width (Z.shift_left Z.one shift) in
        let pow2_mul = E.binary E.Mul pow2_s inner in
        let shifted = E.binary E.Lsl inner (constant width (Z.of_int shift)) in
        let ring_edges = if E.is_equal node pow2_mul then [] else [ node, pow2_mul ] in
        Some ([ shifted, masked pow2_mul ], [ pow2_mul, shifted ], ring_edges)
    in
    match node with
    | E.Cst _ -> Some ([], [ node, masked node ], [])
    | E.Binary { f = E.Mul; x = E.Cst value; y; _ }
      when (let v = Bitvector.value_of value in
            Z.equal v Z.zero || Z.trailing_zeros v >= bits) ->
        prove_const_mul value y
    | E.Binary { f = E.Mul; x = y; y = E.Cst value; _ }
      when (let v = Bitvector.value_of value in
            Z.equal v Z.zero || Z.trailing_zeros v >= bits) ->
        prove_const_mul value y
    | E.Binary { f = E.Lsl; x; y = E.Cst amount; _ }
      when bounded_count width amount >= bits ->
        let shift = bounded_count width amount in
        let pow2_mul = E.binary E.Mul (constant width (Z.shift_left Z.one shift)) x in
        Some ([ node, masked pow2_mul ], [ node, pow2_mul ], [])
    | E.Unary { f = E.Minus; x; _ } ->
        Option.map
          (fun (se, le, re) ->
            let q, mul_q, sq, lq = factor_masked x in
            let neg_q = E.unary E.Minus q in
            let mul_neg = E.binary E.Mul pow2_k neg_q in
            let sp, lp = prove_pow2_masked neg_q in
            ( se @ sq @ sp,
              le @ lq @ lp,
              re @ [ E.unary E.Minus mul_q, mul_neg ] ))
          (next x)
    | E.Binary { f = E.Mul; x; y; _ } ->
        let prove_mul zero_side other_side =
          Option.map
            (fun (se, le, re) ->
              let q, mul_q, sq, lq = factor_masked zero_side in
              let prod_inner = E.binary E.Mul q other_side in
              let prod_q = E.binary E.Mul pow2_k prod_inner in
              let sp, lp = prove_pow2_masked prod_inner in
              let mul_side =
                if E.is_equal zero_side x then E.binary E.Mul mul_q other_side
                else E.binary E.Mul other_side mul_q
              in
              (se @ sq @ sp, le @ lq @ lp, re @ [ mul_side, prod_q ]))
            (next zero_side)
        in
        if low_zero_bits x >= bits then prove_mul x y
        else if low_zero_bits y >= bits then prove_mul y x
        else None
    | E.Binary { f = E.Minus; x; y; _ } ->
        let low_slice base = function
          | E.Unary { f=E.Uext extension;
              x=E.Unary { f=E.Restrict { lo=0;hi };x;_ };_ }
            when E.is_equal base x&&extension=width-hi-1&&hi+1=bits->true
          | E.Binary { f=E.And;x;y=E.Cst value;_ }
            when E.is_equal base x&&Z.equal(Bitvector.value_of value)
              (Z.pred(Z.shift_left Z.one bits))->true
          | E.Binary { f=E.And;x=E.Cst value;y;_ }
            when E.is_equal base y&&Z.equal(Bitvector.value_of value)
              (Z.pred(Z.shift_left Z.one bits))->true
          |_ ->false
        in
        let sliced prime slice = match prime with
          |E.Binary { f=E.Xor;x=u;y=base;_ } when low_slice base slice->Some(u,base,false)
          |E.Binary { f=E.Xor;x=base;y=u;_ } when low_slice base slice->Some(u,base,true)
          |_ ->None
        in
        let prove_slice prime slice reversed = match sliced prime slice with
          |Some(u,base,swapped) when low_zero_bits u>=bits->
              Option.map(fun (se, le, re) ->
                let masked_u=masked u in
                let xor=if swapped then E.binary E.Xor base masked_u
                  else E.binary E.Xor masked_u base in
                let rebuilt=if reversed then E.binary E.Minus slice xor
                  else E.binary E.Minus xor slice in
                (se @ [rebuilt, masked rebuilt], le, re))(next u)
          |_ ->None
        in
        let delta shared = function
          | E.Binary { f = E.Xor; x = first; y = second; _ } ->
              if E.is_equal first shared then Some second
              else if E.is_equal second shared then Some first else None
          | _ -> None
        in
        let prove_xor_delta base u xor_node reversed =
          Option.map
            (fun (se, le, re) ->
              let mu = masked u in
              let mbase = masked base in
              let lbase = E.binary E.And low_mask base in
              let xor_m = match xor_node with
                | E.Binary { f = E.Xor; x = first; _ } when E.is_equal first base ->
                    E.binary E.Xor base mu
                | _ -> E.binary E.Xor mu base
              in
              let hi_xor = E.binary E.Xor mbase mu in
              let split_xor = E.binary E.Plus lbase hi_xor in
              let split_base = E.binary E.Plus lbase mbase in
              let diff_raw =
                if reversed then E.binary E.Minus split_base split_xor
                else E.binary E.Minus split_xor split_base
              in
              let diff_hi =
                if reversed then E.binary E.Minus mbase hi_xor
                else E.binary E.Minus hi_xor mbase
              in
              let a_arg, b_arg = if reversed then base, hi_xor else hi_xor, base in
              let sa, la, ra = prove_arith_masked E.Minus a_arg b_arg in
              ( se @ sa,
                le @ [ base, split_base; xor_m, split_xor; hi_xor, masked hi_xor ] @ la,
                re @ [ diff_raw, diff_hi ] @ ra ))
            (next u)
        in
        (match prove_slice x y false with
        |Some res->Some res
        |None->(match prove_slice y x true with
        |Some res->Some res
        |None->(match delta y x with
        | Some u when low_zero_bits u >= bits -> prove_xor_delta y u x false
        | _ -> (match delta x y with
            | Some u when low_zero_bits u >= bits -> prove_xor_delta x u y true
            | _ ->
                Option.bind (next x) (fun px ->
                    Option.map (fun py ->
                        let se, le, re = merge px py in
                        let sa, la, ra = prove_arith_masked E.Minus x y in
                        (se @ sa, le @ la, re @ ra))
                      (next y))))))
    | E.Binary { f = E.Plus; x; y; _ } ->
        Option.bind (next x) (fun px ->
            Option.map (fun py ->
                let se, le, re = merge px py in
                let sa, la, ra = prove_arith_masked E.Plus x y in
                (se @ sa, le @ la, re @ ra))
              (next y))
    | E.Binary { f = ((E.Xor | E.Or) as operation); x; y; _ } ->
        Option.bind (next x) (fun px ->
            Option.map (fun py ->
                let se, le, re = merge px py in
                let v = E.binary operation (masked x) (masked y) in
                (se, le @ [ v, masked v ], re))
              (next y))
    | E.Binary { f = E.And; x; y; _ } ->
        if low_zero_bits x >= bits then
          Option.map
            (fun (se, le, re) ->
              let v = E.binary E.And (masked x) y in
              (se, le @ [ v, masked v ], re))
            (next x)
        else
          Option.map
            (fun (se, le, re) ->
              let v = E.binary E.And x (masked y) in
              (se, le @ [ v, masked v ], re))
            (next y)
    | _ -> None

let low_zero_mask_proof ?(depth = 12) node bits =
  Option.map
    (fun (se, le, re) -> se @ le @ re)
    (low_zero_mask_proof_decomposed ~depth node bits)

let low_zero_algebra_candidate_decomposed_extended cost expression =
  let width = E.sizeof expression and zero = zeros (E.sizeof expression) in
  let redundant_high_mask () = match expression with
    |E.Binary { f=E.And;x=E.Cst mask;y=body;_ }
    |E.Binary { f=E.And;x=body;y=E.Cst mask;_ }->
        let value=Bitvector.value_of mask in
        if Z.equal value Z.zero then None else
        let bits=Z.trailing_zeros value in
        if bits<1||bits>=width||not(Z.equal value
          (Z.shift_left(Z.pred(Z.shift_left Z.one(width-bits)))bits))
           ||low_zero_bits body<bits then None
        else Option.map(fun (se, le, re)->body,se,le,re)(low_zero_mask_proof_decomposed body bits)
    |_ ->None in
  let low_slice_erasure () = match expression with
    |E.Unary { f=E.Restrict { lo=0;hi };x=body;_ } when hi+1<E.sizeof body->
        let source_width=E.sizeof body in
        let bits=hi+1 and restrict value=E.restrict~lo:0~hi value in
        let erase base perturb rebuild =
          if low_zero_bits perturb<bits then None else
          Option.map(fun (se, le, re)->
            let masked=E.binary E.And(top_mask source_width bits)perturb in
            let normalized=restrict(rebuild masked)in
            restrict base,se@[normalized,restrict base],le,re)
            (low_zero_mask_proof_decomposed perturb bits)in
        let additive operation x y =
          if low_zero_bits y>=bits then erase x y(fun masked->E.binary operation x masked)
          else if operation<>E.Minus&&low_zero_bits x>=bits then
            erase y x(fun masked->E.binary operation masked y)else None in
        (match body with
        |E.Binary { f=(E.Plus|E.Minus|E.Xor|E.Or as operation);x;y;_ }->additive operation x y
        |E.Binary { f=E.Mul;x;y;_ }->
            let factor other=function
              |E.Binary { f=E.Plus;x=one;y=perturb;_ } when is_number Z.one one->
                  erase other perturb(fun masked->E.binary E.Mul other(E.binary E.Plus one masked))
              |E.Binary { f=E.Plus;x=perturb;y=one;_ } when is_number Z.one one->
                  erase other perturb(fun masked->E.binary E.Mul other(E.binary E.Plus masked one))
              |E.Binary { f=E.Minus;x=one;y=perturb;_ } when is_number Z.one one->
                  erase other perturb(fun masked->E.binary E.Mul other(E.binary E.Minus one masked))
              |_ ->None in
            (match factor x y with Some _ as result->result|None->factor y x)
        |_ ->None)
    |_ ->None in
  let factor_high_decomposed node bits =
    let quotient =
      E.unary (E.Uext bits) (E.restrict ~lo:bits ~hi:(width - 1) node)
    in
    let shifted = E.binary E.Lsl quotient (constant width (Z.of_int bits)) in
    let factored = E.binary E.Mul (constant width (Z.shift_left Z.one bits)) quotient in
    let masked = E.binary E.And (top_mask width bits) node in
    (factored, [ masked, shifted ], [ shifted, factored ])
  in
  let truncated_product left right swapped =
    let prove base split extension =
      if extension < 1 || low_zero_bits right < extension then None
      else Option.map
        (fun (se, le, re) ->
          let high = E.unary (E.Uext split)
              (E.restrict ~lo:split ~hi:(width - 1) base) in
          let high_sh = E.binary E.Lsl high (constant width (Z.of_int split)) in
          let high_term = E.binary E.Mul
              (constant width (Z.shift_left Z.one split)) high in
          let base_expanded_sh = E.binary E.Plus left high_sh in
          let base_expanded = E.binary E.Plus left high_term in
          let right_factored, rf_smt, rf_lin = factor_high_decomposed right extension in
          let bridge_left = if swapped then E.binary E.Mul right_factored left
            else E.binary E.Mul left right_factored in
          let bridge_right = if swapped then E.binary E.Mul right_factored base_expanded
            else E.binary E.Mul base_expanded right_factored in
          (if swapped then E.binary E.Mul right base else E.binary E.Mul base right),
          se @ [ base, base_expanded_sh ] @ rf_smt,
          le @ [ high_sh, high_term ] @ rf_lin,
          re @ [ bridge_left, bridge_right ])
        (low_zero_mask_proof_decomposed right extension)
    in
    match left with
    | E.Unary { f = E.Uext extension;
                x = E.Unary { f = E.Restrict { lo = 0; hi }; x = base; _ }; _ }
      when E.sizeof base = width && extension = width - hi - 1 ->
        prove base (hi + 1) extension
    | E.Binary { f = E.And; x; y; _ }
      when (match right with E.Binary { f = (E.Plus | E.Minus); _ } -> true | _ -> false) ->
        let parts = match x, y with
          | base, E.Cst mask | E.Cst mask, base -> Some (base, mask)
          | _ -> None in
        (match parts with
        | Some (base, mask) ->
            let value = Bitvector.value_of mask in
            if Z.sign value > 0 && Z.popcount (Z.succ value) = 1 then
              let split = Z.trailing_zeros (Z.succ value) in
              prove base split (width - split)
            else None
        | None -> None)
    | _ -> None
  in
  let normalize_xor_delta_ring node =
    if low_zero_bits node >= 1 then (node, [])
    else
      match node with
      | E.Binary { f = (E.Plus | E.Minus); _ } ->
          let rec flatten sign acc = function
            | E.Binary { f = E.Plus; x; y; _ } -> flatten sign (flatten sign acc x) y
            | E.Binary { f = E.Minus; x; y; _ } -> flatten (not sign) (flatten sign acc x) y
            | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) acc x
            | term -> (sign, term) :: acc
          in
          let terms = flatten true [] node in
          if List.length terms > 16 then (node, [])
          else
            let found =
              List.find_map
                (fun (sign, term) ->
                  match term with
                  | E.Binary { f = E.Xor; x = a; y = b; _ } ->
                      let try_base base pert =
                        if low_zero_bits pert < 1 then None
                        else
                          let target =
                            if sign then E.binary E.Minus term base
                            else E.binary E.Minus base term
                          in
                          if Rewrite.samples_agree node target then
                            Some (target, [ node, target ])
                          else None
                      in
                      (match try_base a b with
                      | Some _ as res -> res
                      | None -> try_base b a)
                  | _ -> None)
                terms
            in
            Option.value found ~default:(node, [])
      | _ -> (node, [])
  in
  let nilpotent left right =
    let left_n, left_ring = normalize_xor_delta_ring left in
    let right_n, right_ring = normalize_xor_delta_ring right in
    let left_bits = low_zero_bits left_n and right_bits = low_zero_bits right_n in
    if left_bits < 1 || right_bits < 1 || left_bits + right_bits < width then None
    else
      Option.bind (low_zero_mask_proof_decomposed left_n left_bits) (fun (ls, ll, lr) ->
          Option.map
            (fun (rs, rl, rr) ->
              let left_factored, lf_smt, lf_lin = factor_high_decomposed left_n left_bits
              and right_factored, rf_smt, rf_lin = factor_high_decomposed right_n right_bits in
              zero,
              ls @ rs @ lf_smt @ rf_smt,
              ll @ rl @ lf_lin @ rf_lin,
              left_ring @ right_ring @ lr @ rr
              @ [ E.binary E.Mul left_factored right_factored, zero ])
            (low_zero_mask_proof_decomposed right_n right_bits))
  in
  let bilinear () =
    let ac_memo=Nodes.create 128 in
    let rec ac_canonical node = match Nodes.find_opt ac_memo node with
      |Some value->value
      |None->
        let value=match node with
          | E.Unary { f; x; _ } -> E.unary f (ac_canonical x)
          | E.Binary { f = ((E.Plus | E.Mul | E.And | E.Or | E.Xor) as operation); _ } ->
              let rec flatten result = function
                | E.Binary { f; x; y; _ } when f = operation ->
                    flatten (flatten result x) y
                | value -> ac_canonical value :: result
              in
              (match List.sort E.compare (flatten [] node) with
              | head :: tail -> List.fold_left (E.binary operation) head tail
              | [] -> assert false)
          | value -> value
        in Nodes.add ac_memo node value;value
    in
    let ac_same left right = E.is_equal (ac_canonical left) (ac_canonical right) in
    let xor_parts = function
      | E.Binary { f = E.Xor; x; y; _ } as prime ->
          [ prime, x, y; prime, y, x ]
      | _ -> []
    and base_matches expected = function
      | value when ac_same value expected -> true
      | E.Unary { f = E.Uext extension;
                  x = E.Unary { f = E.Restrict { lo = 0; hi }; x = base; _ }; _ } ->
          ac_same base expected && extension = width - hi - 1
      | E.Binary { f = E.And; x = base; y = E.Cst mask; _ }
      | E.Binary { f = E.And; x = E.Cst mask; y = base; _ } ->
          let value = Bitvector.value_of mask in
          ac_same base expected && Z.sign value > 0
          && Z.popcount (Z.succ value) = 1
      | _ -> false
    in
    let scaled_and coefficient u base = function
      | E.Binary { f = E.Mul; x; y; _ } ->
          let check c body =
            is_number coefficient c
            && ac_same body (E.binary E.And u base)
          in check x y || check y x
      | _ -> false
    in
    let delta_equivalent prime base = function
      | E.Binary { f = E.Minus; x; y; _ } when ac_same x prime && ac_same y base -> true
      | raw ->
          xor_parts prime |> List.exists (fun (_, u, a) ->
              ac_same a base
              && match raw with
                | E.Binary { f = E.Plus; x; y; _ } ->
                    (ac_same x u && scaled_and (Z.sub (Z.shift_left Z.one width) (Z.of_int 2)) u base y)
                    || (ac_same y u && scaled_and (Z.sub (Z.shift_left Z.one width) (Z.of_int 2)) u base x)
                | E.Binary { f = E.Minus; x; y; _ } ->
                    ac_same x u && scaled_and (Z.of_int 2) u base y
                | _ -> false)
    in
    let correction factor_base prime delta_base = function
      | E.Binary { f = E.Mul; x; y; _ } ->
          (base_matches factor_base x && delta_equivalent prime delta_base y)
          || (base_matches factor_base y && delta_equivalent prime delta_base x)
      | _ -> false
    in
    let normalize_delta raw base =
      let target u = E.binary E.Minus (E.binary E.Xor u base) base in
      let and_parts=function
        |E.Binary { f=E.And;x;y;_ }->[x,y;y,x]|_->[] in
      let masked_complement=match raw with
        |E.Binary { f=E.Minus;x=left;y=right;_ }->
            let direct=and_parts left|>List.find_map(fun(left_mask,u)->
              and_parts right|>List.find_map(fun(right_mask,v)->
                if ac_same u v&&ac_same right_mask base
                   && ac_same left_mask(E.unary E.Not base)
                then Some u else None))in
            (match direct with Some _ as result->result|None when cost raw<=256->
              let rec conjuncts=function
                |E.Binary { f=E.And;x;y;_ }->conjuncts x@conjuncts y|value->[value]in
              (conjuncts left@conjuncts right)
              |>List.sort_uniq E.compare
              |>List.find_opt(fun u->cost u<cost raw&&Rewrite.samples_agree raw(target u))
            |None->None)
        |_ ->None in
      match masked_complement,raw with
      |Some u,_->Some(target u,u,[raw,target u])
      |None,E.Binary { f = E.Minus; x = prime; y; _ } when ac_same y base ->
          (match xor_parts prime |> List.find_opt (fun (_,_,a) -> ac_same a base) with
          | Some (_, u, _) -> Some (raw, u, []) | None -> None)
      |None,E.Binary { f = E.Plus; x; y; _ } ->
          let check u scaled =
            if scaled_and (Z.sub (Z.shift_left Z.one width) (Z.of_int 2)) u base scaled
            then Some (target u, u, [ raw, target u ]) else None
          in (match check x y with Some _ as result -> result | None -> check y x)
      |None,E.Binary { f = E.Minus; x = u; y = scaled; _ }
        when scaled_and (Z.of_int 2) u base scaled ->
          Some (target u, u, [ raw, target u ])
      | _ -> None
    in
    let correction_proof base delta term =
      let direct = E.binary E.Mul base delta in
      if E.is_equal term direct || E.is_equal term (E.binary E.Mul delta base)
      then Some (term, [], [], [])
      else match term with
        | E.Binary { f = E.Mul; x; y; _ } ->
            let raw_delta, factor, swapped =
              if base_matches base x then y, x, false
              else if base_matches base y then x, y, true else y, x, false
            in
            let normalized_delta, delta_edges, ac_rings =
              if E.is_equal raw_delta delta then delta, [], []
              else match delta with
                | E.Binary { f = E.Minus; x = prime; y = delta_base; _ } ->
                    (match xor_parts prime |> List.find_opt (fun (_,_,a) -> ac_same a delta_base),
                           normalize_delta raw_delta delta_base with
                    | Some (_, outer_u, _), Some (normalized, raw_u, edges)
                      when ac_same outer_u raw_u ->
                        normalized, edges,
                        (if E.is_equal outer_u raw_u then [] else [ raw_u, outer_u ])
                    | _ -> raw_delta, [ raw_delta, delta ], [])
                | _ -> raw_delta, [ raw_delta, delta ], []
            in
            if ac_same base factor && delta_equivalent
                 (match delta with E.Binary { f = E.Minus; x; _ } -> x | _ -> delta)
                 (match delta with E.Binary { f = E.Minus; y; _ } -> y | _ -> base)
                 raw_delta
            then Some ((if swapped then E.binary E.Mul normalized_delta base
                        else E.binary E.Mul base normalized_delta), delta_edges, [], ac_rings)
            else
              let low_slice = function
                | E.Binary { f = E.And; x; y; _ } as original ->
                    let parts = match x, y with
                      | base, E.Cst mask | E.Cst mask, base -> Some (base, mask)
                      | _ -> None in
                    (match parts with
                    | Some (base, mask) ->
                        let value = Bitvector.value_of mask in
                        if Z.sign value > 0 && Z.popcount (Z.succ value) = 1 then
                          let bits = Z.trailing_zeros (Z.succ value) in
                          if bits > 0 && bits < width then
                            Some (original, E.unary (E.Uext (width - bits))
                              (E.restrict ~lo:0 ~hi:(bits - 1) base))
                          else None
                        else None
                    | None -> None)
                | _ -> None
              in
              let try_truncated left right swapped =
                match truncated_product left right swapped with
                | Some (candidate, edges, lin_edges, rings) ->
                    Some (candidate, delta_edges @ edges, lin_edges, ac_rings @ rings)
                | None -> None
              in
              (match try_truncated x y false with
              | Some _ as result -> result
              | None -> (match try_truncated y x true with
                  | Some _ as result -> result
                  | None ->
                      let try_low factor other swapped = match low_slice factor with
                        | Some (original, canonical) ->
                            (match truncated_product canonical other swapped with
                            | Some (candidate, edges, lin_edges, rings) ->
                                Some (candidate, (original, canonical) :: delta_edges @ edges,
                                      lin_edges, ac_rings @ rings)
                            | None -> None)
                        | None -> None
                      in
                      (match try_low x y false with
                      | Some _ as result -> result
                      | None -> try_low y x true)))
        | _ -> None
    in
    let prove top_product ap u a bp v b term_a term_b swapped =
      let da = E.binary E.Minus ap a and db = E.binary E.Minus bp b in
      let ku = low_zero_bits u and kv = low_zero_bits v in
      if ku < 1 || kv < 1 || ku + kv < width then None
      else Option.bind (correction_proof a db term_a) (fun (norm_a, edges_a, lin_a, rings_a) ->
          Option.bind (correction_proof b da term_b) (fun (norm_b, edges_b, lin_b, rings_b) ->
          Option.bind (low_zero_mask_proof_decomposed da ku) (fun (sa, la, ra) ->
          Option.map
            (fun (sb, lb, rb) ->
              let da_f, da_smt, da_lin = factor_high_decomposed da ku
              and db_f, db_smt, db_lin = factor_high_decomposed db kv in
              let ab = E.binary E.Mul a b in
              let grouped = if swapped then E.binary E.Plus norm_b norm_a
                else E.binary E.Plus norm_a norm_b in
              let normalized = E.binary E.Minus top_product grouped in
              ab,
              edges_a @ edges_b @ sa @ sb @ da_smt @ db_smt,
              lin_a @ lin_b @ la @ lb @ da_lin @ db_lin,
              rings_a @ rings_b @ ra @ rb
              @ [ normalized, E.binary E.Plus ab (E.binary E.Mul da db);
                  E.binary E.Mul da_f db_f, zero;
                  E.binary E.Plus ab zero, ab ])
            (low_zero_mask_proof_decomposed db kv))))
    in
    let reduced_bilinear () =
      let factors = function
        | E.Binary { f = E.Mul; x; y; _ } -> [ x, y; y, x ]
        | _ -> []
      in
      let minus_two base = function
        | E.Binary { f = E.Mul; x; y; _ } ->
            (is_number (Z.sub (Z.shift_left Z.one width) (Z.of_int 2)) x && ac_same y base)
            || (is_number (Z.sub (Z.shift_left Z.one width) (Z.of_int 2)) y && ac_same x base)
        | _ -> false
      in
      let difference = function
        | E.Binary { f = E.Minus; x; y; _ } -> Some (x, y)
        | E.Binary { f = E.Plus; x = E.Unary { f = E.Minus; x = b; _ }; y = bp; _ }
        | E.Binary { f = E.Plus; x = bp; y = E.Unary { f = E.Minus; x = b; _ }; _ } ->
            Some (bp, b)
        | _ -> None
      in
      let expected_tail bp b = function
        | E.Binary { f = E.Minus; x = db; y; _ } ->
            ac_same y b && (match db with
              | E.Binary { f = E.Minus; x; y; _ } -> ac_same x bp && ac_same y b
              | _ -> false)
        | E.Binary { f = E.Plus; x; y; _ } ->
            (ac_same x bp && minus_two b y) || (ac_same y bp && minus_two b x)
        | _ -> false
      in
      match expression with
      | E.Binary { f = E.Minus; x; y; _ } ->
          factors x |> List.concat_map (fun (db, ap) ->
            factors y |> List.filter_map (fun (tail, a) ->
              match difference db with
              | Some (bp, b) ->
                  (match xor_parts ap |> List.find_opt (fun (_,_,base) -> ac_same base a),
                         xor_parts bp |> List.find_opt (fun (_,_,base) -> ac_same base b) with
                  | Some (ap, u, a), Some (bp, v, b)
                    when expected_tail bp b tail ->
                      let da = E.binary E.Minus ap a and db = E.binary E.Minus bp b in
                      let ku = low_zero_bits u and kv = low_zero_bits v in
                      if ku < 1 || kv < 1 || ku + kv < width then None
                      else Option.bind (low_zero_mask_proof_decomposed da ku) (fun (sa, la, ra) ->
                        Option.map (fun (sb, lb, rb) ->
                          let da_f, da_smt, da_lin = factor_high_decomposed da ku
                          and db_f, db_smt, db_lin = factor_high_decomposed db kv in
                          let ab = E.binary E.Mul a b in
                          ab,
                          sa @ sb @ da_smt @ db_smt,
                          la @ lb @ da_lin @ db_lin,
                          ra @ rb
                          @ [ expression, E.binary E.Plus ab (E.binary E.Mul da db);
                              E.binary E.Mul da_f db_f, zero;
                              E.binary E.Plus ab zero, ab ])
                          (low_zero_mask_proof_decomposed db kv))
                  | _ -> None)
              | _ -> None)) |> List.find_opt (fun _ -> true)
      | _ -> None
    in
    let normalized_expression, reassociation = match expression with
      | E.Binary { f = E.Minus;
                   x = E.Binary { f = E.Minus; x = top; y = first; _ };
                   y = second; _ } ->
          let normalized = E.binary E.Minus top (E.binary E.Plus first second) in
          normalized, [ expression, normalized ]
      | value -> value, []
    in
    match reduced_bilinear () with
    | Some _ as result -> result
    | None -> match normalized_expression with
    | E.Binary { f = E.Minus;
                 x = (E.Binary { f = E.Mul; x = left; y = right; _ } as top_product);
                 y = E.Binary { f = E.Plus; x = first; y = second; _ }; _ } ->
        let products = [ left, right; right, left ] in
        products
        |> List.concat_map (fun (ap, bp) ->
               xor_parts ap
               |> List.concat_map (fun (ap, u, a) ->
                      xor_parts bp
                      |> List.filter_map (fun (bp, v, b) ->
                             if correction a bp b first && correction b ap a second
                             then prove top_product ap u a bp v b first second false
                             else if correction a bp b second && correction b ap a first
                             then prove top_product ap u a bp v b second first true
                             else None)))
        |> List.map (fun (candidate, edges, lin_edges, rings) ->
               candidate, edges, lin_edges, reassociation @ rings)
        |> List.find_opt (fun _ -> true)
    | _ -> None
  in
  if cost expression > 16_384 then None
  else match redundant_high_mask () with Some _ as result->result|None->
  match low_slice_erasure () with Some _ as result->result|None->
  match expression with
    | E.Binary { f = E.Mul; x; y; _ } ->
        (match truncated_product x y false with
        | Some _ as result -> result
        | None -> (match truncated_product y x true with
            | Some _ as result -> result | None -> nilpotent x y))
    | E.Binary { f = E.Minus; _ } -> bilinear ()
    | _ -> None

let nested_borrow_flag_candidate cost expression =
  let unextend target=function
    |E.Unary { f=E.Uext amount;x;_ }when amount=target->Some x|_->None in
  let subtraction target=function
    |E.Binary { f=E.Minus;x=E.Binary { f=E.Minus;x=left;y=right;_ };y=flag;_ }->
        Option.bind(unextend 1 left)(fun a->Option.bind(unextend 1 right)(fun b->
          Option.map(fun c->a,b,Some c)(unextend target flag)))
    |E.Binary { f=E.Minus;x=left;y=right;_ }->
        Option.bind(unextend 1 left)(fun a->Option.map(fun b->a,b,None)(unextend 1 right))
    |_ ->None in
  let merge high low = match high,low with
    |E.Unary { f=E.Restrict { lo;hi };x=base;_ },
     E.Unary { f=E.Restrict { lo=0;hi=low_hi };x=other;_ }
      when E.is_equal base other&&lo=low_hi+1&&hi=E.sizeof base-1->base
    |_ ->E.binary E.Concat high low in
  match expression with
  |E.Unary { f=E.Restrict { lo;hi };x=upper;_ }when lo=hi->
      (match subtraction hi upper with
      |Some(hi_a,hi_b,Some(E.Unary { f=E.Restrict { lo=bl;hi=bh };x=lower;_ }))
        when bl=bh&&bl=hi->
          (match subtraction hi lower with
          |Some(lo_a,lo_b,cin)->
              let a=merge hi_a lo_a and b=merge hi_b lo_b in
              if E.sizeof a<>E.sizeof b then None else
              let wide=E.sizeof a in
              let raw=E.binary E.Minus(E.unary(E.Uext 1)a)(E.unary(E.Uext 1)b)in
              let raw=match cin with None->raw|Some bit->
                E.binary E.Minus raw(E.unary(E.Uext wide)bit)in
              let candidate=E.restrict~lo:wide~hi:wide raw in
              if cost candidate<cost expression then Some candidate else None
          |_ ->None)
      |_ ->None)
  |_ ->None

let typed_demorgan_mux_candidate cost expression =
  let and_parts=function E.Binary { f=E.And;x;y;_ }->[x,y;y,x]|_->[]in
  let or_parts=function E.Binary { f=E.Or;x;y;_ }->[x,y;y,x]|_->[]in
  let mask=function
    |E.Unary { f=E.Sext extension;x=condition;_ }
      when E.sizeof condition=1&&extension=E.sizeof expression-1->Some condition
    |_ ->None in
  let answer=and_parts expression|>List.find_map(fun(left,right)->match left with
    |E.Unary { f=E.Not;x=masked;_ }->
        and_parts masked|>List.find_map(fun(mask_node,a)->
          Option.bind(mask mask_node)(fun condition->
            or_parts right|>List.find_map(fun(not_b,other_mask)->match not_b with
              |E.Unary { f=E.Not;x=b;_ }when E.is_equal mask_node other_mask->
                  Some(E.ite condition(E.unary E.Not a)(E.unary E.Not b))
              |_ ->None)))
    |_ ->None)in
  match answer with Some candidate when cost candidate<cost expression->Some candidate|_->None

let typed_barrel_decoder_candidate cost expression =
  let width=E.sizeof expression in
  if width<4||(width land(width-1))<>0 then None else
  let bits=Z.trailing_zeros(Z.of_int width)in
  let count_of_amount=function
    |E.Unary { f=E.Uext _;
        x=E.Unary { f=E.Restrict { lo=0;hi };x=count;_ };_ }
      when hi=bits-2&&E.sizeof count=bits+1->Some count
    |_ ->None in
  let rec find_shift=function
    |E.Binary { f=(E.Lsr|E.Lsl as operation);x=raw_source;y=amount;_ }
      when E.sizeof raw_source=width->
        let source=match operation,raw_source with
          |E.Lsl,E.Ite { t=E.Binary { f=E.Concat;_ };e;_ }->e
          |E.Lsl,E.Ite { t;e=E.Binary { f=E.Concat;_ };_ }->t
          |_ ->raw_source in
        Option.map(fun count->operation,source,count)(count_of_amount amount)
    |E.Unary { x;_ }->find_shift x
    |E.Binary { x;y;_ }->(match find_shift x with Some _ as result->result|None->find_shift y)
    |E.Ite { c;t;e;_ }->(match find_shift c with Some _ as result->result|None->
        match find_shift t with Some _ as result->result|None->find_shift e)
    |_ ->None in
  let rec find_count=function
    |E.Unary { f=E.Restrict _;x=count;_ } when E.sizeof count=bits+1->Some count
    |E.Unary { x;_ }->find_count x
    |E.Binary { x;y;_ }->(match find_count x with Some _ as result->result|None->find_count y)
    |E.Ite { c;t;e;_ }->(match find_count c with Some _ as result->result|None->
        match find_count t with Some _ as result->result|None->find_count e)
    |_ ->None in
  let candidate=match expression with
    |E.Ite _->Option.map(fun(operation,source,count)->
        E.binary operation source(E.unary(E.Uext(width-bits-1))count))(find_shift expression)
    |E.Binary { f=E.Asr;x=source;y=(E.Ite _ as amount);_ }->
        Option.map(fun count->E.binary E.Asr source(E.unary(E.Uext(width-bits-1))count))(find_count amount)
    |_ ->None in
  match candidate with Some value when cost value<cost expression->Some value|_->None

let restrict_pullup_candidate cost expression =
  let candidate=match expression with
    |E.Binary { f=(E.And|E.Or|E.Xor as operation);
        x=E.Unary { f=E.Restrict { lo=0;hi=left_hi };x=left;_ };
        y=E.Unary { f=E.Restrict { lo=0;hi=right_hi };x=right;_ };_ }
      when left_hi=right_hi&&E.sizeof left=E.sizeof right->
        Some(E.restrict~lo:0~hi:left_hi(E.binary operation left right))
    |_ ->None in
  match candidate with Some value when cost value<cost expression->Some value|_->None

let low_zero_algebra_candidate_extended cost expression =
  Option.map
    (fun (cand, smt, lin, ring) -> (cand, smt @ lin, ring))
    (low_zero_algebra_candidate_decomposed_extended cost expression)

let low_zero_ideal_candidate_decomposed cost expression = match expression with
  |E.Binary { f=E.And;_ }|E.Unary { f=E.Restrict { lo=0;_ };_ }->
      low_zero_algebra_candidate_decomposed_extended cost expression
  |_ ->None

let low_zero_algebra_candidate_decomposed cost expression = match expression with
  |E.Binary { f=E.And;_ }|E.Unary { f=E.Restrict { lo=0;_ };_ }->None
  |_ ->low_zero_algebra_candidate_decomposed_extended cost expression

let low_zero_ideal_candidate cost expression = match expression with
  |E.Binary { f=E.And;_ }|E.Unary { f=E.Restrict { lo=0;_ };_ }->
      low_zero_algebra_candidate_extended cost expression
  |_ ->None

let low_zero_local_candidate cost expression = match expression with
  |E.Binary { f=E.And;_ }|E.Unary { f=E.Restrict { lo=0;_ };_ }->None
  |_ ->low_zero_algebra_candidate_extended cost expression

let low_zero_algebra_candidate cost expression = match expression with
  |E.Binary { f=E.And;_ }|E.Unary { f=E.Restrict { lo=0;_ };_ }->None
  |_ ->low_zero_algebra_candidate_extended cost expression

let rec peepholes evaluate expression =
  let width = E.sizeof expression in
  let zero = zeros width and one = integer width 1 in
  let fill = constant width (Z.pred (Z.shift_left Z.one width)) in
  let same = E.is_equal in
  let sign_mask = function
    | E.Unary { f = E.Sext extension;
                x = E.Unary { f = E.Restrict { lo; hi }; x = source; _ }; _ }
      when lo = hi && lo = E.sizeof source - 1
           && extension = E.sizeof source - 1 -> Some source
    | _ -> None
  in
  let rec same_low_slice bits wide narrow =
    bits > 0 && E.sizeof narrow = bits
    && (same narrow (E.restrict ~lo:0 ~hi:(bits - 1) wide)
        || match wide with
          | E.Unary { f = (E.Uext _ | E.Sext _); x = base; _ }
            when E.sizeof base >= bits ->
              (E.sizeof base = bits && same narrow base)
              || same_low_slice bits base narrow
          | E.Unary { f = E.Restrict { lo = 0; hi }; x = base; _ }
            when hi >= bits - 1 -> same_low_slice bits base narrow
          | _ -> false)
  in
  let recombine_slice_pair high low =
    let high_width = E.sizeof high and low_width = E.sizeof low in
    match high with
    | E.Unary { f = E.Restrict { lo; hi }; x = base; _ }
      when lo = low_width && same_low_slice low_width base low ->
        Some (if hi = E.sizeof base - 1 then base else E.restrict ~lo:0 ~hi base)
    | E.Cst value when Bitvector.is_zeros value ->
        (match low with
        | E.Unary { f = E.Uext inner; x = base; _ } ->
            Some (E.unary (E.Uext (inner + high_width)) base)
        | _ -> Some (E.unary (E.Uext high_width) low))
    | E.Unary { f = E.Sext extension;
                x = E.Unary { f = E.Restrict { lo; hi }; x = base; _ }; _ }
      when lo = hi && lo = low_width - 1 && extension = high_width - 1
           && same base low -> Some (E.unary (E.Sext high_width) low)
    | E.Unary { f = E.Restrict { lo; hi }; x = base; _ }
      when high_width = 1 && lo = hi && lo = low_width - 1 && same base low ->
        Some (E.unary (E.Sext 1) low)
    | E.Unary { f = E.Restrict { lo = a; hi = b }; x = base; _ } ->
        (match low with
        | E.Unary { f = E.Restrict { lo = c; hi = d }; x = other; _ }
          when same base other && a = d + 1 ->
            Some (if c = 0 && b = E.sizeof base - 1 then base
                  else E.restrict ~lo:c ~hi:b base)
        | _ -> None)
    | _ -> None
  in
  match expression with
  | E.Binary { f = E.Minus; x = E.Unary { f = E.Minus; x = base; _ };
               y = one; _ }
    when is_number Z.one one -> [ E.unary E.Not base ]
  | E.Binary { f = E.Minus; x = fill; y = base; _ }
    when is_number (Z.pred (Z.shift_left Z.one (E.sizeof base))) fill ->
      [ E.unary E.Not base ]
  | E.Binary { f = E.Plus; x = E.Unary { f = E.Minus; x = base; _ };
               y = fill; _ }
    when is_number (Z.pred (Z.shift_left Z.one (E.sizeof base))) fill ->
      [ E.unary E.Not base ]
  | E.Binary { f = E.Plus; x = fill;
               y = E.Unary { f = E.Minus; x = base; _ }; _ }
    when is_number (Z.pred (Z.shift_left Z.one (E.sizeof base))) fill ->
      [ E.unary E.Not base ]
  | E.Unary { f = E.Minus;
              x = E.Binary { f = E.Mul; x = factor;
                             y = E.Binary { f = E.Minus; x = a; y = b; _ }; _ }; _ }
  | E.Unary { f = E.Minus;
              x = E.Binary { f = E.Mul;
                             x = E.Binary { f = E.Minus; x = a; y = b; _ };
                             y = factor; _ }; _ } ->
      [ E.binary E.Mul factor (E.binary E.Minus b a) ]
  | E.Unary { f = E.Minus;
              x = E.Binary { f = E.Plus; x = base; y = one; _ }; _ }
    when is_number Z.one one -> [ E.unary E.Not base ]
  | E.Unary { f = E.Not;
              x = E.Binary { f = E.Minus; x = base; y = one; _ }; _ }
    when is_number Z.one one -> [ E.unary E.Minus base ]
  | E.Unary { f = E.Not;
              x = E.Binary { f = E.Plus; x = E.Cst fill; y = base; _ }; _ }
    when Bitvector.is_fill fill -> [ E.unary E.Minus base ]
  | E.Unary { f = E.Not;
              x = E.Binary { f = E.Plus; x = base; y = E.Cst fill; _ }; _ }
    when Bitvector.is_fill fill -> [ E.unary E.Minus base ]
  | E.Unary { f = E.Not; x = E.Unary { f = E.Minus; x = base; _ }; _ } ->
      [ E.binary E.Minus base (integer (E.sizeof base) 1) ]
  | E.Binary { f = E.Minus;
               x = E.Binary { f = E.Xor; x = E.Unary { f = E.Not; x = a; _ };
                              y = inner; _ };
               y = E.Unary { f = E.Not; x = base; _ }; _ }
  | E.Binary { f = E.Minus;
               x = E.Binary { f = E.Xor; x = inner;
                              y = E.Unary { f = E.Not; x = a; _ }; _ };
               y = E.Unary { f = E.Not; x = base; _ }; _ } ->
      [ E.binary E.Minus base (E.binary E.Xor a inner) ]
  | E.Binary { f = E.Minus; x = E.Unary { f = E.Not; x = a; _ };
               y = E.Unary { f = E.Not; x = b; _ }; _ } ->
      [ E.binary E.Minus b a ]
  | E.Unary { f = E.Not;
              x = E.Unary { f = E.Sext extension;
                            x = E.Binary { f = E.Eq; x; y; _ }; _ }; _ } ->
      if E.sizeof x = 1 && is_number Z.zero y then [ E.unary (E.Sext extension) x ]
      else if E.sizeof y = 1 && is_number Z.zero x then [ E.unary (E.Sext extension) y ]
      else []
  | E.Unary { f = E.Not; x = E.Binary { f = E.And; x; y; _ }; _ } ->
      let negate = function E.Unary { f = E.Not; x; _ } -> x
                          | value -> E.unary E.Not value in
      [ E.binary E.Or (negate x) (negate y) ]
  | E.Unary { f = E.Not; x = E.Binary { f = E.Or; x; y; _ }; _ } ->
      let negate = function E.Unary { f = E.Not; x; _ } -> x
                          | value -> E.unary E.Not value in
      [ E.binary E.And (negate x) (negate y) ]
  | E.Unary { f = E.Not; x = E.Unary { f = E.Not; x; _ }; _ }
  | E.Unary { f = E.Minus; x = E.Unary { f = E.Minus; x; _ }; _ } -> [ x ]
  | E.Unary { f = E.Minus;
              x = E.Binary { f = E.Plus; x; y; _ }; _ }
    when is_number Z.one x -> [ E.unary E.Not y ]
  | E.Unary { f = E.Minus;
              x = E.Binary { f = E.Plus; x; y; _ }; _ }
    when is_number Z.one y -> [ E.unary E.Not x ]
  | E.Binary { f = E.Mul; x; y; _ }
    when E.sizeof expression = 1 && same x y -> [ x ]
  | E.Binary { f = E.Mul; x = E.Unary { f = E.Minus; x = a; _ };
               y = E.Unary { f = E.Minus; x = b; _ }; _ } ->
      [ E.binary E.Mul a b ]
  | E.Binary { f = E.Concat;
               x = E.Binary { f = E.Concat; x = high; y = middle; _ };
               y = low; _ } ->
      let pair = E.binary E.Concat middle low in
      let nested = peepholes evaluate pair
        |> List.map (fun candidate -> E.binary E.Concat high candidate) in
      nested @ [ E.binary E.Concat high pair ]
  | E.Binary { f = E.Plus; x = E.Unary { f = E.Minus; x = left; _ }; y = right; _ } ->
      [ E.binary E.Minus right left ]
  | E.Binary { f = E.Plus; x = left; y = E.Unary { f = E.Minus; x = right; _ }; _ } ->
      [ E.binary E.Minus left right ]
  | E.Binary { f = E.Xor; x = mask;
               y = E.Ite { c; t = E.Binary { f = E.Xor; x = same_mask; y = yes; _ };
                           e = no; _ }; _ }
    when same mask same_mask -> [ E.ite c yes (E.binary E.Xor mask no) ]
  | E.Binary { f = E.Xor;
               x = E.Ite { c; t = E.Binary { f = E.Xor; x = same_mask; y = yes; _ };
                           e = no; _ }; y = mask; _ }
    when same mask same_mask -> [ E.ite c yes (E.binary E.Xor mask no) ]
  | E.Binary { f = E.Minus;
               x = E.Ite { c; t = E.Binary { f = E.Plus; x = yes; y = mask; _ };
                           e = no; _ }; y = same_mask; _ }
    when same mask same_mask -> [ E.ite c yes (E.binary E.Minus no mask) ]
  | E.Binary { f = E.Plus; x = mask;
               y = E.Ite { c; t = E.Binary { f = E.Minus; x = yes; y = same_mask; _ };
                           e = no; _ }; _ }
    when same mask same_mask -> [ E.ite c yes (E.binary E.Plus mask no) ]
  | E.Unary { f; x; _ } -> (
      let narrow_count width amount = match amount with
        | E.Unary { f = E.Uext _; x = base; _ } when E.sizeof base <= width ->
            if E.sizeof base = width then base
            else E.unary (E.Uext (width - E.sizeof base)) base
        | _ -> E.restrict ~lo:0 ~hi:(width - 1) amount
      in
      let bit_source = function
        | E.Unary { f = E.Restrict { lo = 0; hi = 0 }; x = base; _ } ->
            (match base with
            | E.Unary { f = E.Restrict { lo = 0; _ }; x = wide; _ } -> Some wide
            | _ -> Some base)
        | _ -> None
      in
      let guarded_lane = function
        | E.Binary { f = E.Concat; x = high;
                     y = E.Binary { f = E.Concat; x = E.Cst guard; y = low; _ }; _ }
          when Bitvector.size_of guard = 1 ->
            Some (high, Bitvector.value_of guard, low)
        | E.Binary { f = E.Concat; x = high;
                     y = E.Unary { f = E.Uext 1; x = low; _ }; _ } ->
            Some (high, Z.zero, low)
        | _ -> None
      in
      let swar_guard = match f, x with
        | E.Restrict { lo; hi },
          E.Binary { f = operation; x = left; y = right; _ }
          when operation = E.Plus || operation = E.Minus ->
            (match guarded_lane left, guarded_lane right with
            | Some (high_a, guard_a, low_a), Some (high_b, guard_b, low_b)
              when E.sizeof low_a = E.sizeof low_b
                   && ((operation = E.Plus && Z.equal guard_a Z.zero
                        && Z.equal guard_b Z.zero)
                       || (operation = E.Minus && Z.equal guard_a Z.one
                           && Z.equal guard_b Z.zero)) ->
                let k = E.sizeof low_a in
                if hi < k then
                  let lane = E.binary operation low_a low_b in
                  [ if lo = 0 && hi = k - 1 then lane else E.restrict ~lo ~hi lane ]
                else if lo >= k + 1 then
                  let lane = E.binary operation high_a high_b in
                  let lo = lo - k - 1 and hi = hi - k - 1 in
                  [ if lo = 0 && hi = E.sizeof lane - 1 then lane
                    else E.restrict ~lo ~hi lane ]
                else []
            | _ -> [])
        | _ -> []
      in
      let strip_extended_arithmetic =
        match f with
        | E.Restrict { lo = 0; hi } ->
            let word = function
              | E.Unary { f = E.Uext 1; x; _ } when E.sizeof x = hi + 1 -> Some x
              | _ -> None
            and bit = function
              | E.Unary { f = E.Uext _; x; _ } when E.sizeof x = 1 -> Some x
              | _ -> None
            in
            let subtraction = match x with
              | E.Binary { f = E.Minus;
                           x = E.Binary { f = E.Minus; x = a; y = p; _ };
                           y = q; _ } ->
                  (match word a, word p, bit q, bit p, word q with
                  | Some a, Some b, Some borrow, _, _ ->
                      [ E.binary E.Minus (E.binary E.Minus a b)
                          (E.unary (E.Uext hi) borrow) ]
                  | Some a, _, _, Some borrow, Some b ->
                      [ E.binary E.Minus
                          (E.binary E.Minus a (E.unary (E.Uext hi) borrow)) b ]
                  | _ -> [])
              | E.Binary { f = E.Minus; x = a;
                           y = E.Binary { f = E.Plus; x = p; y = q; _ }; _ } ->
                  let parts = match word p, bit q with
                    | Some b, Some borrow -> Some (b, borrow)
                    | _ -> (match word q, bit p with
                        | Some b, Some borrow -> Some (b, borrow) | _ -> None)
                  in
                  (match word a, parts with
                  | Some a, Some (b, borrow) ->
                      [ E.binary E.Minus a
                          (E.binary E.Plus b (E.unary (E.Uext hi) borrow)) ]
                  | _ -> [])
              | _ -> []
            in
            let rec plus_terms = function
              | E.Binary { f = E.Plus; x; y; _ } -> plus_terms x @ plus_terms y
              | term -> [ term ]
            in
            let terms = plus_terms x in
            if subtraction <> [] then subtraction
            else if List.length terms <> 3 then []
            else
              let bits, words = List.partition
                  (function E.Unary { f = E.Uext _; x; _ } -> E.sizeof x = 1
                          | _ -> false) terms in
              (match words, bits with
              | [ E.Unary { f = E.Uext 1; x = a; _ };
                    E.Unary { f = E.Uext 1; x = b; _ } ],
                [ E.Unary { f = E.Uext _; x = bit; _ } ]
                when E.sizeof a = hi + 1 && E.sizeof b = hi + 1 ->
                  [ E.binary E.Plus (E.binary E.Plus a b)
                      (E.unary (E.Uext hi) bit) ]
              | _ -> [])
        | _ -> []
      in
      let carry_out_recombination =
        match f with
        | E.Restrict { lo; hi } when lo = hi && lo = E.sizeof x - 1 ->
            let rec plus_terms = function
              | E.Binary { f = E.Plus; x; y; _ } -> plus_terms x @ plus_terms y
              | term -> [ term ]
            in
            let terms = plus_terms x in
            let words = List.filter_map (function
              | E.Unary { f = E.Uext 1; x = word; _ } when E.sizeof word = lo -> Some word
              | _ -> None) terms
            and carries = List.filter_map (function
              | E.Unary { f = E.Uext amount; x = carry; _ }
                when amount = lo && E.sizeof carry = 1 -> Some carry
              | _ -> None) terms in
            (match words, carries with
            | [ high_a; high_b ], [ E.Unary { f = E.Restrict { lo = m; hi = mh };
                                              x = low_inner; _ } ] when m = mh ->
                let low_terms = plus_terms low_inner in
                let lows = List.filter_map (function
                  | E.Unary { f = E.Uext 1; x = word; _ } when E.sizeof word = m -> Some word
                  | _ -> None) low_terms
                and cin = List.find_opt (function
                  | E.Unary { f = E.Uext amount; x = bit; _ } ->
                      amount = m && E.sizeof bit = 1
                  | _ -> false) low_terms in
                (match lows with
                | [ low_a; low_b ] ->
                    let wide_a = Option.value (recombine_slice_pair high_a low_a)
                        ~default:(E.binary E.Concat high_a low_a)
                    and wide_b = Option.value (recombine_slice_pair high_b low_b)
                        ~default:(E.binary E.Concat high_b low_b) in
                    if E.sizeof wide_a <> E.sizeof wide_b then [] else
                    let wide = E.sizeof wide_a in
                    let base = E.binary E.Plus (E.unary (E.Uext 1) wide_a)
                        (E.unary (E.Uext 1) wide_b) in
                    let sum = match cin with
                      | Some (E.Unary { x = bit; _ }) ->
                          E.binary E.Plus base (E.unary (E.Uext wide) bit)
                      | _ -> base in
                    [ E.restrict ~lo:wide ~hi:wide sum ]
                | _ -> [])
            | _ -> [])
        | _ -> []
      in
      let composed =
        match f, x with
        | E.Uext extension,
          E.Binary { f = ((E.Plus | E.Minus | E.Mul | E.And | E.Or | E.Xor) as operation);
                     x = left; y = right; _ }
          when extension = E.sizeof expression - 1 ->
            (match bit_source left, bit_source right with
            | Some left, Some right
              when E.sizeof left = E.sizeof expression
                   && E.sizeof right = E.sizeof expression ->
                [ E.binary E.And (integer (E.sizeof expression) 1)
                    (E.binary operation left right) ]
            | _ -> [])
        | E.Uext extension, E.Unary { f = E.Not; x = value; _ }
          when extension = E.sizeof expression - 1 ->
            (match bit_source value with
            | Some source when E.sizeof source = E.sizeof expression ->
                [ E.binary E.And (integer (E.sizeof expression) 1)
                    (E.unary E.Not source) ]
            | _ -> [])
        | E.Restrict { lo = 0; hi },
          E.Binary { f = ((E.Lsl | E.Lsr | E.Asr) as operation);
                     x = E.Unary { f = extension; x = base; _ };
                     y = E.Unary { f = E.Uext _; x = amount; _ }; _ }
          when E.sizeof base = hi + 1 && E.sizeof amount < 30
               && (1 lsl E.sizeof amount) <= hi + 1
               && (match operation, extension with
                   | E.Lsl, (E.Uext _ | E.Sext _)
                   | E.Lsr, E.Uext _ | E.Asr, E.Sext _ -> true
                   | _ -> false) ->
            [ E.binary operation base
                (E.unary (E.Uext (hi + 1 - E.sizeof amount)) amount) ]
        | E.Restrict { lo; hi },
          E.Binary { f = E.Lsl;
                     x = E.Binary { f = E.Concat; x = upper; y = lower; _ };
                     y = amount; _ }
          when same upper lower && lo = E.sizeof upper && hi = (2 * E.sizeof upper) - 1 ->
            let w = E.sizeof upper in
            [ E.binary E.Rol upper (narrow_count w amount) ]
        | E.Restrict { lo = 0; hi },
          E.Binary { f = E.Lsr;
                     x = E.Binary { f = E.Concat; x = upper; y = lower; _ };
                     y = amount; _ }
          when same upper lower && hi = E.sizeof upper - 1 ->
            let w = E.sizeof upper in
            [ E.binary E.Ror upper (narrow_count w amount) ]
        | E.Restrict { lo; hi },
          E.Binary { f = E.Minus;
                     x = E.Unary { f = E.Uext left_ext; x = left; _ };
                     y = E.Unary { f = E.Uext right_ext; x = right; _ }; _ }
          when lo = hi && left_ext >= 1 && right_ext >= 1
               && E.sizeof left + left_ext = lo + 1
               && E.sizeof right + right_ext = lo + 1 ->
            let extend_to width value =
              let amount = width - E.sizeof value in
              if amount = 0 then value else E.unary (E.Uext amount) value
            in
            [ E.binary E.Ult (extend_to lo left) (extend_to lo right) ]
        | E.Restrict { lo; hi },
          E.Unary { f = E.Restrict { lo = inner_lo; _ }; x = base; _ } ->
            [ E.restrict ~lo:(inner_lo + lo) ~hi:(inner_lo + hi) base ]
        | E.Restrict { lo; hi }, E.Unary { f = E.Uext _; x = base; _ }
          when lo >= E.sizeof base -> [ zeros (hi - lo + 1) ]
        | E.Restrict { lo; hi }, E.Unary { f = E.Uext _; x = base; _ }
          when hi < E.sizeof base ->
            [ if lo = 0 && hi = E.sizeof base - 1 then base
              else E.restrict ~lo ~hi base ]
        | E.Restrict { lo; hi }, E.Unary { f = E.Sext _; x = base; _ }
          when hi < E.sizeof base ->
            [ if lo = 0 && hi = E.sizeof base - 1 then base
              else E.restrict ~lo ~hi base ]
        | E.Restrict { lo; hi }, E.Unary { f = E.Sext _; x = base; _ }
          when lo >= E.sizeof base ->
            let sign = E.restrict ~lo:(E.sizeof base - 1)
                ~hi:(E.sizeof base - 1) base in
            [ if hi = lo then sign else E.unary (E.Sext (hi - lo)) sign ]
        | E.Restrict { lo; hi }, E.Binary { f = E.Concat; x = _; y = low; _ }
          when hi < E.sizeof low ->
            [ if lo = 0 && hi = E.sizeof low - 1 then low
              else E.restrict ~lo ~hi low ]
        | E.Restrict { lo; hi }, E.Binary { f = E.Concat; x = high; y = low; _ }
          when lo >= E.sizeof low ->
            let lo = lo - E.sizeof low and hi = hi - E.sizeof low in
            [ if lo = 0 && hi = E.sizeof high - 1 then high
              else E.restrict ~lo ~hi high ]
        | E.Restrict { lo = 0; hi }, base when hi = E.sizeof base - 1 ->
            [ base ]
        | E.Uext outer, E.Unary { f = E.Uext inner; x = base; _ } ->
            [ E.unary (E.Uext (outer + inner)) base ]
        | E.Sext outer,
          E.Unary { f = E.Restrict { lo; hi }; x = (E.Binary { f = E.Asr; _ } as shifted); _ }
          when lo = outer && hi = E.sizeof shifted - 1 -> [ shifted ]
        | E.Sext outer, E.Unary { f = E.Sext inner; x = base; _ } ->
            [ E.unary (E.Sext (outer + inner)) base ]
        | E.Sext extension,
          E.Binary { f = E.Asr; x = base;
                     y = E.Unary { f = E.Uext inner; x = amount; _ }; _ } ->
            [ E.binary E.Asr (E.unary (E.Sext extension) base)
                (E.unary (E.Uext (inner + extension)) amount) ]
        | E.Sext extension,
          E.Binary { f = E.Asr; x = base;
                     y = E.Unary { f = E.Sext inner; x = amount; _ }; _ } ->
            [ E.binary E.Asr (E.unary (E.Sext extension) base)
                (E.unary (E.Sext (inner + extension)) amount) ]
        | E.Restrict { lo = 0; hi },
          E.Unary { f = (E.Uext _ | E.Sext _); x = base; _ }
          when hi < E.sizeof base ->
            [ if hi = E.sizeof base - 1 then base else E.restrict ~lo:0 ~hi base ]
        | E.Restrict { lo = 0; hi },
          E.Binary { f = (E.Plus | E.Minus | E.Mul | E.And | E.Or | E.Xor as op);
                     x = E.Unary { f = (E.Uext _ | E.Sext _); x = left; _ };
                     y = E.Unary { f = (E.Uext _ | E.Sext _); x = right; _ }; _ }
          when E.sizeof left = hi + 1 && E.sizeof right = hi + 1 ->
            [ E.binary op left right ]
        | _ -> []
      in
      match constant_value x with
      | Some value -> swar_guard @ strip_extended_arithmetic
                      @ carry_out_recombination @ composed
                      @ (try [ E.constant (Term.Bv.unary f value) ] with _ -> [])
      | None -> swar_guard @ strip_extended_arithmetic
                  @ carry_out_recombination @ composed)
  | E.Binary { f = E.Minus; x = E.Cst fill;
               y = E.Binary { f = E.Mul; x = E.Cst coefficient; y = body; _ }; _ }
  | E.Binary { f = E.Minus; x = E.Cst fill;
               y = E.Binary { f = E.Mul; x = body; y = E.Cst coefficient; _ }; _ }
    when Bitvector.is_fill fill ->
      [ E.unary E.Not (E.binary E.Mul (E.constant coefficient) body) ]
  | E.Binary { f = E.Plus; x = E.Cst fill;
               y = E.Binary { f = E.Minus; x = a; y = b; _ }; _ }
    when Bitvector.is_fill fill
         && (match b with E.Binary { f = (E.Plus | E.Minus | E.Mul); _ } -> false | _ -> true) ->
      [ E.binary E.Plus a (E.unary E.Not b) ]
  | E.Binary { f = E.Plus; x = E.Binary { f = E.Minus; x = a; y = b; _ };
               y = E.Cst fill; _ }
    when Bitvector.is_fill fill
         && (match b with E.Binary { f = (E.Plus | E.Minus | E.Mul); _ } -> false | _ -> true) ->
      [ E.binary E.Plus a (E.unary E.Not b) ]
  | E.Binary { f = E.Plus; x = E.Cst fill;
               y = E.Binary { f = E.Mul; x = E.Cst coefficient; y = body; _ }; _ }
  | E.Binary { f = E.Plus;
               x = E.Binary { f = E.Mul; x = E.Cst coefficient; y = body; _ };
               y = E.Cst fill; _ }
  | E.Binary { f = E.Plus; x = E.Cst fill;
               y = E.Binary { f = E.Mul; x = body; y = E.Cst coefficient; _ }; _ }
  | E.Binary { f = E.Plus;
               x = E.Binary { f = E.Mul; x = body; y = E.Cst coefficient; _ };
               y = E.Cst fill; _ }
    when Bitvector.is_fill fill ->
      let positive = Bitvector.neg coefficient in
      [ E.unary E.Not (E.binary E.Mul (E.constant positive) body) ]
  | E.Binary { f = E.Minus;
               x = E.Binary { f = E.Mul; x = E.Cst coefficient; y = body; _ };
               y = one; _ }
    when is_number Z.one one ->
      [ E.unary E.Not
          (E.binary E.Mul (E.constant (Bitvector.neg coefficient)) body) ]
  | E.Binary { f = E.Minus;
               x = E.Binary { f = E.Mul; x = body; y = E.Cst coefficient; _ };
               y = one; _ }
    when is_number Z.one one ->
      [ E.unary E.Not
          (E.binary E.Mul (E.constant (Bitvector.neg coefficient)) body) ]
  | E.Binary { f = E.And; x = (E.Cst _ as mask);
               y = E.Unary { f = E.Not;
                             x = E.Unary { f = E.Sext _; x = condition; _ }; _ }; _ }
    when E.sizeof condition = 1 ->
      let value = match mask with E.Cst value -> Bitvector.value_of value | _ -> Z.zero in
      let shifted = if Z.popcount value = 1 then
          [ E.binary E.Lsl
              (E.unary (E.Uext (E.sizeof mask - 1)) (E.unary E.Not condition))
              (integer (E.sizeof mask) (Z.trailing_zeros value)) ]
        else [] in
      shifted @ [ E.ite condition (zeros (E.sizeof mask)) mask ]
  | E.Binary { f = E.And;
               x = E.Unary { f = E.Not;
                             x = E.Unary { f = E.Sext _; x = condition; _ }; _ };
               y = (E.Cst _ as mask); _ }
    when E.sizeof condition = 1 ->
      let value = match mask with E.Cst value -> Bitvector.value_of value | _ -> Z.zero in
      let shifted = if Z.popcount value = 1 then
          [ E.binary E.Lsl
              (E.unary (E.Uext (E.sizeof mask - 1)) (E.unary E.Not condition))
              (integer (E.sizeof mask) (Z.trailing_zeros value)) ]
        else [] in
      shifted @ [ E.ite condition (zeros (E.sizeof mask)) mask ]
  | E.Binary { f = E.Minus;
               x = E.Binary { f = E.Plus; x = left; y = right; _ };
               y = E.Binary { f = E.Plus; x = a; y = b; _ }; _ }
    when (match left with E.Binary { f = E.And; x; y; _ } ->
            (same x a && same y b) || (same x b && same y a) | _ -> false)
         || (match right with E.Binary { f = E.And; x; y; _ } ->
            (same x a && same y b) || (same x b && same y a) | _ -> false) ->
      let matches = function
        | E.Binary { f = E.And; x; y; _ } ->
            (same x a && same y b) || (same x b && same y a)
        | _ -> false
      in
      if matches left then [ E.binary E.Minus right (E.binary E.Or a b) ]
      else if matches right then [ E.binary E.Minus left (E.binary E.Or a b) ]
      else []
  | E.Binary { f = E.Eq;
               x = E.Binary { f = (E.Xor | E.Minus); x = a; y = b; _ };
               y = zero; _ }
    when is_number Z.zero zero -> [ E.binary E.Eq a b ]
  | E.Binary { f = E.Eq; x = zero;
               y = E.Binary { f = (E.Xor | E.Minus); x = a; y = b; _ }; _ }
    when is_number Z.zero zero -> [ E.binary E.Eq a b ]
  | E.Binary { f = E.And;
               x = E.Unary { f = E.Not;
                             x = E.Unary { f = E.Sext _; x = condition; _ }; _ };
               y = value; _ }
    when E.sizeof condition = 1 ->
      [ E.ite condition (zeros (E.sizeof value)) value ]
  | E.Binary { f = E.And; x = value;
               y = E.Unary { f = E.Not;
                             x = E.Unary { f = E.Sext _; x = condition; _ }; _ }; _ }
    when E.sizeof condition = 1 ->
      [ E.ite condition (zeros (E.sizeof value)) value ]
  | E.Binary { f = E.And; x = E.Cst mask;
               y = E.Unary { f = (E.Uext _ | E.Sext _); x = child; _ }; _ }
    when Z.equal (Bitvector.value_of mask) Z.one ->
      [ E.unary (E.Uext (E.sizeof expression - 1))
          (E.restrict ~lo:0 ~hi:0 child) ]
  | E.Binary { f = E.And;
               x = E.Unary { f = (E.Uext _ | E.Sext _); x = child; _ };
               y = E.Cst mask; _ }
    when Z.equal (Bitvector.value_of mask) Z.one ->
      [ E.unary (E.Uext (E.sizeof expression - 1))
          (E.restrict ~lo:0 ~hi:0 child) ]
  | E.Binary { f = E.And; x = E.Cst mask;
               y = E.Unary { f = (E.Uext _ | E.Sext _);
                             x = E.Unary { f = E.Restrict { lo = 0; hi }; x = base; _ }; _ }; _ }
  | E.Binary { f = E.And;
               x = E.Unary { f = (E.Uext _ | E.Sext _);
                             x = E.Unary { f = E.Restrict { lo = 0; hi }; x = base; _ }; _ };
               y = E.Cst mask; _ }
    when Z.lt (Bitvector.value_of mask) (Z.shift_left Z.one (hi + 1)) ->
      [ E.binary E.And (E.constant mask) base ]
  | E.Binary { f; x; y; _ } ->
      let folded =
        match constant_value x, constant_value y with
        | Some _, Some _ -> (try [ E.constant (evaluate expression 0) ] with _ -> [])
        | _ -> []
      in
      let xor_delta () =
        let and_other source = function
          | E.Binary { f = E.And; x; y; _ } when same x source -> Some y
          | E.Binary { f = E.And; x; y; _ } when same y source -> Some x
          | _ -> None
        in
        let scaled expected source = function
          | E.Binary { f = E.Mul; x; y; _ } ->
              let check coefficient body = match constant_value coefficient,
                                                   and_other source body with
                | Some value, Some other
                  when Z.equal (Bitvector.value_of value) expected -> Some other
                | _ -> None
              in
              (match check x y with Some _ as result -> result | None -> check y x)
          | _ -> None
        in
        if f = E.Plus then
          let negative_two = Z.sub (Z.shift_left Z.one width) (Z.of_int 2) in
          let combine source term = match scaled negative_two source term with
            | Some other -> [ E.binary E.Minus (E.binary E.Xor source other) other ]
            | None -> []
          in combine x y @ combine y x
        else if f = E.Minus then
          (match scaled (Z.of_int 2) x y with
          | Some other -> [ E.binary E.Minus (E.binary E.Xor x other) other ]
          | None -> [])
        else []
      in
      let parity_xor () =
        if f <> E.Minus then []
        else
          let low_bit source = function
            | E.Unary { f = E.Uext _;
                        x = E.Unary { f = E.Restrict { lo = 0; hi = 0 }; x; _ }; _ } ->
                same x source
            | E.Binary { f = E.And; x; y; _ } ->
                (same x source && is_number Z.one y)
                || (same y source && is_number Z.one x)
            | _ -> false
          in
          let scaled_low source = match x with
            | E.Binary { f = E.Mul; x = left; y = right; _ } ->
                (is_number (Z.of_int 2) left && low_bit source right)
                || (is_number (Z.of_int 2) right && low_bit source left)
            | _ -> false
          in
          if scaled_low y then
            [ E.binary E.Minus one (E.binary E.Xor y one) ] else []
      in
      let flat_concat_merge () =
        if f <> E.Concat then []
        else
          let rec flatten acc = function
            | E.Binary { f = E.Concat; x; y; _ } -> flatten (flatten acc y) x
            | leaf -> leaf :: acc
          in
          let leaves = flatten [] expression in
          if List.length leaves < 2 || List.length leaves > 16 then []
          else
            let simplify lo hi base =
              if lo = 0 && hi = E.sizeof base - 1 then base
              else E.restrict ~lo ~hi base
            in
            let rec merge changed result = function
              | E.Unary { f = E.Restrict { lo = a; hi = b }; x = base; _ }
                :: E.Unary { f = E.Restrict { lo = c; hi = d }; x = other; _ }
                :: rest when same base other && a = d + 1 ->
                  merge true result (simplify c b base :: rest)
              | head :: rest -> merge changed (head :: result) rest
              | [] -> List.rev result, changed
            in
            let merged, changed = merge false [] leaves in
            if not changed then [] else
              match merged with
              | head :: tail -> [ List.fold_left (E.binary E.Concat) head tail ]
              | [] -> []
      in
      let bitwise_concat_factoring () =
        if f <> E.Concat then []
        else
          let rec flatten acc = function
            | E.Binary { f = E.Concat; x; y; _ } -> flatten (flatten acc y) x
            | leaf -> leaf :: acc
          in
          let leaves = flatten [] expression in
          if List.length leaves < 2 || List.length leaves > 16 then []
          else
            let parts = List.map (function
              | E.Binary { f = ((E.And | E.Or | E.Xor) as operation); x; y; _ } ->
                  Some (operation, x, y)
              | _ -> None) leaves
            in
            if not (List.for_all Option.is_some parts) then []
            else
              let parts = List.map Option.get parts in
              let operation, _, _ = List.hd parts in
              if not (List.for_all (fun (op, _, _) -> op = operation) parts) then []
              else
                let raw_adjacent high low = match high, low with
                  | E.Unary { f = E.Restrict { lo = a; _ }; x = base; _ },
                    E.Unary { f = E.Restrict { hi = d; _ }; x = other; _ } ->
                      same base other && a = d + 1
                  | _ -> false
                in
                let adjacent high low =
                  let high_leaves = flatten [] high and low_leaves = flatten [] low in
                  match List.rev high_leaves, low_leaves with
                  | high_tail :: _, low_head :: _ -> raw_adjacent high_tail low_head
                  | _ -> false
                in
                let rec align previous_left previous_right result = function
                  | [] -> List.rev result
                  | (op, a, b) :: rest ->
                      let normal = (match previous_left with Some p -> adjacent p a | None -> false)
                                   |> fun x -> (if x then 1 else 0)
                                   + (match previous_right with Some p -> if adjacent p b then 1 else 0 | None -> 0) in
                      let swapped = (match previous_left with Some p -> if adjacent p b then 1 else 0 | None -> 0)
                                    + (match previous_right with Some p -> if adjacent p a then 1 else 0 | None -> 0) in
                      if swapped > normal then align (Some b) (Some a) ((op,b,a)::result) rest
                      else align (Some a) (Some b) ((op,a,b)::result) rest
                in
                let parts = align None None [] parts in
                let merge values =
                  let simplify lo hi base =
                    if lo = 0 && hi = E.sizeof base - 1 then base
                    else E.restrict ~lo ~hi base
                  in
                  let rec loop changed result = function
                    | E.Unary { f = E.Restrict { lo = a; hi = b }; x = base; _ }
                      :: E.Unary { f = E.Restrict { lo = c; hi = d }; x = other; _ }
                      :: rest when same base other && a = d + 1 ->
                        loop true result (simplify c b base :: rest)
                    | head :: rest -> loop changed (head :: result) rest
                    | [] -> List.rev result, changed
                  in
                  loop false [] values
                in
                let left_values = List.concat_map (fun (_, a, _) -> flatten [] a) parts
                and right_values = List.concat_map (fun (_, _, b) -> flatten [] b) parts in
                let left, left_changed = merge left_values
                and right, right_changed = merge right_values in
                if not left_changed && not right_changed then []
                else
                  let concat = function
                    | [] -> assert false
                    | head :: tail -> List.fold_left (E.binary E.Concat) head tail
                  in
                  [ E.binary operation (concat left) (concat right) ]
      in
      let limb_recombination () =
        if f <> E.Concat then []
        else
          let raw_low = y in
          let k = E.sizeof raw_low and high_width = E.sizeof x in
          let low_part = match raw_low with
            | E.Unary { f = E.Restrict { lo = 0; hi }; x = inner; _ }
              when hi = k - 1 -> inner
            | value -> value
          in
          let high_part = x in
          let bit_extension target = function
            | bit when target = 1 && E.sizeof bit = 1 -> Some bit
            | E.Unary { f = E.Uext amount; x = bit; _ }
              when E.sizeof bit = 1 && amount = target - 1 -> Some bit
            | _ -> None
          in
          let rec plus_terms node = match node with
            | E.Binary { f = E.Plus; x; y; _ } -> plus_terms x @ plus_terms y
            | term -> [ term ]
          in
          let recombine_pair high_a low_a high_b low_b =
            let first = recombine_slice_pair high_a low_a
            and second = recombine_slice_pair high_b low_b in
            match first, second with
            | Some a, Some b -> Some (a, b)
            | Some a, None ->
                let b = E.binary E.Concat high_b low_b in
                if E.sizeof a = E.sizeof b then Some (a, b) else None
            | None, Some b ->
                let a = E.binary E.Concat high_a low_a in
                if E.sizeof a = E.sizeof b then Some (a, b) else None
            | None, None -> None
          in
          let choose_add high_terms low_a low_b carry_in =
            let highs = List.filter
                (fun term -> Option.is_none (bit_extension high_width term)) high_terms in
            let has_flag = List.exists (fun term -> Option.is_some (bit_extension high_width term)) high_terms in
            match highs with
            | [ first; second ] when has_flag ->
                let pair =
                  match recombine_pair first low_a second low_b with
                  | Some pair -> Some pair
                  | None -> recombine_pair second low_a first low_b
                in
                (match pair with
                | Some (wide_a, wide_b) ->
                    let base = E.binary E.Plus wide_a wide_b in
                    [ match carry_in with None -> base
                      | Some bit -> E.binary E.Plus base
                          (E.unary (E.Uext (k + high_width - 1)) bit) ]
                | None -> [])
            | _ -> []
          in
          let add = match low_part with
            | E.Binary { f = E.Plus; x = low_a; y = low_b; _ } ->
                choose_add (plus_terms high_part) low_a low_b None
            | _ -> []
          in
          let add_with_carry =
            let terms = plus_terms low_part in
            let bits = List.filter_map (bit_extension k) terms
            and lows = List.filter (fun term -> Option.is_none (bit_extension k term)) terms in
            match lows, bits with
            | [ low_a; low_b ], [ cin ] ->
                choose_add (plus_terms high_part) low_a low_b (Some cin)
            | _ -> []
          in
          let subtraction_parts target expression =
            match expression with
            | E.Binary { f = E.Minus;
                         x = E.Binary { f = E.Minus; x = a; y = b; _ };
                         y = flag; _ } when Option.is_some (bit_extension target flag) ->
                Some (a, b, Option.get (bit_extension target flag))
            | E.Binary { f = E.Minus;
                         x = E.Binary { f = E.Minus; x = a; y = flag; _ };
                         y = b; _ } when Option.is_some (bit_extension target flag) ->
                Some (a, b, Option.get (bit_extension target flag))
            | E.Binary { f = E.Minus; x = a;
                         y = E.Binary { f = E.Plus; x = b; y = flag; _ }; _ }
              when Option.is_some (bit_extension target flag) ->
                Some (a, b, Option.get (bit_extension target flag))
            | E.Binary { f = E.Minus; x = a;
                         y = E.Binary { f = E.Plus; x = flag; y = b; _ }; _ }
              when Option.is_some (bit_extension target flag) ->
                Some (a, b, Option.get (bit_extension target flag))
            | _ -> None
          in
          let zero_high = match low_part, high_part with
            | E.Binary { f = E.Minus; x = low_a; y = low_b; _ },
              E.Binary { f = E.Minus; x = high_a; y = flag; _ }
              when Option.is_some (bit_extension high_width flag) ->
                (match recombine_slice_pair high_a low_a with
                | Some wide_a ->
                    [ E.binary E.Minus wide_a (E.unary (E.Uext high_width) low_b) ]
                | None -> [])
            | E.Binary { f = E.Plus; x = low_a; y = low_b; _ },
              E.Binary { f = E.Plus; x = high_a; y = flag; _ }
              when Option.is_some (bit_extension high_width flag) ->
                (match recombine_slice_pair high_a low_a with
                | Some wide_a ->
                    [ E.binary E.Plus wide_a (E.unary (E.Uext high_width) low_b) ]
                | None -> [])
            | _ -> []
          in
          let sub = match low_part, subtraction_parts high_width high_part with
            | E.Binary { f = E.Minus; x = low_a; y = low_b; _ },
              Some (high_a, high_b, _) ->
                (match recombine_pair high_a low_a high_b low_b with
                | Some (wide_a, wide_b) -> [ E.binary E.Minus wide_a wide_b ]
                | _ -> [])
            | _ -> []
          in
          let sub_with_borrow =
            match subtraction_parts k low_part, subtraction_parts high_width high_part with
            | Some (low_a, low_b, bin), Some (high_a, high_b, _) ->
                (match recombine_pair high_a low_a high_b low_b with
                | Some (wide_a, wide_b) ->
                    [ E.binary E.Minus (E.binary E.Minus wide_a wide_b)
                        (E.unary (E.Uext (k + high_width - 1)) bin) ]
                | _ -> [])
            | _ -> []
          in
          zero_high @ add @ add_with_carry @ sub @ sub_with_borrow
      in
      let boolean_factoring () =
        let factor outer inner rebuild =
          if f <> outer then []
          else match x, y with
            | E.Binary { f = left_op; x = a1; y = a2; _ },
              E.Binary { f = right_op; x = b1; y = b2; _ }
              when left_op = inner && right_op = inner ->
                [ a1, a2, b1, b2; a1, a2, b2, b1;
                  a2, a1, b1, b2; a2, a1, b2, b1 ]
                |> List.filter_map (fun (mask1, other1, mask2, other2) ->
                       if same mask1 mask2 then
                         Some (E.binary rebuild mask1 (E.binary outer other1 other2))
                       else None)
            | _ -> []
        in
        factor E.Xor E.And E.And @ factor E.Or E.And E.And
        @ factor E.And E.Or E.Or
      in
      let complement_product () =
        if f <> E.Mul then []
        else
          let rec sum_terms = function
            | E.Binary { f = E.Plus; x; y; _ } -> sum_terms x @ sum_terms y
            | term -> [ term ]
          in
          let combine negated other = match negated with
            | E.Unary { f = E.Not; x = a; _ } ->
                let terms = sum_terms other in
                let one, rest = List.partition (is_number Z.one) terms in
                let complement = function
                  | E.Unary { f = E.Not; x; _ } -> Some x
                  | E.Binary { f = E.And; x; y; _ } ->
                      (match x, y with
                      | E.Unary { f = E.Not; x = p; _ }, q
                      | q, E.Unary { f = E.Not; x = p; _ } ->
                          Some (E.binary E.Or p (E.unary E.Not q))
                      | _ -> None)
                  | _ -> None
                in
                (match one, rest with
                | [ _ ], [ first; second ] ->
                    (match complement first, complement second with
                    | Some c, None ->
                        [ E.binary E.Mul (E.binary E.Plus a (integer width 1))
                            (E.binary E.Minus c second) ]
                    | None, Some c ->
                        [ E.binary E.Mul (E.binary E.Plus a (integer width 1))
                            (E.binary E.Minus c first) ]
                    | _ -> [])
                | _ -> [])
            | _ -> []
          in combine x y @ combine y x
      in
      let boolean_factoring_candidates = boolean_factoring () in
      let count_assembly () =
        if f <> E.Plus && f <> E.Or && f <> E.Xor then []
        else
          let low = function
            | E.Unary { f = E.Uext extension; x = bits; _ }
              when extension = width - E.sizeof bits -> Some bits
            | _ -> None
          in
          let high k = function
            | E.Binary { f = E.And; x; y; _ } ->
                let parse mask value = match constant_value mask, value with
                  | Some mask, E.Unary { f = E.Sext _; x = bit; _ }
                    when E.sizeof bit = 1
                         && Z.equal (Bitvector.value_of mask) (Z.shift_left Z.one k) ->
                      Some bit
                  | Some mask, E.Unary { f = E.Not;
                                         x = E.Unary { f = E.Sext _; x = bit; _ }; _ }
                    when E.sizeof bit = 1
                         && Z.equal (Bitvector.value_of mask) (Z.shift_left Z.one k) ->
                      Some (E.unary E.Not bit)
                  | _ -> None
                in (match parse x y with Some _ as result -> result | None -> parse y x)
            | E.Ite { c; t; e; _ } when E.sizeof c = 1 ->
                if is_number (Z.shift_left Z.one k) t && is_number Z.zero e then Some c
                else if is_number Z.zero t && is_number (Z.shift_left Z.one k) e
                then Some (E.unary E.Not c) else None
            | _ -> None
          in
          let combine low_term high_term = match low low_term with
            | Some bits ->
                let k = E.sizeof bits in
                if k < width then Option.to_list (Option.map (fun bit ->
                    E.unary (E.Uext (width - k - 1))
                      (E.binary E.Concat bit bits)) (high k high_term))
                else []
            | None -> []
          in combine x y @ combine y x
      in
      let shifted_uext_packing () =
        if f <> E.Or && f <> E.Xor && f <> E.Plus then []
        else
          let width = E.sizeof expression in
          let rec flatten acc node =
            if List.length acc > 8 then acc
            else match node with
              | E.Binary { f = operation; x; y; _ } when operation = f ->
                  flatten (flatten acc x) y
              | leaf -> leaf :: acc
          in
          let leaves = flatten [] expression in
          let slice = function
            | E.Unary { f = E.Uext _; x = value; _ } as whole
              when E.sizeof whole = width -> Some (0, E.sizeof value - 1, value)
            | E.Binary { f = E.Lsl;
                         x = (E.Unary { f = E.Uext _; x = value; _ } as whole);
                         y = E.Cst amount; _ }
              when E.sizeof whole = width ->
                let shift = Bitvector.value_of amount in
                if Z.fits_int shift then
                  let lo = Z.to_int shift and size = E.sizeof value in
                  if lo >= 0 && lo + size <= width then Some (lo, lo + size - 1, value)
                  else None
                else None
            | _ -> None
          in
          if List.length leaves < 2 || List.length leaves > 8 then []
          else let whole = match List.map slice leaves with
            | slices when List.for_all Option.is_some slices ->
                let slices = List.map Option.get slices
                  |> List.sort (fun (a, _, _) (b, _, _) -> Int.compare a b) in
                let rec contiguous = function
                  | [] | [ _ ] -> true
                  | (_, hi, _) :: ((lo, _, _) :: _ as rest) ->
                      hi + 1 = lo && contiguous rest
                in
                if not (contiguous slices) then []
                else
                  let lo_min, _, low = List.hd slices in
                  let packed = List.fold_left
                    (fun acc (_, _, value) -> E.binary E.Concat value acc)
                    low (List.tl slices) in
                  let total = E.sizeof packed in
                  let widened =
                    if total = width then packed
                    else E.unary (E.Uext (width - total)) packed
                  in
                  [ if lo_min = 0 then widened
                    else E.binary E.Lsl widened (integer width lo_min) ]
            | _ -> []
          in
          let array = Array.of_list leaves and paired = ref [] in
          for i = 0 to Array.length array - 1 do
            for j = i + 1 to Array.length array - 1 do
              match slice array.(i), slice array.(j) with
              | Some (lo1, hi1, value1), Some (lo2, hi2, value2)
                when hi1 + 1 = lo2 || hi2 + 1 = lo1 ->
                  let lo, high, low =
                    if lo1 < lo2 then lo1, value2, value1 else lo2, value1, value2 in
                  let packed = E.binary E.Concat high low in
                  let widened = if E.sizeof packed = width then packed
                    else E.unary (E.Uext (width - E.sizeof packed)) packed in
                  let packed = if lo = 0 then widened
                    else E.binary E.Lsl widened (integer width lo) in
                  let terms = ref [ packed ] in
                  Array.iteri (fun index value ->
                      if index <> i && index <> j then terms := value :: !terms) array;
                  (match !terms with
                  | head :: tail -> paired := List.fold_left (E.binary f) head tail :: !paired
                  | [] -> ())
              | _ -> ()
            done
          done;
          whole @ !paired
      in
      let wrap_extend () =
        let extension = function
          | E.Unary { f = E.Uext amount; x = base; _ } -> Some (amount, base)
          | _ -> None
        in
        let sign_bit source = function
          | E.Unary { f = E.Restrict { lo; hi }; x; _ } ->
              lo = hi && lo = E.sizeof source - 1 && same x source
          | _ -> false
        in
        let shifted_sign source amount = function
          | E.Binary { f = E.Lsl;
                       x = E.Unary { f = E.Uext _; x = bit; _ };
                       y = E.Cst shift; _ } ->
              sign_bit source bit && Z.equal (Bitvector.value_of shift) (Z.of_int amount)
          | _ -> false
        in
        let sext_subtraction () = match f, extension x with
          | E.Minus, Some (amount, source)
            when amount >= 1 && shifted_sign source (E.sizeof source) y ->
              [ E.unary (E.Sext amount) source ]
          | _ -> []
        in
        let borrow_correction source_a source_b wide_width = function
          | E.Binary { f = E.Mul; x; y; _ } ->
              let check coefficient bit =
                match constant_value coefficient, bit with
                | Some coefficient, E.Unary { f = E.Uext _;
                                              x = E.Binary { f = E.Ult; x = a; y = b; _ }; _ } ->
                    Z.equal (Bitvector.value_of coefficient)
                      (Z.shift_left Z.one (E.sizeof source_a))
                    && Bitvector.size_of coefficient = wide_width
                    && same a source_a && same b source_b
                | _ -> false
              in check x y || check y x
          | E.Binary { f = E.Lsl;
                       x = E.Unary { f = E.Uext _;
                                     x = E.Binary { f = E.Ult; x = a; y = b; _ }; _ };
                       y = E.Cst shift; _ } ->
              same a source_a && same b source_b
              && Z.equal (Bitvector.value_of shift) (Z.of_int (E.sizeof source_a))
          | _ -> false
        in
        let wrapped_sub base correction = match base with
          | E.Binary { f = E.Minus; x = left; y = right; _ } ->
              (match extension left, extension right with
              | Some (left_ext, a), Some (right_ext, b)
                when left_ext = right_ext && E.sizeof a = E.sizeof b
                     && borrow_correction a b (E.sizeof base) correction ->
                  [ E.unary (E.Uext left_ext) (E.binary E.Minus a b) ]
              | _ -> [])
          | _ -> []
        in
        let scaled_bit expected predicate = function
          | E.Binary { f = E.Mul; x; y; _ } ->
              let check coefficient bit = match constant_value coefficient, bit with
                | Some value, E.Unary { f = E.Uext _; x = flag; _ } ->
                    Z.equal (Bitvector.value_of value) expected && predicate flag
                | _ -> false
              in check x y || check y x
          | _ -> false
        in
        let carry a b = function
          | E.Binary { f = E.Ult;
                       x = E.Binary { f = E.Plus; x; y; _ }; y = bound; _ } ->
              ((same x a && same y b) || (same x b && same y a))
              && (same bound a || same bound b)
          | E.Unary { f = E.Restrict { lo; hi };
                      x = E.Binary { f = E.Plus;
                                     x = E.Unary { f = E.Uext 1; x = x; _ };
                                     y = E.Unary { f = E.Uext 1; x = y; _ }; _ }; _ } ->
              lo = E.sizeof a && hi = lo
              && ((same x a && same y b) || (same x b && same y a))
          | _ -> false
        in
        let wrapped_add base correction = match base with
          | E.Binary { f = E.Plus; x = left; y = right; _ } ->
              (match extension left, extension right with
              | Some (left_ext, a), Some (right_ext, b)
                when left_ext = right_ext && E.sizeof a = E.sizeof b ->
                  let wide = E.sizeof base and bit = E.sizeof a in
                  let negative_power = Z.sub (Z.shift_left Z.one wide)
                      (Z.shift_left Z.one bit) in
                  if scaled_bit negative_power (carry a b) correction then
                    [ E.unary (E.Uext left_ext) (E.binary E.Plus a b) ] else []
              | _ -> [])
          | _ -> []
        in
        let wrapped_signed base correction = match extension base with
          | Some (amount, source) when amount >= 1 ->
              let wide = E.sizeof base and bit = E.sizeof source in
              let negative_power = Z.sub (Z.shift_left Z.one wide)
                  (Z.shift_left Z.one bit) in
              if scaled_bit negative_power (sign_bit source) correction then
                [ E.unary (E.Sext amount) source ] else []
          | _ -> []
        in
        let flat_wrap () =
          let rec flatten sign node result =
            if List.length result > 4 then result
            else match node with
              | E.Binary { f = E.Plus; x; y; _ } ->
                  flatten sign y (flatten sign x result)
              | E.Binary { f = E.Minus; x; y; _ } ->
                  flatten (not sign) y (flatten sign x result)
              | E.Unary { f = E.Minus; x; _ } -> flatten (not sign) x result
              | term -> (sign, term) :: result
          in
          let terms = flatten true expression [] |> List.rev |> Array.of_list in
          if Array.length terms < 3 || Array.length terms > 4 then []
          else
            let scaled power (sign, term) =
              let rec inspect sign = function
                | E.Unary { f = E.Minus; x; _ } -> inspect (not sign) x
                | E.Binary { f = E.Mul; x; y; _ } ->
                    (match constant_value x, constant_value y with
                    | Some value, _ | _, Some value ->
                        let value = Bitvector.value_of value in
                        Z.equal value power
                        || Z.equal value (Z.sub (Z.shift_left Z.one width) power)
                    | _ -> false)
                | _ -> false
              in inspect sign term
            in
            let results = ref [] in
            for i = 0 to Array.length terms - 1 do
              for j = i + 1 to Array.length terms - 1 do
                match extension (snd terms.(i)), extension (snd terms.(j)) with
                | Some (ei, a), Some (ej, b)
                  when ei = ej && ei >= 1 && E.sizeof a = E.sizeof b ->
                    let power = Z.shift_left Z.one (E.sizeof a) in
                    let corrections = ref true in
                    Array.iteri (fun index term ->
                        if index <> i && index <> j && not (scaled power term) then
                          corrections := false) terms;
                    if !corrections then (
                      let sign_a = fst terms.(i) and sign_b = fst terms.(j) in
                      let body, outer_sign =
                        if sign_a then
                          (E.binary (if sign_b then E.Plus else E.Minus) a b, true)
                        else
                          (E.binary (if sign_b then E.Minus else E.Plus) b a,
                           not sign_b)
                      in
                      let offer extension =
                        let value = E.unary extension body in
                        results := (if outer_sign then value else E.unary E.Minus value)
                          :: !results
                      in
                      offer (E.Uext ei); offer (E.Sext ei))
                | _ -> ()
              done
            done;
            !results
        in
        let carry_strip () = match f, x, y with
          | E.Minus,
            E.Binary { f = E.Plus;
                       x = E.Unary { f = E.Uext left_ext; x = a; _ };
                       y = E.Unary { f = E.Uext right_ext; x = b; _ }; _ },
            E.Binary { f = E.Lsl; x = E.Unary { f = E.Uext _; x = carry; _ };
                       y = E.Cst amount; _ }
            when left_ext = right_ext && E.sizeof a = E.sizeof b
                 && Z.equal (Bitvector.value_of amount) (Z.of_int (E.sizeof a)) ->
              (match carry with
              | E.Unary { f = E.Restrict { lo; hi };
                          x = E.Binary { f = E.Plus;
                                         x = E.Unary { f = E.Uext 1; x = aa; _ };
                                         y = E.Unary { f = E.Uext 1; x = bb; _ }; _ }; _ }
                when lo = E.sizeof a && hi = lo
                     && ((same aa a && same bb b) || (same aa b && same bb a)) ->
                  [ E.unary (E.Uext left_ext) (E.binary E.Plus a b) ]
              | _ -> [])
          | _ -> []
        in
        carry_strip () @ flat_wrap () @ sext_subtraction ()
        @ if f = E.Plus then
            wrapped_sub x y @ wrapped_sub y x
            @ wrapped_add x y @ wrapped_add y x
            @ wrapped_signed x y @ wrapped_signed y x
          else []
      in
      let signed_division () =
        let abs_form = function
          | E.Binary { f = E.Minus;
                       x = E.Binary { f = E.Xor; x; y; _ };
                       y = mask; _ } ->
              let source = if same x mask then Some y
                else if same y mask then Some x else None in
              (match sign_mask mask, source with
              | Some base, Some source when same base source -> Some base
              | _ -> None)
          | _ -> None
        in
        let xor_other mask = function
          | E.Binary { f = E.Xor; x; y; _ } when same x mask -> Some y
          | E.Binary { f = E.Xor; x; y; _ } when same y mask -> Some x
          | _ -> None
        in
        let quotient_mask a b = function
          | E.Binary { f = E.Xor; x = mask_a; y = mask_b; _ } ->
              (match sign_mask mask_a, sign_mask mask_b with
              | Some aa, Some bb -> (same aa a && same bb b) || (same aa b && same bb a)
              | _ -> false)
          | E.Unary { f = E.Sext extension;
                      x = E.Binary { f = E.Xor; x = bit_a; y = bit_b; _ }; _ }
            when extension = E.sizeof a - 1 && E.sizeof a = E.sizeof b ->
              let is_sign source = function
                | E.Unary { f = E.Restrict { lo; hi }; x; _ } ->
                    lo = hi && lo = E.sizeof source - 1 && same x source
                | _ -> false
              in
              (is_sign a bit_a && is_sign b bit_b)
              || (is_sign a bit_b && is_sign b bit_a)
          | _ -> false
        in
        if f <> E.Minus then []
        else match xor_other y x with
          | Some (E.Binary { f = E.Udiv; x = abs_a; y = abs_b; _ }) ->
              (match abs_form abs_a, abs_form abs_b with
              | Some a, Some b when quotient_mask a b y -> [ E.binary E.Sdiv a b ]
              | _ -> [])
          | Some (E.Binary { f = E.Umod; x = abs_a; y = abs_b; _ }) ->
              (match abs_form abs_a, abs_form abs_b, sign_mask y with
              | Some a, Some b, Some aa when same a aa -> [ E.binary E.Smod a b ]
              | _ -> [])
          | _ -> []
      in
      let ite_cancellation () =
        let xor_other mask = function
          | E.Binary { f = E.Xor; x; y; _ } when same x mask -> Some y
          | E.Binary { f = E.Xor; x; y; _ } when same y mask -> Some x
          | _ -> None
        and plus_other mask = function
          | E.Binary { f = E.Plus; x; y; _ } when same x mask -> Some y
          | E.Binary { f = E.Plus; x; y; _ } when same y mask -> Some x
          | _ -> None
        and minus_other mask = function
          | E.Binary { f = E.Minus; x; y; _ } when same y mask -> Some x
          | _ -> None
        in
        let xor_case mask = function
          | E.Ite { c; t; e; _ } ->
              (match xor_other mask t, xor_other mask e with
              | Some yes, _ -> [ E.ite c yes (E.binary E.Xor mask e) ]
              | _, Some no -> [ E.ite c (E.binary E.Xor mask t) no ]
              | _ -> [])
          | _ -> []
        and plus_case mask = function
          | E.Ite { c; t; e; _ } ->
              (match minus_other mask t, minus_other mask e with
              | Some yes, _ -> [ E.ite c yes (E.binary E.Plus mask e) ]
              | _, Some no -> [ E.ite c (E.binary E.Plus mask t) no ]
              | _ -> [])
          | _ -> []
        in
        match f with
        | E.Xor -> xor_case x y @ xor_case y x
        | E.Plus -> plus_case x y @ plus_case y x
        | E.Minus ->
            (match x with
            | E.Ite { c; t; e; _ } ->
                (match plus_other y t, plus_other y e with
                | Some yes, _ -> [ E.ite c yes (E.binary E.Minus e y) ]
                | _, Some no -> [ E.ite c (E.binary E.Minus t y) no ]
                | _ -> [])
            | _ -> [])
        | _ -> []
      in
      let split_limb_equality () =
        let equality = function
          | E.Binary { f = E.Eq; x; y; _ } -> Some (x, y)
          | _ -> None
        in
        let combine first second = match equality first, equality second with
          | Some (low_a, low_b), Some (high_a, high_b)
            when E.sizeof low_a = E.sizeof low_b
                 && E.sizeof high_a = E.sizeof high_b ->
              let attempt high_a low_a high_b low_b =
                match recombine_slice_pair high_a low_a,
                      recombine_slice_pair high_b low_b with
                | Some wide_a, Some wide_b when E.sizeof wide_a = E.sizeof wide_b ->
                    [ E.binary E.Eq wide_a wide_b ]
                | _ -> []
              in
              attempt high_a low_a high_b low_b
              @ attempt high_a low_b high_b low_a
          | _ -> []
        in
        if f = E.And then combine x y @ combine y x else []
      in
      let split_limb_comparison () =
        let equality a b = function
          | E.Binary { f = E.Eq; x; y; _ } ->
              (same x a && same y b) || (same x b && same y a)
          | _ -> false
        in
        let gated high_a high_b low_op = function
          | E.Binary { f = E.And; x; y; _ } ->
              let check eq low =
                if not (equality high_a high_b eq) then []
                else match low with
                  | E.Binary { f = operation; x = low_a; y = low_b; _ }
                    when operation = low_op
                         || (low_op = E.Ugt && operation = E.Ult) ->
                      [ low_a, low_b, operation ]
                  | _ -> []
              in
              check x y @ check y x
          | _ -> []
        in
        let combine high gated_arm = match high with
          | E.Binary { f = operation; x = high_a; y = high_b; _ } ->
              let operations = match operation with
                | E.Slt -> Some (E.Ult, E.Slt)
                | E.Ult -> Some (E.Ult, E.Ult)
                | E.Sgt -> Some (E.Ugt, E.Sgt)
                | E.Ugt -> Some (E.Ugt, E.Ugt)
                | _ -> None
              in
              (match operations with
              | None -> []
              | Some (low_op, whole_op) ->
                  gated high_a high_b low_op gated_arm
                  |> List.concat_map (fun (low_a, low_b, actual) ->
                         let attempt left_low right_low =
                           match recombine_slice_pair high_a left_low,
                                 recombine_slice_pair high_b right_low with
                           | Some wide_a, Some wide_b
                             when E.sizeof wide_a = E.sizeof wide_b ->
                               [ E.binary whole_op wide_a wide_b ]
                           | _ -> []
                         in
                         attempt low_a low_b
                         @ if low_op = E.Ugt && actual = E.Ult
                           then attempt low_b low_a else []))
          | _ -> []
        in
        if f = E.Or then combine x y @ combine y x else []
      in
      let associated_boolean_sum () =
        let boolean_pair = function
          | E.Binary { f = E.And; x; y; _ } -> Some (`And, x, y)
          | E.Binary { f = E.Or; x; y; _ } -> Some (`Or, x, y)
          | _ -> None
        in
        let same_pair a b x y =
          (same a x && same b y) || (same a y && same b x)
        in
        let combine direct nested = match boolean_pair direct, nested with
          | Some (kind, a, b), E.Binary { f = E.Plus; x; y; _ } ->
              let paired = match boolean_pair y with
                | Some (other, p, q) when kind <> other && same_pair a b p q ->
                    Some x
                | _ -> (match boolean_pair x with
                    | Some (other, p, q)
                      when kind <> other && same_pair a b p q -> Some y
                    | _ -> None)
              in
              Option.to_list
                (Option.map (fun z -> E.binary E.Plus z (E.binary E.Plus a b)) paired)
          | _ -> []
        in
        if f = E.Plus then combine x y @ combine y x else []
      in
      let merge_masked_addition () =
        let masked = function
          | E.Binary { f = E.And; x = base; y = E.Cst mask; _ }
          | E.Binary { f = E.And; x = E.Cst mask; y = base; _ } -> Some (base, mask)
          | E.Unary {
              f = E.Uext _;
              x = E.Unary { f = E.Restrict { lo = 0; hi }; x = base; _ };
              size;
              _;
            } ->
              Some (base, Bitvector.create (Z.pred (Z.shift_left Z.one (hi + 1))) size)
          | _ -> None
        in
        match masked x, masked y with
        | Some (left, left_mask), Some (right, right_mask) when same left right ->
            let left_bits = Bitvector.value_of left_mask in
            let right_bits = Bitvector.value_of right_mask in
            if Z.equal (Z.logand left_bits right_bits) Z.zero then
              let combined = Bitvector.logor left_mask right_mask in
              if Bitvector.is_fill combined then [ left ]
              else [ E.binary E.And left (E.constant combined) ]
            else []
        | _ -> []
      in
      let merge_scaled_masks () =
        let masked_term = function
          | E.Binary { f = E.And; x = base; y = E.Cst mask; _ }
          | E.Binary { f = E.And; x = E.Cst mask; y = base; _ } -> Some (base, mask)
          | E.Unary {
              f = E.Uext _;
              x = E.Unary { f = E.Restrict { lo = 0; hi }; x = base; _ };
              size;
              _;
            } ->
              Some (base, Bitvector.create (Z.pred (Z.shift_left Z.one (hi + 1))) size)
          | _ -> None
        in
        let scaled_masked = function
          | E.Binary { f = E.Mul; x; y; _ } ->
              (match constant_value x, constant_value y with
              | Some coefficient, _ ->
                  Option.map (fun (base, mask) -> (coefficient, base, mask))
                    (masked_term y)
              | _, Some coefficient ->
                  Option.map (fun (base, mask) -> (coefficient, base, mask))
                    (masked_term x)
              | _ -> None)
          | _ -> None
        in
        match scaled_masked x, scaled_masked y with
        | Some (left_coefficient, left, left_mask),
          Some (right_coefficient, right, right_mask)
          when Bitvector.equal left_coefficient right_coefficient && same left right ->
            let left_bits = Bitvector.value_of left_mask
            and right_bits = Bitvector.value_of right_mask in
            if Z.equal (Z.logand left_bits right_bits) Z.zero then
              let combined = Bitvector.logor left_mask right_mask in
              let merged =
                if Bitvector.is_fill combined then left
                else E.binary E.And left (E.constant combined)
              in
              [ E.binary E.Mul (E.constant left_coefficient) merged ]
            else []
        | _ -> []
      in
      let complements left right =
        match left, right with
        | E.Unary { f = E.Not; x; _ }, other
        | other, E.Unary { f = E.Not; x; _ } -> same x other
        | _ -> false
      in
      let negates left right =
        match left, right with
        | E.Unary { f = E.Minus; x; _ }, other
        | other, E.Unary { f = E.Minus; x; _ } -> same x other
        | _ -> false
      in
      let complement_offsets () =
        let safe_not_target = function
          | E.Binary { f = (E.Plus | E.Minus | E.Mul); _ } -> false
          | _ -> true
        in
        match f, x, y with
        | E.Plus, E.Unary { f = E.Not; x = base; _ }, one
          when is_number Z.one one -> [ E.unary E.Minus base ]
        | E.Plus, one, E.Unary { f = E.Not; x = base; _ }
          when is_number Z.one one -> [ E.unary E.Minus base ]
        | E.Minus, E.Unary { f = E.Minus; x = base; _ }, one
          when is_number Z.one one && safe_not_target base -> [ E.unary E.Not base ]
        | E.Minus, fill, base
          when is_number (Z.pred (Z.shift_left Z.one width)) fill
               && safe_not_target base -> [ E.unary E.Not base ]
        | _ -> []
      in
      let null_falling_factorial () =
        let rec flatten coefficient factors = function
          | E.Binary { f = E.Mul; x; y; _ } ->
              let coefficient, factors = flatten coefficient factors x in
              flatten coefficient factors y
          | term ->
              (match constant_value term with
              | Some value ->
                  (Z.mul coefficient (Bitvector.value_of value), factors)
              | None -> (coefficient, term :: factors))
        in
        let coefficient, factors = flatten Z.one [] expression in
        let factor = function
          | E.Binary { f = E.Minus; x = base; y = E.Cst offset; _ } ->
              let value = Bitvector.value_of offset in
              if Z.leq value (Z.of_int 8) then Some (base, Z.to_int value)
              else None
          | base -> Some (base, 0)
        in
        let parsed = List.filter_map factor factors in
        match parsed with
        | [] -> []
        | (base, _) :: _ ->
            let offsets =
              parsed
              |> List.filter_map (fun (other, offset) -> if same base other then Some offset else None)
              |> List.sort_uniq Int.compare
            in
            let degree = List.length factors in
            let rec range from upto = if from = upto then [] else from :: range (from + 1) upto in
            if degree < 2 || degree > 8 || offsets <> range 0 degree then []
            else
              let rec v2_factorial n power total =
                if power > n then total
                else v2_factorial n (power * 2) (total + (n / power))
              in
              let valuation = v2_factorial degree 2 0 in
              let divisor = Z.shift_left Z.one (max 0 (width - valuation)) in
              if Z.equal (Z.erem coefficient divisor) Z.zero then [ zero ] else []
      in
      let mask_compositions () =
        let nested op = function
          | E.Binary { f; x = base; y = E.Cst mask; _ } when f = op -> Some (base, mask)
          | E.Binary { f; x = E.Cst mask; y = base; _ } when f = op -> Some (base, mask)
          | _ -> None
        in
        match f, nested f x, constant_value y with
        | E.And, Some (base, first), Some second ->
            [ E.binary E.And base (E.constant (Bitvector.logand first second)) ]
        | E.Or, Some (base, first), Some second ->
            [ E.binary E.Or base (E.constant (Bitvector.logor first second)) ]
        | E.Xor, Some (base, first), Some second ->
            [ E.binary E.Xor base (E.constant (Bitvector.logxor first second)) ]
        | _ -> []
      in
      let complementary_masks () =
        let masked = function
          | E.Binary { f = E.And; x = base; y = E.Cst mask; _ }
          | E.Binary { f = E.And; x = E.Cst mask; y = base; _ } -> Some (base, mask)
          | _ -> None
        in
        match masked x, masked y with
        | Some (left, left_mask), Some (right, right_mask)
          when same left right
               && Bitvector.equal left_mask (Bitvector.lognot right_mask) -> [ left ]
        | _ -> []
      in
      let guarded_shift_clamp () =
        if f<>E.Lsr&&f<>E.Asr then[]else
        if width<4||(width land(width-1))<>0 then[]else
        let bits=Z.trailing_zeros(Z.of_int width)in
        match y with
        |E.Ite { c=guard;t=E.Cst clamp;e=E.Unary { f=E.Uext _;x=amount;_ };_ }
          when E.sizeof guard=1&&E.sizeof amount<=bits
            &&((f=E.Asr&&Z.equal(Bitvector.value_of clamp)(Z.of_int(width-1)))
               ||(f=E.Lsr&&Z.equal(Bitvector.value_of clamp)(Z.of_int width)))->
            let low=if E.sizeof amount=bits then amount
              else E.unary(E.Uext(bits-E.sizeof amount))amount in
            let compact=E.binary E.Concat guard low in
            [E.binary f x(E.unary(E.Uext(width-bits-1))compact)]
        |_ ->[]in
      let guarded_shift_count () =
        if f <> E.Lsl && f <> E.Lsr then []
        else if (width land (width - 1)) <> 0 then []
        else
          let k = Z.trailing_zeros (Z.of_int width) in
          match y with
          | E.Unary { f = E.Uext _;
                      x = E.Binary { f = E.Concat; x = flag;
                                     y = E.Unary { f = E.Uext _; x = amount; _ }; _ }; _ }
            when E.sizeof flag = 1 && E.sizeof amount <= k
                 && E.sizeof (E.unary (E.Uext (k - E.sizeof amount)) amount) = k ->
              [ E.binary f x
                  (E.ite flag (integer width width)
                     (E.unary (E.Uext (width - E.sizeof amount)) amount)) ]
          | _ -> []
      in
      let rotate_count_strip () =
        if f <> E.Rol && f <> E.Ror then []
        else if (width land (width - 1)) <> 0 then []
        else
          let bits = Z.trailing_zeros (Z.of_int width) in
          match y with
          | E.Unary { f = E.Uext _;
                      x = E.Binary { f = E.Concat; y = low; _ }; _ }
            when E.sizeof low = bits ->
              [ E.binary f x (E.unary (E.Uext (width - bits)) low) ]
          | _ -> []
      in
      let branchless_overshift () =
        if f <> E.And then []
        else
          let guard = function
            | E.Unary { f = E.Not;
                        x = E.Unary { f = E.Sext extension;
                                      x = E.Unary { f = E.Restrict { lo; hi }; x = count; _ }; _ }; _ }
              when lo = hi -> Some (extension + 1, lo, count)
            | _ -> None
          in
          let shifted = function
            | E.Binary { f = ((E.Lsr | E.Lsl) as operation); x = value;
                         y = E.Unary { f = E.Uext _;
                                       x = E.Unary { f = E.Restrict { lo = 0; hi }; x = count; _ }; _ }; _ } ->
                Some (operation, value, hi, count)
            | _ -> None
          in
          let combine guard_node shift_node =
            match guard guard_node, shifted shift_node with
            | Some (word_width, bit, count), Some (operation, value, low_hi, other)
              when same count other && bit = low_hi + 1
                   && word_width = E.sizeof value && E.sizeof count <= word_width ->
                [ E.binary operation value
                    (if E.sizeof count = word_width then count
                     else E.unary (E.Uext (word_width - E.sizeof count)) count) ]
            | _ -> []
          in
          combine x y @ combine y x
      in
      let barrel_shift () =
        if f <> E.Lsr && f <> E.Lsl && f <> E.Asr && f <> E.Rol && f <> E.Ror then []
        else
          let word_width = E.sizeof expression in
          if word_width < 4 || (word_width land (word_width - 1)) <> 0 then []
          else
            let log_width = Z.trailing_zeros (Z.of_int word_width)
            and half = word_width / 2 in
            let count_source = match y with
              | E.Unary { f = E.Uext _;
                          x = E.Unary { f = E.Restrict { lo; hi }; x = count; _ }; _ }
                when hi - lo = log_width - 2 -> Some (count, lo)
              | _ -> None
            in
            let condition count low_start = function
              | E.Unary { f = E.Restrict { lo; hi }; x = other; _ }
                when lo = low_start + log_width - 1 && hi = lo
                     && same count other -> Some true
              | E.Binary { f = E.Eq; x; y; _ } ->
                  let check bit value = match bit, constant_value value with
                    | E.Unary { f = E.Restrict { lo; hi }; x = other; _ }, Some value
                      when lo = low_start + log_width - 1 && hi = lo
                           && same count other ->
                        if Bitvector.is_zeros value then Some false
                        else if Z.equal (Bitvector.value_of value) Z.one then Some true
                        else None
                    | _ -> None
                  in (match check x y with Some _ as result -> result | None -> check y x)
              | _ -> None
            in
            let half_shift source = function
              | E.Unary { f = E.Uext extension;
                          x = E.Unary { f = E.Restrict { lo; hi }; x = other; _ }; _ }
                when f = E.Lsr && extension = half && lo = half
                     && hi = word_width - 1 && same source other -> true
              | E.Unary { f = E.Sext extension;
                          x = E.Unary { f = E.Restrict { lo; hi }; x = other; _ }; _ }
                when f = E.Asr && extension = half && lo = half
                     && hi = word_width - 1 && same source other -> true
              | E.Binary { f = E.Concat;
                           x = E.Unary { f = E.Restrict { lo = 0; hi }; x = other; _ };
                           y = zero; _ }
                when f = E.Lsl && hi = half - 1 && same source other
                     && is_number Z.zero zero -> true
              | E.Binary { f = operation; x = other; y = E.Cst amount; _ }
                when (f = E.Rol || f = E.Ror) && operation = f && same source other
                     && Z.equal (Bitvector.value_of amount) (Z.of_int half) -> true
              | E.Binary { f = E.Concat;
                           x = E.Unary { f = E.Restrict { lo = 0; hi = low_hi }; x = other; _ };
                           y = E.Unary { f = E.Restrict { lo = high_lo; hi = top }; x = tail; _ }; _ }
                when (f = E.Rol || f = E.Ror) && low_hi = half - 1
                     && high_lo = half && top = word_width - 1
                     && same source other && same source tail -> true
              | _ -> false
            in
            match count_source, x with
            | Some (count, low_start), E.Ite { c; t; e; _ } ->
                (match condition count low_start c with
                | Some true when half_shift e t ->
                    let full_count = E.restrict ~lo:low_start
                        ~hi:(low_start + log_width - 1) count in
                    [ E.binary f e (E.unary (E.Uext (word_width - log_width)) full_count) ]
                | Some false when half_shift t e ->
                    let full_count = E.restrict ~lo:low_start
                        ~hi:(low_start + log_width - 1) count in
                    [ E.binary f t (E.unary (E.Uext (word_width - log_width)) full_count) ]
                | _ -> [])
            | _ -> []
      in
      let sign_mask_shift () =
        let shifted mask = function
          | E.Binary { f = E.Lsr;
                       x = E.Binary { f = E.Xor; x; y; _ }; y = amount; _ } ->
              let source = if same x mask then Some y else if same y mask then Some x else None in
              (match sign_mask mask, source, mask with
              | Some expected, Some source, _ when same expected source ->
                  [ E.binary E.Asr source amount ]
              | _, Some source, E.Unary { f = E.Sext _; x = bit; _ }
                when E.sizeof bit = 1 -> [ E.binary E.Asr source amount ]
              | _ -> [])
          | _ -> []
        in
        if f = E.Xor then shifted x y @ shifted y x else []
      in
      let signed_mask_select () =
        let masked = function
          | E.Binary { f = E.And; x; y; _ } -> [ x, y; y, x ]
          | _ -> []
        in
        let condition = function
          | E.Unary { f = E.Not;
                      x = E.Unary { f = E.Sext _; x = cond; _ }; _ }
            when E.sizeof cond = 1 -> Some (cond, false)
          | E.Unary { f = E.Sext _; x = cond; _ } when E.sizeof cond = 1 ->
              (match cond with
              | E.Unary { f = E.Not; x = base; _ } -> Some (base, false)
              | _ -> Some (cond, true))
          | _ -> None
        in
        if f <> E.Or && f <> E.Xor && f <> E.Plus then []
        else
          List.concat_map
            (fun (left_mask, left) ->
              List.filter_map
                (fun (right_mask, right) ->
                  match condition left_mask, condition right_mask with
                  | Some (cond, true), Some (other, false) when same cond other ->
                      Some (E.ite cond left right)
                  | Some (cond, false), Some (other, true) when same cond other ->
                      Some (E.ite cond right left)
                  | _ -> None)
                (masked y))
            (masked x)
      in
      let branchless_select () =
        let signed_condition = function
          | E.Unary { f = E.Sext _; x = condition; _ } when E.sizeof condition = 1 ->
              Some condition
          | _ -> None
        in
        match f with
        | E.Xor ->
            let select masked fallback =
              let parts = match masked with
                | E.Binary { f = E.And; x; y; _ } ->
                    (match signed_condition y with
                    | Some condition -> Some (x, condition)
                    | None -> Option.map (fun condition -> y, condition)
                                (signed_condition x))
                | _ -> None
              in
              let rec flatten acc = function
                | E.Binary { f = E.Xor; x; y; _ } when List.length acc < 5 ->
                    flatten (flatten acc x) y
                | value -> value :: acc
              in
              let remove value values =
                let rec loop before = function
                  | head :: tail when same head value -> Some (List.rev_append before tail)
                  | head :: tail -> loop (head :: before) tail
                  | [] -> None
                in loop [] values
              in
              match parts with
              | Some (inner, condition) ->
                  let remaining = ref (flatten [] inner) and ok = ref true in
                  List.iter (fun leaf ->
                      if !ok then match remove leaf !remaining with
                        | Some rest -> remaining := rest | None -> ok := false)
                    (flatten [] fallback);
                  if not !ok || !remaining = [] then None
                  else
                    let a = match !remaining with
                      | head :: tail -> List.fold_left (E.binary E.Xor) head tail
                      | [] -> assert false
                    in
                    Some (E.ite condition a fallback)
              | None -> None
            in
            List.filter_map Fun.id [ select x y; select y x ]
        | E.Or ->
            let masked = function
              | E.Binary { f = E.And; x = value; y = mask; _ } -> Some (value, mask)
              | _ -> None
            in
            (match masked x, masked y with
            | Some (a, mask), Some (b, E.Unary { f = E.Not; x = other; _ })
              when same mask other ->
                Option.to_list (Option.map (fun c -> E.ite c a b) (signed_condition mask))
            | _ -> [])
        | E.Plus ->
            let select base = function
              | E.Binary { f = E.And; x = E.Binary { f = E.Minus; x = b; y = a; _ };
                           y = mask; _ }
                when same base a ->
                  Option.map (fun c -> E.ite c b a) (signed_condition mask)
              | _ -> None
            in
            List.filter_map Fun.id [ select x y; select y x ]
        | _ -> []
      in
      let boolean_factoring () =
        let pair = function
          | E.Binary { f = E.And; x; y; _ } -> Some (x, y)
          | _ -> None
        in
        let xor_pair left right =
          match pair left, pair right with
          | Some (a, E.Unary { f = E.Not; x = b; _ }),
            Some (E.Unary { f = E.Not; x = c; _ }, d)
            when same a c && same b d -> Some (E.binary E.Xor a b)
          | Some (E.Unary { f = E.Not; x = b; _ }, a),
            Some (d, E.Unary { f = E.Not; x = c; _ })
            when same a c && same b d -> Some (E.binary E.Xor a b)
          | _ -> None
        in
        let factor_pair left right =
          match pair left, pair right with
          | Some (a, b), Some (c, d) ->
              if same a c then Some (E.binary E.And a (E.binary E.Or b d))
              else if same a d then Some (E.binary E.And a (E.binary E.Or b c))
              else if same b c then Some (E.binary E.And b (E.binary E.Or a d))
              else if same b d then Some (E.binary E.And b (E.binary E.Or a c))
              else None
          | _ -> None
        in
        if f = E.Or then
          List.filter_map Fun.id [ xor_pair x y; xor_pair y x; factor_pair x y ]
        else []
      in
      let shift_mask () =
        match f, x, constant_value y with
        | E.Lsl, E.Binary { f = E.Lsr; x = base; y = amount; _ }, Some left_amount ->
            (match constant_value amount with
            | Some right_amount when Bitvector.equal left_amount right_amount ->
                let count = bounded_count width left_amount in
                if count > 0 && count < width then
                  let low = Z.pred (Z.shift_left Z.one count) in
                  [ E.binary E.And base (constant width (Z.lognot low)) ]
                else []
            | _ -> [])
        | _ -> []
      in
      let sign_flip_comparison () =
        let signed_op=match f with
          |E.Ult->Some E.Slt|E.Ule->Some E.Sle|E.Ugt->Some E.Sgt|E.Uge->Some E.Sge
          |_ ->None in
        let decode value = match value with
          |E.Binary { f=E.Xor;x=E.Cst mask;y=body;_ }
          |E.Binary { f=E.Xor;x=body;y=E.Cst mask;_ }->
              let bits=Bitvector.value_of mask and w=E.sizeof body in
              let sign=Z.shift_left Z.one(w-1)in
              if Z.equal bits sign then Some(false,body)
              else if Z.equal bits(Z.pred sign)then Some(true,body)else None
          |_ ->None in
        match signed_op,decode x,decode y with
        |Some operation,Some(left_not,left),Some(right_not,right)->
            let left=if left_not then E.unary E.Not left else left
            and right=if right_not then E.unary E.Not right else right in
            if left_not&&right_not then[E.binary operation right left]
            else[E.binary operation left right]
        |_ ->[]in
      let identities =
        match f with
        | E.Mul when null_falling_factorial () <> [] -> null_falling_factorial ()
        | E.And when complements x y -> [ zero ]
        | E.And | E.Or | E.Xor when complementary_masks () <> [] -> complementary_masks ()
        | E.Or when boolean_factoring () <> [] -> boolean_factoring ()
        | E.Or | E.Xor when complements x y -> [ fill ]
        | E.Plus when complements x y -> [ fill ]
        | E.Plus when negates x y -> [ zero ]
        | E.Plus | E.Minus when complement_offsets () <> [] -> complement_offsets ()
        | E.Plus when merge_scaled_masks () <> [] -> merge_scaled_masks ()
        | E.Plus when merge_masked_addition () <> [] -> merge_masked_addition ()
        | E.Plus when is_number Z.zero x -> [ y ]
        | E.Plus | E.Minus | E.Or | E.Xor when is_number Z.zero y -> [ x ]
        | E.Or | E.Xor when is_number Z.zero x -> [ y ]
        | E.Mul | E.And when is_number Z.zero x || is_number Z.zero y -> [ zero ]
        | E.Mul when is_number Z.one x -> [ y ]
        | E.Mul | E.Udiv | E.Sdiv when is_number Z.one y -> [ x ]
        | E.Minus | E.Xor when same x y -> [ zero ]
        | E.And | E.Or when same x y -> [ x ]
        | E.Umod | E.Smod when same x y || is_number Z.one y -> [ zero ]
        | E.Eq | E.Ule | E.Uge | E.Sle | E.Sge when same x y -> [ one ]
        | E.Diff | E.Ult | E.Ugt | E.Slt | E.Sgt when same x y -> [ zero ]
        | E.Ult when is_number Z.zero y -> [ zero ]
        | E.Uge when is_number Z.zero y -> [ one ]
        | E.Ule when is_number (Z.pred (Z.shift_left Z.one (E.sizeof x))) y -> [ one ]
        | E.Ugt when is_number (Z.pred (Z.shift_left Z.one (E.sizeof x))) y -> [ zero ]
        | E.Slt when is_number (Z.shift_left Z.one (E.sizeof x - 1)) y -> [ zero ]
        | E.Sge when is_number (Z.shift_left Z.one (E.sizeof x - 1)) y -> [ one ]
        | E.Sle when is_number (Z.pred (Z.shift_left Z.one (E.sizeof x - 1))) y -> [ one ]
        | E.Sgt when is_number (Z.pred (Z.shift_left Z.one (E.sizeof x - 1))) y -> [ zero ]
        | E.And -> (
            let masked base mask =
              match constant_value mask with
              | Some value ->
                  let bits = Bitvector.value_of value in
                  if Z.equal (Z.logand bits (Z.succ bits)) Z.zero then
                    [ low_bits base (Z.numbits bits) ]
                  else []
              | None -> []
            in
            masked x y @ masked y x)
        | E.Udiv | E.Umod -> (
            match constant_value y with
            | Some divisor ->
                let value = Bitvector.value_of divisor in
                if Z.equal value Z.zero then
                  [ if f = E.Udiv then fill else x ]
                else if Z.popcount value = 1 then
                  let count = Z.trailing_zeros value in
                  [ if f = E.Udiv then logical_right x count else low_bits x count ]
                else []
            | None -> (
                match f, y with
                | E.Udiv, E.Binary { f = E.Lsl; x = base; y = amount; _ } -> (
                    match constant_value amount with
                    | None -> []
                    | Some amount ->
                        let count = bounded_count width amount in
                        if count >= width then [ fill ]
                        else
                          [ E.binary E.Udiv (logical_right x count)
                              (low_bits base (width - count)) ])
                | _ -> []))
        | E.Lsl | E.Lsr | E.Asr | E.Rol | E.Ror -> (
            match constant_value y with
            | None -> []
            | Some amount ->
                let count = bounded_count width amount in
                if f = E.Lsr then [ logical_right x count ]
                else if f = E.Asr then [ arithmetic_right x count ]
                else if f = E.Lsl then
                  if count >= width then [ zero ] else if count = 0 then [ x ] else []
                else if Z.equal (Z.rem (Bitvector.value_of amount) (Z.of_int width)) Z.zero
                then [ x ] else [])
        | E.Concat -> (
            let half_swap = match x, y with
              | E.Unary { f = E.Restrict { lo = 0; hi = low_hi }; x = source; _ },
                E.Unary { f = E.Restrict { lo = high_lo; hi = high_hi };
                          x = other; _ }
                when same source other && (E.sizeof source land (E.sizeof source - 1)) = 0
                     && low_hi + 1 = high_lo && high_lo * 2 = E.sizeof source
                     && high_hi = E.sizeof source - 1 ->
                  Some (E.binary E.Rol source (integer (E.sizeof source) high_lo))
              | _ -> None
            in
            let split_rotate =
              let shifted operation slice_lo slice_hi = function
                | E.Unary { f = E.Restrict { lo; hi }; x = E.Binary {
                    f = shift; x = value; y = amount; _ }; _ }
                  when lo = slice_lo && hi = slice_hi && shift = operation ->
                    Some (value, amount)
                | _ -> None
              in
              let half_base base half = function
                | E.Binary { f = (E.Rol | E.Ror); x; y = E.Cst amount; _ }
                  when same x base && Z.equal (Bitvector.value_of amount) (Z.of_int half) -> true
                | _ -> false
              in
              let rotate operation slice_lo slice_hi result_operation =
                match shifted operation slice_lo slice_hi x,
                      shifted operation slice_lo slice_hi y with
                | Some (first, amount), Some (second, other_amount)
                  when same amount other_amount ->
                    let word = E.sizeof first and half = E.sizeof expression / 2 in
                    if word = E.sizeof expression && half_base first half second then
                      Some (E.binary result_operation first amount)
                    else if word = E.sizeof expression && half_base second half first then
                      Some (E.binary result_operation second
                        (E.binary E.Plus amount (integer word half)))
                    else None
                | _ -> None
              in
              match rotate E.Lsl (E.sizeof expression / 2) (E.sizeof expression - 1) E.Rol with
              | Some _ as result -> result
              | None -> rotate E.Lsr 0 (E.sizeof expression / 2 - 1) E.Ror
            in
            let split_shift = match x, y with
              | E.Unary { f = E.Restrict { lo = 0; hi = high_hi };
                          x = E.Binary { f = operation; x = high_source; y = amount; _ }; _ },
                E.Unary { f = E.Restrict { lo = 0; hi = low_hi };
                          x = E.Binary { f = other_operation; x = source; y = other_amount; _ }; _ }
                when operation = other_operation && (operation = E.Asr || operation = E.Lsr)
                     && high_hi = low_hi && same amount other_amount ->
                  let half = low_hi + 1 and word = E.sizeof source in
                  let result_operation = match high_source with
                    | E.Binary { f = E.Concat;
                                 x = E.Unary { f = E.Sext extension;
                                               x = E.Unary { f = E.Restrict { lo; hi }; x = base; _ }; _ };
                                 y = E.Unary { f = E.Restrict { lo = half_lo; hi = top }; x = tail; _ }; _ }
                      when extension = half - 1 && lo = word - 1 && hi = lo
                           && half_lo = half && top = word - 1
                           && same base source && same tail source -> Some E.Asr
                    | E.Unary { f = E.Sext extension;
                                x = E.Unary { f = E.Restrict { lo; hi }; x = base; _ }; _ }
                      when extension = half && lo = half && hi = word - 1
                           && same base source -> Some E.Asr
                    | E.Unary { f = E.Uext extension;
                                x = E.Unary { f = E.Restrict { lo; hi }; x = base; _ }; _ }
                      when extension = half && lo = half && hi = word - 1
                           && same base source -> Some E.Lsr
                    | _ -> None
                  in
                  if word = 2 * half then
                    Option.map (fun op -> E.binary op source amount) result_operation
                  else None
              | _ -> None
            in
            let split_shift_tail = match x, y with
              | E.Unary { f = E.Sext extension;
                          x = E.Unary { f = E.Restrict { lo; hi }; x = source; _ }; _ },
                E.Unary { f = E.Restrict { lo = 0; hi = low_hi };
                          x = E.Binary { f = (E.Lsr | E.Asr); x = constructed; y = amount; _ }; _ }
                when extension = low_hi && lo = hi && lo = E.sizeof source - 1 ->
                  let half = low_hi + 1 in
                  let valid = match constructed with
                    | E.Binary { f = E.Concat;
                                 x = E.Unary { f = E.Sext ext;
                                               x = E.Unary { f = E.Restrict { lo; hi }; x = base; _ }; _ };
                                 y = E.Unary { f = E.Restrict { lo = half_lo; hi = top }; x = tail; _ }; _ } ->
                        ext = half - 1 && lo = hi && lo = E.sizeof source - 1
                        && half_lo = half && top = E.sizeof source - 1
                        && same base source && same tail source
                    | _ -> false
                  in
                  if valid && E.sizeof source = 2 * half then
                    Some (E.binary E.Asr source
                      (E.binary E.Plus (integer (E.sizeof source) half) amount))
                  else None
              | _ -> None
            in
            let direct_sign_fill = match x, y with
              | E.Unary { f = E.Sext _; x = bit; _ },
                (E.Binary { f = E.Asr; _ } as shifted) when E.sizeof bit = 1 ->
                  Some (E.unary (E.Sext (E.sizeof x)) shifted)
              | _ -> None
            in
            let sign_fill = match x, y with
              | E.Unary { f = E.Sext k;
                          x = E.Unary { f = E.Restrict { lo; hi }; x = source; _ }; _ },
                E.Binary { f = E.Asr; x = same_source; y = amount; _ }
                when lo = hi && lo = E.sizeof source - 1 && same source same_source ->
                  Some (k, source, amount)
              | E.Unary { f = E.Restrict { lo; hi }; x = source; _ },
                E.Binary { f = E.Asr; x = same_source; y = amount; _ }
                when lo = hi && lo = E.sizeof source - 1 && same source same_source ->
                  Some (0, source, amount)
              | _ -> None
            in
            match direct_sign_fill, split_rotate, split_shift, split_shift_tail, half_swap, sign_fill with
            | _, Some candidate, _, _, _, _ -> [ candidate ]
            | _, None, Some candidate, _, _, _ -> [ candidate ]
            | _, None, None, Some candidate, _, _ -> [ candidate ]
            | _, None, None, None, Some candidate, _ -> [ candidate ]
            | _, None, None, None, None, Some (k, source, amount) ->
                let extension = k + 1 in
                let extended_amount = match amount with
                  | E.Unary { f = E.Uext inner; x = base; _ } ->
                      E.unary (E.Uext (inner + extension)) base
                  | _ -> E.unary (E.Uext extension) amount
                in
                [ E.binary E.Asr (E.unary (E.Sext extension) source)
                    extended_amount ]
            | Some candidate, None, None, None, None, None -> [ candidate ]
            | None, None, None, None, None, None when is_number Z.zero x ->
                [ E.unary (E.Uext (E.sizeof x)) y ]
            | None, None, None, None, None, None ->
                match x, y with
                | E.Unary { f = E.Restrict a; x = lhs; _ },
                  E.Unary { f = E.Restrict b; x = rhs; _ }
                  when same lhs rhs && a.lo = b.hi + 1 ->
                    [ E.restrict ~lo:b.lo ~hi:a.hi lhs ]
                | _ -> [])
        | _ -> []
      in
      folded @ xor_delta () @ parity_xor () @ complement_product ()
      @ sign_flip_comparison ()
      @ boolean_factoring_candidates
      @ flat_concat_merge () @ bitwise_concat_factoring () @ limb_recombination ()
      @ count_assembly () @ shifted_uext_packing () @ wrap_extend ()
      @ signed_division () @ ite_cancellation ()
      @ split_limb_equality () @ split_limb_comparison () @ associated_boolean_sum ()
      @ mask_compositions () @ guarded_shift_clamp () @ guarded_shift_count () @ rotate_count_strip () @ branchless_overshift () @ barrel_shift () @ sign_mask_shift ()
      @ signed_mask_select () @ branchless_select () @ shift_mask () @ identities
  | E.Ite { c; t; e; _ } ->
      if same t e then [ t ]
      else
        let rec substitute target replacement = function
          | expression when same expression target -> replacement
          | E.Unary { f; x; _ } -> E.unary f (substitute target replacement x)
          | E.Binary { f; x; y; _ } ->
              E.binary f (substitute target replacement x) (substitute target replacement y)
          | E.Ite { c; t; e; _ } ->
              E.ite (substitute target replacement c)
                (substitute target replacement t) (substitute target replacement e)
          | expression -> expression
        in
        let rec fold expression =
          let rebuilt =
            match expression with
            | E.Unary { f; x; _ } -> E.unary f (fold x)
            | E.Binary { f; x; y; _ } -> E.binary f (fold x) (fold y)
            | E.Ite { c; t; e; _ } -> E.ite (fold c) (fold t) (fold e)
            | expression -> expression
          in
          match peepholes evaluate rebuilt with candidate :: _ -> candidate | [] -> rebuilt
        in
        let condition_bit =
          let direct value = match value with
            | E.Unary { f = E.Restrict { lo; hi }; x = count; _ } when lo = hi ->
                Some (count, lo, true)
            | _ -> None
          in
          match c with
          | E.Binary { f = E.Eq; x; y; _ } ->
              let check bit value = match direct bit, constant_value value with
                | Some (count, index, _), Some value ->
                    if Bitvector.is_zeros value then Some (count, index, false)
                    else if Z.equal (Bitvector.value_of value) Z.one then
                      Some (count, index, true) else None
                | _ -> None
              in (match check x y with Some _ as result -> result | None -> check y x)
          | value -> direct value
        in
        let overshift =
          let normal = function
            | E.Binary { f = ((E.Lsr | E.Lsl | E.Asr) as operation); x = value;
                         y = E.Unary { f = E.Uext _;
                                       x = E.Unary { f = E.Restrict { lo = 0; hi }; x = count; _ }; _ }; _ } ->
                Some (operation, value, count, hi)
            | _ -> None
          in
          let clamp operation value = function
            | zero when (operation = E.Lsr || operation = E.Lsl) && is_number Z.zero zero -> true
            | E.Unary { f = E.Sext extension;
                        x = E.Unary { f = E.Restrict { lo; hi }; x = source; _ }; _ }
              when operation = E.Asr ->
                same source value && lo = hi && lo = E.sizeof value - 1
                && extension = E.sizeof value - 1
            | _ -> false
          in
          match condition_bit with
          | Some (count, index, true) ->
              let combine clamped ordinary = match normal ordinary with
                | Some (operation, value, other, low_hi)
                  when same count other && index = low_hi + 1
                       && clamp operation value clamped ->
                    [ E.binary operation value
                        (if E.sizeof count = E.sizeof value then count
                         else E.unary (E.Uext (E.sizeof value - E.sizeof count)) count) ]
                | _ -> []
              in combine t e
          | Some (count, index, false) ->
              let combine ordinary clamped = match normal ordinary with
                | Some (operation, value, other, low_hi)
                  when same count other && index = low_hi + 1
                       && clamp operation value clamped ->
                    [ E.binary operation value
                        (if E.sizeof count = E.sizeof value then count
                         else E.unary (E.Uext (E.sizeof value - E.sizeof count)) count) ]
                | _ -> []
              in combine t e
          | None -> []
        in
        let half_stage =
          let shifted = function
            | E.Binary { f = ((E.Lsr | E.Lsl | E.Asr | E.Rol | E.Ror) as operation);
                         x = base; y = amount; _ } -> Some (operation, base, amount)
            | _ -> None
          in
          let low_count = function
            | E.Unary { f = E.Uext _;
                        x = E.Unary { f = E.Restrict { lo = 0; hi }; x = count; _ }; _ } ->
                Some (count, hi)
            | _ -> None
          in
          let plus_half half low = function
            | E.Binary { f = E.Plus; x; y; _ } ->
                (same x low && is_number (Z.of_int half) y)
                || (same y low && is_number (Z.of_int half) x)
            | _ -> false
          in
          match condition_bit, shifted t, shifted e with
          | Some (count, bit, true), Some (op_t, base_t, amount_t),
            Some (op_e, base_e, amount_e)
            when op_t = op_e && same base_t base_e ->
              let word = E.sizeof base_t in
              if word < 4 || (word land (word - 1)) <> 0 then [] else
              let logw = Z.trailing_zeros (Z.of_int word) and half = word / 2 in
              let build () = [ E.binary op_t base_t
                  (E.unary (E.Uext (word - logw))
                     (E.restrict ~lo:0 ~hi:(logw - 1) count)) ] in
              (match low_count amount_e with
              | Some (other, hi) when same count other && bit = logw - 1
                                      && hi = logw - 2 && plus_half half amount_e amount_t ->
                  build ()
              | _ -> [])
          | Some (count, bit, false), Some (op_t, base_t, amount_t),
            Some (op_e, base_e, amount_e)
            when op_t = op_e && same base_t base_e ->
              let word = E.sizeof base_t in
              if word < 4 || (word land (word - 1)) <> 0 then [] else
              let logw = Z.trailing_zeros (Z.of_int word) and half = word / 2 in
              (match low_count amount_t with
              | Some (other, hi) when same count other && bit = logw - 1
                                      && hi = logw - 2 && plus_half half amount_t amount_e ->
                  [ E.binary op_t base_t
                      (E.unary (E.Uext (word - logw))
                         (E.restrict ~lo:0 ~hi:(logw - 1) count)) ]
              | _ -> [])
          | _ -> []
        in
        let structural =
          match c, t, e with
          | E.Unary { f = E.Not; x = condition; _ }, _, _ -> [ E.ite condition e t ]
          | E.Binary { f = E.Diff; x; y; _ }, _, _ ->
              [ E.ite (E.binary E.Eq x y) e t ]
          | E.Binary { f = E.Eq; x; y; _ }, _, _
            when (E.sizeof x = 1 && is_number Z.zero y)
                 || (E.sizeof y = 1 && is_number Z.zero x) ->
              let condition = if E.sizeof x = 1 && is_number Z.zero y then x else y in
              [ E.ite condition e t ]
          | condition, E.Ite { c = nested; t = yes; _ }, _ when same condition nested ->
              [ E.ite condition yes e ]
          | condition, _, E.Ite { c = nested; e = no; _ } when same condition nested ->
              [ E.ite condition t no ]
          | _, common, E.Binary { f = E.Plus; x = offset; y = other; _ }
            when same common other ->
              [ E.binary E.Plus common (E.ite c (zeros (E.sizeof common)) offset) ]
          | _, common, E.Binary { f = E.Plus; x = other; y = offset; _ }
            when same common other ->
              [ E.binary E.Plus common (E.ite c (zeros (E.sizeof common)) offset) ]
          | _, E.Binary { f = E.Plus; x = offset; y = other; _ }, common
            when same common other ->
              [ E.binary E.Plus common (E.ite c offset (zeros (E.sizeof common))) ]
          | _, E.Binary { f = E.Plus; x = other; y = offset; _ }, common
            when same common other ->
              [ E.binary E.Plus common (E.ite c offset (zeros (E.sizeof common))) ]
          | E.Binary { f = E.Ult; x = value; y = E.Cst modulus; _ }, yes,
            E.Binary { f = E.Minus; x = same_value; y = E.Cst same_modulus; _ }
            when same value yes && same value same_value
                 && Bitvector.equal modulus same_modulus
                 && Z.gt (Bitvector.value_of modulus) Z.zero
                 && Z.geq (Z.mul (Z.of_int 2) (Bitvector.value_of modulus))
                      (Z.shift_left Z.one (E.sizeof value)) ->
              [ E.binary E.Umod value (E.constant modulus) ]
          | _, zero, E.Binary { f = ((E.Lsl | E.Lsr) as operation);
                                 x = base; y = amount; _ }
            when is_number Z.zero zero ->
              [ E.binary operation base
                  (E.ite c (integer (E.sizeof base) (E.sizeof base)) amount) ]
          | _, E.Binary { f = ((E.Lsl | E.Lsr) as operation);
                           x = base; y = amount; _ }, zero
            when is_number Z.zero zero ->
              [ E.binary operation base
                  (E.ite c amount (integer (E.sizeof base) (E.sizeof base))) ]
          | _, E.Unary { f = E.Sext extension;
                          x = E.Unary { f = E.Restrict { lo; hi }; x = base; _ }; _ },
               E.Binary { f = E.Asr; x = other; y = amount; _ }
            when same base other && lo = hi && lo = E.sizeof base - 1
                 && extension = E.sizeof base - 1 ->
              [ E.binary E.Asr base
                  (E.ite c (integer (E.sizeof base) (E.sizeof base - 1)) amount) ]
          | _, E.Binary { f = E.Asr; x = other; y = amount; _ },
               E.Unary { f = E.Sext extension;
                          x = E.Unary { f = E.Restrict { lo; hi }; x = base; _ }; _ }
            when same base other && lo = hi && lo = E.sizeof base - 1
                 && extension = E.sizeof base - 1 ->
              [ E.binary E.Asr base
                  (E.ite c amount (integer (E.sizeof base) (E.sizeof base - 1))) ]
          | _, E.Binary { f = ((E.Lsl | E.Lsr | E.Asr | E.Rol | E.Ror) as operation);
                             x = base; y = amount; _ }, other
            when same base other ->
              [ E.binary operation base
                  (E.ite c amount (zeros (E.sizeof amount))) ]
          | _, other, E.Binary { f = ((E.Lsl | E.Lsr | E.Asr | E.Rol | E.Ror) as operation);
                                 x = base; y = amount; _ }
            when same base other ->
              [ E.binary operation base
                  (E.ite c (zeros (E.sizeof amount)) amount) ]
          | _, E.Binary { f = left_op; x = common; y = left; _ },
               E.Binary { f = right_op; x = other; y = right; _ }
            when left_op = right_op && same common other ->
              [ E.binary left_op common (E.ite c left right) ]
          | _, E.Binary { f = left_op; x = left; y = common; _ },
               E.Binary { f = right_op; x = right; y = other; _ }
            when left_op = right_op && same common other ->
              [ E.binary left_op (E.ite c left right) common ]
          | _, E.Unary { f = left_op; x = left; _ },
               E.Unary { f = right_op; x = right; _ }
            when left_op = right_op && E.sizeof left = E.sizeof right ->
              [ E.unary left_op (E.ite c left right) ]
          | E.Binary { f = E.Eq; x = variable; y = (E.Cst _ as value); _ }, _, _
          | E.Binary { f = E.Eq; x = (E.Cst _ as value); y = variable; _ }, _, _ ->
              let reduced = fold (substitute variable value t) in
              if same reduced t then [] else [ E.ite c reduced e ]
          | _ -> []
        in
        let branch_width = E.sizeof t in
        let condition_mask =
          if E.sizeof c = 1 then Some (E.unary (E.Sext (branch_width - 1)) c)
          else None
        in
        structural @ overshift @ half_stage @
        (match constant_value c with
        | Some condition -> [ if Bitvector.is_zeros condition then e else t ]
        | None when branch_width = 1 && is_number Z.one t && is_number Z.zero e -> [ c ]
        | None ->
            match condition_mask with
            | Some mask when is_number Z.zero e
                             && is_number (Z.pred (Z.shift_left Z.one branch_width)) t ->
                [ mask ]
            | Some mask when is_number Z.zero t
                             && is_number (Z.pred (Z.shift_left Z.one branch_width)) e ->
                [ E.unary E.Not mask ]
            | Some mask when is_number Z.zero e -> [ E.binary E.And t mask ]
            | Some mask when is_number Z.zero t ->
                [ E.binary E.And e (E.unary E.Not mask) ]
            | _ -> [])
  | _ -> []

let constant_cast_fold_candidate evaluate expression =
  let fold () =
    peepholes evaluate expression
    |> List.filter (fun candidate ->
           Greysynth_utils.Utils.cost_of_expr Greysynth_utils.Utils.PaperAst candidate
           < Greysynth_utils.Utils.cost_of_expr Greysynth_utils.Utils.PaperAst expression)
    |> List.sort (fun left right ->
           Int.compare
             (Greysynth_utils.Utils.cost_of_expr Greysynth_utils.Utils.PaperAst left)
             (Greysynth_utils.Utils.cost_of_expr Greysynth_utils.Utils.PaperAst right))
    |> function candidate :: _ -> Some candidate | [] -> None
  in
  match expression with
  | E.Unary { f = E.Restrict { lo = 0; hi }; x; _ }
    when hi = E.sizeof x - 1 -> Some x
  | E.Unary { f = (E.Uext _ | E.Sext _ | E.Restrict _ as f);
              x = E.Cst value; _ } ->
      (try Some (E.constant (Term.Bv.unary f value)) with _ -> fold ())
  | E.Unary { f = E.Uext _; _ } -> fold ()
  | E.Unary { f = E.Sext _; _ } -> fold ()
  | E.Unary { f = E.Restrict _; _ } -> fold ()
  | E.Unary { f = E.Not; _ } -> None
  | E.Unary { f = E.Minus; _ } -> None
  | E.Cst _ | E.Var _ | E.Binary _ | E.Ite _ | E.Load _ -> None

let bit0_restrict_pushdown expression =
  let zero = constant 1 Z.zero and one = constant 1 Z.one in
  let is_zero = function
    | E.Cst value -> Bitvector.is_zeros value
    | _ -> false
  and is_one = function
    | E.Cst value -> Bitvector.is_fill value
    | _ -> false
  in
  let simp_not value =
    if is_zero value then one
    else if is_one value then zero
    else match value with
      | E.Unary { f = E.Not; x; _ } -> x
      | _ -> E.unary E.Not value
  in
  let complements left right =
    match left, right with
    | E.Unary { f = E.Not; x; _ }, other
    | other, E.Unary { f = E.Not; x; _ } -> E.is_equal x other
    | _ -> false
  in
  let simp_xor left right =
    if is_zero left then right else if is_zero right then left
    else if E.is_equal left right then zero
    else if complements left right then one
    else E.binary E.Xor left right
  and simp_and left right =
    if is_zero left || is_zero right then zero
    else if is_one left then right else if is_one right then left
    else if E.is_equal left right then left
    else if complements left right then zero
    else E.binary E.And left right
  and simp_or left right =
    if is_one left || is_one right then one
    else if is_zero left then right else if is_zero right then left
    else if E.is_equal left right then left
    else if complements left right then one
    else E.binary E.Or left right
  in
  let unpack = function
    | E.Unary { f = E.Restrict { lo = 0; hi = 0 }; x; _ } ->
        Some (None, x)
    | E.Unary { f = E.Uext amount;
                x = E.Unary { f = E.Restrict { lo = 0; hi = 0 }; x; _ }; _ } ->
        Some (Some amount, x)
    | _ -> None
  in
  Option.map
    (fun (extension, inner) ->
      let memo = Nodes.create 128 and equalities = ref [] in
      let rec bit0 node =
        match Nodes.find_opt memo node with
        | Some result -> result
        | None ->
            let lhs = E.restrict ~lo:0 ~hi:0 node in
            let result =
              match node with
              | E.Cst value ->
                  constant 1 (Z.logand (Bitvector.value_of value) Z.one)
              | E.Unary { f = E.Not; x; _ } -> simp_not (bit0 x)
              | E.Unary { f = E.Minus; x; _ } -> bit0 x
              | E.Unary { f = (E.Uext _ | E.Sext _); x; _ } -> bit0 x
              | E.Unary { f = E.Restrict { lo; _ }; x; _ } ->
                  if lo = 0 then bit0 x else E.restrict ~lo ~hi:lo x
              | E.Binary { f = (E.Plus | E.Minus); x; y; _ } ->
                  simp_xor (bit0 x) (bit0 y)
              | E.Binary { f = (E.Mul | E.And); x; y; _ } ->
                  simp_and (bit0 x) (bit0 y)
              | E.Binary { f = E.Or; x; y; _ } -> simp_or (bit0 x) (bit0 y)
              | E.Binary { f = E.Xor; x; y; _ } -> simp_xor (bit0 x) (bit0 y)
              | E.Binary { f = E.Lsl; x; y; _ } ->
                  (match constant_value y with
                  | Some count when Z.equal (Bitvector.value_of count) Z.zero -> bit0 x
                  | Some _ -> E.binary E.And (bit0 x) zero
                  | None -> lhs)
              | _ -> lhs
            in
            if not (E.is_equal lhs result) then equalities := (lhs, result) :: !equalities;
            Nodes.add memo node result;
            result
      in
      let pushed = bit0 inner in
      let candidate = match extension with
        | None -> pushed
        | Some amount -> E.unary (E.Uext amount) pushed
      in
      candidate, pushed, List.rev !equalities, inner)
    (unpack expression)

let lowk_restrict_pushdown expression =
  let low_mask value =
    let value = Bitvector.value_of value in
    let plus_one = Z.succ value in
    if Z.sign value > 0 && Z.popcount plus_one = 1 then
      Some (Z.trailing_zeros plus_one)
    else None
  in
  let unpack = function
    | E.Unary { f = E.Restrict { lo = 0; hi }; x; _ }
      when hi >= 0 && hi < E.sizeof x - 1 -> Some (None, hi, x, [])
    | E.Unary { f = E.Uext amount;
                x = E.Unary { f = E.Restrict { lo = 0; hi }; x; _ }; _ }
      when hi >= 0 && hi < E.sizeof x - 1 -> Some (Some amount, hi, x, [])
    | E.Binary { f = E.And; x = inner; y = E.Cst mask; _ }
    | E.Binary { f = E.And; x = E.Cst mask; y = inner; _ } ->
        Option.bind (low_mask mask) (fun width ->
            if width >= 1 && width < E.sizeof inner then
              let hi = width - 1 and amount = E.sizeof inner - width in
              let canonical =
                E.unary (E.Uext amount) (E.restrict ~lo:0 ~hi inner)
              in
              Some (Some amount, hi, inner, [ expression, canonical ])
            else None)
    | _ -> None
  in
  Option.bind (unpack expression) (fun (extension, hi, inner, bridges) ->
      let width = hi + 1 in
        let mask = Z.pred (Z.shift_left Z.one width) in
        let zero = constant width Z.zero and fill = constant width mask in
        let is_zero = function E.Cst value -> Bitvector.is_zeros value | _ -> false
        and is_one = function E.Cst value -> Z.equal (Bitvector.value_of value) Z.one | _ -> false
        and is_fill = function E.Cst value -> Bitvector.is_fill value | _ -> false in
        let normalize value = Z.logand value mask in
        let simp_add left right =
          if is_zero left then right else if is_zero right then left
          else E.binary E.Plus left right
        and simp_sub left right =
          if is_zero right then left else if E.is_equal left right then zero
          else E.binary E.Minus left right
        and simp_mul left right =
          if is_zero left || is_zero right then zero
          else if is_one left then right else if is_one right then left
          else E.binary E.Mul left right
        and simp_and left right =
          if is_zero left || is_zero right then zero
          else if is_fill left then right else if is_fill right then left
          else if E.is_equal left right then left else E.binary E.And left right
        and simp_or left right =
          if is_fill left || is_fill right then fill
          else if is_zero left then right else if is_zero right then left
          else if E.is_equal left right then left else E.binary E.Or left right
        and simp_xor left right =
          if is_zero left then right else if is_zero right then left
          else if E.is_equal left right then zero else E.binary E.Xor left right
        in
        let memo = Nodes.create 128 and equalities = ref []
        and linear_mba_equalities = ref [] and ring_equalities = ref []
        and annihilated = ref false in
        let smt left right =
          if not (E.is_equal left right) then equalities := (left, right) :: !equalities
        and linear left right =
          if not (E.is_equal left right) then
            linear_mba_equalities := (left, right) :: !linear_mba_equalities
        and ring left right =
          if not (E.is_equal left right) then
            ring_equalities := (left, right) :: !ring_equalities
        in
        let rec low node =
          match Nodes.find_opt memo node with
          | Some result -> result
          | None ->
              let lhs = E.restrict ~lo:0 ~hi node in
              let restricted value = E.restrict ~lo:0 ~hi value in
              let constant_mod value = normalize (Bitvector.value_of value) in
              let divisible value = Z.equal (constant_mod value) Z.zero in
              let full value = Z.equal (constant_mod value) mask in
              let algebraic operation simplify x y proof =
                let rx = restricted x and ry = restricted y in
                smt lhs (E.binary operation rx ry);
                let lx = low x and ly = low y in
                let raw = E.binary operation lx ly in
                let result = simplify lx ly in
                proof raw result;
                result
              in
              let annihilate operation identity other proof result =
                let bridge = E.binary operation identity (restricted other) in
                smt lhs bridge; proof bridge result; annihilated := true; result
              in
              let result =
                match node with
                | E.Cst value ->
                    let result = constant width (constant_mod value) in smt lhs result; result
                | E.Unary { f = ((E.Not | E.Minus) as operation); x; _ } ->
                    smt lhs (E.unary operation (restricted x));
                    E.unary operation (low x)
                | E.Unary { f = (E.Uext _ | E.Sext _); x; _ }
                  when E.sizeof x >= width -> smt lhs (restricted x); low x
                | E.Unary { f = E.Restrict { lo = 0; hi = outer_hi }; x; _ }
                  when outer_hi >= hi -> smt lhs (restricted x); low x
                | E.Binary { f = E.Plus; x; y; _ } ->
                    algebraic E.Plus simp_add x y ring
                | E.Binary { f = E.Minus; x; y; _ } ->
                    algebraic E.Minus simp_sub x y ring
                | E.Binary { f = E.Mul; x = E.Cst value; y; _ }
                  when divisible value -> annihilate E.Mul zero y ring zero
                | E.Binary { f = E.Mul; x; y = E.Cst value; _ }
                  when divisible value -> annihilate E.Mul zero x ring zero
                | E.Binary { f = E.Mul; x; y; _ } ->
                    algebraic E.Mul simp_mul x y ring
                | E.Binary { f = E.And; x = E.Cst value; y; _ }
                  when divisible value -> annihilate E.And zero y linear zero
                | E.Binary { f = E.And; x; y = E.Cst value; _ }
                  when divisible value -> annihilate E.And zero x linear zero
                | E.Binary { f = E.And; x; y; _ } ->
                    algebraic E.And simp_and x y linear
                | E.Binary { f = E.Or; x = E.Cst value; y; _ }
                  when full value -> annihilate E.Or fill y linear fill
                | E.Binary { f = E.Or; x; y = E.Cst value; _ }
                  when full value -> annihilate E.Or fill x linear fill
                | E.Binary { f = E.Or; x; y; _ } ->
                    algebraic E.Or simp_or x y linear
                | E.Binary { f = E.Xor; x; y; _ } ->
                    algebraic E.Xor simp_xor x y linear
                | E.Binary { f = E.Lsl; x; y; _ } ->
                    (match constant_value y with
                    | Some count ->
                        let count = Bitvector.value_of count in
                        if Z.sign count >= 0 && Z.geq count (Z.of_int width) then
                          annihilate E.And zero x linear zero
                        else if Z.sign count >= 0 then (
                          let amount = constant width count in
                          smt lhs (E.binary E.Lsl (restricted x) amount);
                          E.binary E.Lsl (low x) amount)
                        else lhs
                    | None -> lhs)
                | _ -> lhs
              in
              Nodes.add memo node result;
              result
        in
        let pushed = low inner in
        let candidate = match extension with
          | None -> pushed
          | Some amount -> E.unary (E.Uext amount) pushed
        in
        Some (candidate, pushed, bridges @ List.rev !equalities,
              List.rev !linear_mba_equalities, List.rev !ring_equalities,
              inner, !annihilated))

let common_factor_pullout_candidate cost expression =
  if cost expression > 2048 then None
  else
    let rec balanced operation = function
      | [] -> invalid_arg "factor pullout: empty expression"
      | [ value ] -> value
      | values ->
          let count = List.length values in
          let rec split n left rest =
            if n = 0 then List.rev left, rest
            else match rest with
              | head :: tail -> split (n - 1) (head :: left) tail
              | [] -> assert false
          in
          let left, right = split (count / 2) [] values in
          E.binary operation (balanced operation left) (balanced operation right)
    in
    let rec additive sign node result =
      if List.length result > 16 then result
      else
        match node with
        | E.Binary { f = E.Plus; x; y; _ } ->
            additive sign y (additive sign x result)
        | E.Binary { f = E.Minus; x; y; _ } ->
            additive (not sign) y (additive sign x result)
        | E.Unary { f = E.Minus; x; _ } -> additive (not sign) x result
        | term -> (sign, term) :: result
    in
    let rec factors node result =
      if List.length result > 8 then result
      else match node with
        | E.Binary { f = E.Mul; x; y; _ } -> factors y (factors x result)
        | factor -> factor :: result
    in
    let build_product width = function
      | [] -> integer width 1
      | [ value ] -> value
      | values -> balanced E.Mul values
    in
    let build_sum width = function
      | [] -> zeros width
      | (sign, value) :: rest ->
          let initial = if sign then value else E.unary E.Minus value in
          List.fold_left (fun total (positive, term) ->
              E.binary (if positive then E.Plus else E.Minus) total term)
            initial rest
    in
    let intersection left right =
      let rec take shared remaining = function
        | [] -> List.rev shared, List.rev remaining
        | value :: rest ->
            let rec remove prefix = function
              | [] -> None
              | candidate :: tail when E.is_equal value candidate ->
                  Some (List.rev_append prefix tail)
              | candidate :: tail -> remove (candidate :: prefix) tail
            in
            (match remove [] right with
            | Some _ -> take (value :: shared) remaining rest
            | None -> take shared (value :: remaining) rest)
      in
      take [] [] left
    in
    let terms = List.rev (additive true expression []) in
    if List.length terms < 2 || List.length terms > 16 then None
    else
      let width = E.sizeof expression in
      let rec scan left_index = function
        | [] -> None
        | (left_sign, left) :: tail ->
            let left_factors = factors left [] |> List.sort E.compare in
            let rec pair offset = function
              | [] -> None
              | (right_sign, right) :: rest ->
                  let right_factors = factors right [] |> List.sort E.compare in
                  let shared, left_remaining = intersection left_factors right_factors in
                  let _, right_remaining = intersection right_factors left_factors in
                  let shared_expr = build_product width shared in
                  if shared = [] || cost shared_expr < 1 then pair (offset + 1) rest
                  else
                    let left_body = build_product width left_remaining
                    and right_body = build_product width right_remaining in
                    let signed sign body = if sign then body else E.unary E.Minus body in
                    let inner = E.binary E.Plus
                        (signed left_sign left_body) (signed right_sign right_body) in
                    let replacement = E.binary E.Mul shared_expr inner in
                    let rebuilt =
                      terms
                      |> List.mapi (fun index term ->
                             if index = left_index then Some (true, replacement)
                             else if index = left_index + offset + 1 then None
                             else Some term)
                      |> List.filter_map Fun.id |> build_sum width
                    in
                    if cost rebuilt < cost expression then Some rebuilt
                    else pair (offset + 1) rest
            in
            (match pair 0 tail with
            | Some _ as result -> result
            | None -> scan (left_index + 1) tail)
      in
      scan 0 terms

let restrict_factoring_candidate expression =
  match expression with
  | E.Binary { f = (E.And | E.Or | E.Xor as operation);
               x = E.Unary { f = E.Restrict left_slice; x = left; _ };
               y = E.Unary { f = E.Restrict right_slice; x = right; _ }; _ }
    when left_slice = right_slice && E.sizeof left = E.sizeof right ->
      let candidate = E.unary (E.Restrict left_slice) (E.binary operation left right) in
      if Greysynth_utils.Utils.cost_of_expr Greysynth_utils.Utils.PaperAst candidate
         < Greysynth_utils.Utils.cost_of_expr Greysynth_utils.Utils.PaperAst expression
      then Some candidate else None
  | _ -> None

let build_balanced op = function
  | [] -> invalid_arg "normalization: empty associative expression"
  | terms ->
      let rec build = function
        | [] -> assert false
        | [ term ] -> term
        | terms ->
            let count = List.length terms in
            let rec split n left rest =
              if n = 0 then (List.rev left, rest)
              else match rest with
                | head :: tail -> split (n - 1) (head :: left) tail
                | [] -> assert false
            in
            let left, right = split (count / 2) [] terms in
            E.binary op (build left) (build right)
      in
      build terms

let recursive_bitwise_ac_candidate expression =
  let memo = Nodes.create 128 and equalities = ref []
  and ring_equalities = ref [] in
  let rec flatten operation acc = function
    | E.Binary { f; x; y; _ } when f = operation ->
        flatten operation (flatten operation acc x) y
    | value -> value :: acc
  in
  let rec visit node =
    match Nodes.find_opt memo node with
    | Some result -> result
    | None ->
        let rebuilt =
          match node with
          | E.Unary { f; x; _ } -> E.unary f (visit x)
          | E.Binary { f; x; y; _ } -> E.binary f (visit x) (visit y)
          | E.Ite { c; t; e; _ } -> E.ite (visit c) (visit t) (visit e)
          | _ -> node
        in
        let result =
          match rebuilt with
          | E.Binary { f = (E.And | E.Or | E.Xor as operation); _ } ->
              let canonical =
                flatten operation [] rebuilt |> List.sort E.compare
                |> build_balanced operation
              in
              if not (E.is_equal rebuilt canonical) then
                equalities := (rebuilt, canonical) :: !equalities;
              canonical
          | E.Binary { f = (E.Plus | E.Mul as operation); _ } ->
              let canonical =
                flatten operation [] rebuilt |> List.sort E.compare
                |> build_balanced operation
              in
              if not (E.is_equal rebuilt canonical) then
                ring_equalities := (rebuilt, canonical) :: !ring_equalities;
              canonical
          | _ -> rebuilt
        in
        Nodes.add memo node result;
        result
  in
  let candidate = visit expression in
  if !equalities = [] && !ring_equalities = [] then None
  else Some (candidate, List.rev !equalities, List.rev !ring_equalities)

(* Exact associative/commutative candidates. These rules do not depend on
   finite truth tables; the shared acceptance boundary still proves every
   size-reducing result. *)
let canonical_candidates expression =
  let width = E.sizeof expression in
  let modulus = Z.shift_left Z.one width in
  let normalize value = Z.erem value modulus |> fun value ->
    if Z.sign value < 0 then Z.add value modulus else value
  in
  let const value = constant width (normalize value) in
  let rec flatten op acc = function
    | E.Binary { f; x; y; _ } when f = op -> flatten op (flatten op acc x) y
    | term -> term :: acc
  in
  let sorted terms = List.sort E.compare terms in
  match expression with
  | E.Binary { f = (E.Plus | E.Minus); _ } ->
      let coefficients = Nodes.create 16 in
      let offset = ref Z.zero in
      let add atom coefficient =
        let old = Option.value (Nodes.find_opt coefficients atom) ~default:Z.zero in
        Nodes.replace coefficients atom (normalize (Z.add old coefficient))
      in
      let rec collect coefficient = function
        | E.Cst value ->
            offset := normalize (Z.add !offset (Z.mul coefficient (Bitvector.value_of value)))
        | E.Unary { f = E.Minus; x; _ } -> collect (Z.neg coefficient) x
        | E.Binary { f = E.Plus; x; y; _ } -> collect coefficient x; collect coefficient y
        | E.Binary { f = E.Minus; x; y; _ } ->
            collect coefficient x; collect (Z.neg coefficient) y
        | E.Binary { f = E.Mul; x = E.Cst value; y; _ }
        | E.Binary { f = E.Mul; x = y; y = E.Cst value; _ } ->
            collect (Z.mul coefficient (Bitvector.value_of value)) y
        | (E.Binary { f = E.Lsl; x; y = E.Cst amount; _ } as atom) ->
            let count = bounded_count width amount in
            if count < width then
              let scale = Z.shift_left Z.one count in
              collect (Z.mul coefficient scale) x
            else add atom coefficient
        | atom -> add atom coefficient
      in
      collect Z.one expression;
      let positives, negatives =
        Nodes.fold
          (fun atom coefficient (positives, negatives) ->
            let coefficient = normalize coefficient in
            if Z.equal coefficient Z.zero then (positives, negatives)
            else if Z.equal coefficient (Z.pred modulus) then
              (positives, atom :: negatives)
            else
              let term =
                if Z.equal coefficient Z.one then atom
                else E.binary E.Mul atom (const coefficient)
              in
              (term :: positives, negatives))
          coefficients ([], [])
      in
      let positives =
        if Z.equal !offset Z.zero then positives else const !offset :: positives
      in
      let positive =
        match sorted positives with
        | [] -> None
        | terms -> Some (build_balanced E.Plus terms)
      in
      let negative =
        match sorted negatives with
        | [] -> None
        | terms -> Some (build_balanced E.Plus terms)
      in
      [ (match positive, negative with
        | None, None -> zeros width
        | Some result, None -> result
        | None, Some result -> E.unary E.Minus result
        | Some positive, Some negative -> E.binary E.Minus positive negative) ]
  | E.Binary { f = E.Xor; _ } ->
      let terms = flatten E.Xor [] expression in
      let counts = Nodes.create 16 and bits = ref Z.zero in
      List.iter
        (function
          | E.Cst value -> bits := Z.logxor !bits (Bitvector.value_of value)
          | term ->
              let count = Option.value (Nodes.find_opt counts term) ~default:0 in
              Nodes.replace counts term (count lxor 1))
        terms;
      let terms = Nodes.fold (fun term odd acc -> if odd = 1 then term :: acc else acc) counts [] in
      let terms = if Z.equal !bits Z.zero then terms else const !bits :: terms in
      [ (match sorted terms with [] -> zeros width | terms -> build_balanced E.Xor terms) ]
  | E.Binary { f = (E.And | E.Or as op); _ } ->
      let terms = flatten op [] expression |> List.sort_uniq E.compare in
      let zero = Z.zero and fill = Z.pred modulus in
      let constant_value = if op = E.And then fill else zero in
      let absorbing = if op = E.And then zero else fill in
      let constants, terms = List.partition_map
          (function E.Cst value -> Left (Bitvector.value_of value) | term -> Right term) terms in
      let combined = List.fold_left
          (if op = E.And then Z.logand else Z.logor) constant_value constants |> normalize in
      let has_complement = List.exists (function
          | E.Unary { f = E.Not; x; _ } -> List.exists (E.is_equal x) terms
          | term -> List.exists (function
              | E.Unary { f = E.Not; x; _ } -> E.is_equal x term
              | _ -> false) terms) terms in
      if has_complement || Z.equal combined absorbing then [ const absorbing ]
      else
        let terms = if Z.equal combined constant_value then terms else const combined :: terms in
        [ (match sorted terms with [] -> const constant_value | terms -> build_balanced op terms) ]
  | E.Binary { f = E.Mul; _ } ->
      let terms = flatten E.Mul [] expression in
      let coefficient, terms = List.fold_left
          (fun (coefficient, terms) -> function
            | E.Cst value -> (normalize (Z.mul coefficient (Bitvector.value_of value)), terms)
            | term -> (coefficient, term :: terms))
          (Z.one, []) terms in
      if Z.equal coefficient Z.zero then [ zeros width ]
      else if terms = [] then [ const coefficient ]
      else
        let terms = if Z.equal coefficient Z.one then terms else const coefficient :: terms in
        [ build_balanced E.Mul (sorted terms) ]
  | _ -> []

let minterm_ring_expansion ?(opaque_atoms = []) original candidate =
  let width = E.sizeof original in
  if E.sizeof candidate <> width then None
  else
    let atom_table = Sexpr.BvTbl.create 16 in
    let valid = ref true in
    let add_atom expression =
      let expression, _ = canonical_bitwise_atom expression in
      if E.sizeof expression = width then Sexpr.BvTbl.replace atom_table expression ()
    in
    let rec collect_boolean = function
      | E.Cst value when Bitvector.is_zeros value || Bitvector.is_fill value -> ()
      | E.Unary { f = E.Not; x; _ } -> collect_boolean x
      | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } ->
          collect_boolean x; collect_boolean y
      | expression -> add_atom expression
    and collect_arithmetic expression =
      if Sexpr.BvTbl.mem atom_table expression then ()
      else if List.exists (E.is_equal expression) opaque_atoms then add_atom expression
      else
        match expression with
        | E.Cst _ -> ()
        | E.Unary { f = E.Minus; x; _ } -> collect_arithmetic x
        | E.Binary { f = (E.Plus | E.Minus); x; y; _ } ->
            collect_arithmetic x; collect_arithmetic y
        | E.Binary { f = E.Mul; x; y; _ } ->
            (match constant_value x, constant_value y with
            | Some _, _ -> collect_arithmetic y
            | _, Some _ -> collect_arithmetic x
            | _ -> collect_arithmetic x; collect_arithmetic y)
        | E.Binary { f = E.Lsl; x; y; _ } when Option.is_some (constant_value y) ->
            collect_arithmetic x
        | (E.Var _ | E.Unary { f = E.Not; _ }
          | E.Binary { f = (E.And | E.Or | E.Xor); _ }) as expression ->
            collect_boolean expression
        | _ -> valid := false
    in
    (* Source bitwise contexts define opaque atoms first; candidate arithmetic
       may then reuse the exact same compound term (for example [x*y]). *)
    collect_arithmetic original;
    collect_arithmetic candidate;
    let atoms =
      Sexpr.BvTbl.fold (fun expression () result -> expression :: result)
        atom_table []
      |> List.sort E.compare |> Array.of_list
    in
    if not !valid || Array.length atoms = 0
       || Array.length atoms > !c_normalization_max_atoms then None
    else
      let count = Array.length atoms in
      let atom_index expression =
        let expression, complemented = canonical_bitwise_atom expression in
        let rec find index =
          if index = count then None
          else if E.is_equal atoms.(index) expression then Some (index, complemented)
          else find (index + 1)
        in
        find 0
      in
      let rec boolean_value assignment expression =
        match atom_index expression with
        | Some (index, complemented) ->
            let value = assignment land (1 lsl index) <> 0 in
            Some (if complemented then not value else value)
        | None ->
            match expression with
            | E.Cst value when Bitvector.is_zeros value -> Some false
            | E.Cst value when Bitvector.is_fill value -> Some true
            | E.Unary { f = E.Not; x; _ } ->
                Option.map not (boolean_value assignment x)
            | E.Binary { f = (E.And | E.Or | E.Xor as op); x; y; _ } ->
                Option.bind (boolean_value assignment x) (fun left ->
                    Option.map
                      (fun right ->
                        match op with
                        | E.And -> left && right
                        | E.Or -> left || right
                        | E.Xor -> left <> right
                        | _ -> assert false)
                      (boolean_value assignment y))
            | _ -> None
      in
      let is_boolean expression =
        let saw_variable = ref false in
        let rec inspect expression =
          if Option.is_some (atom_index expression) then (
            saw_variable := true;
            true)
          else
            match expression with
            | E.Cst value -> Bitvector.is_zeros value || Bitvector.is_fill value
            | E.Unary { f = E.Not; x; _ } -> inspect x
            | E.Binary { f = (E.And | E.Or | E.Xor); x; y; _ } ->
                inspect x && inspect y
            | _ -> false
        in
        inspect expression && !saw_variable
      in
      let minterms =
        Array.init (1 lsl count) (fun assignment ->
            Array.to_list atoms
            |> List.mapi (fun index atom ->
                   if assignment land (1 lsl index) = 0 then E.unary E.Not atom
                   else atom)
            |> function
            | head :: tail -> List.fold_left (fun result term -> E.binary E.And result term) head tail
            | [] -> assert false)
      in
      let rec sum = function
        | [] -> zeros width
        | [ term ] -> term
        | head :: tail -> E.binary E.Plus head (sum tail)
      in
      let all_minterms = sum (Array.to_list minterms) in
      let fill_expr = E.constant (Bitvector.fill width) in
      let expansions = Hashtbl.create 32 in
      let smt_edges = ref [] and ring_edges = ref [] in
      let fill_expanded = ref false in
      let ensure_fill_expansion () =
        if not !fill_expanded then (
          fill_expanded := true;
          smt_edges := (fill_expr, all_minterms) :: !smt_edges)
      in
      let expand_boolean expression =
        match Hashtbl.find_opt expansions expression with
        | Some result -> result
        | None ->
            let result =
              List.init (Array.length minterms) Fun.id
              |> List.filter (fun assignment ->
                     boolean_value assignment expression = Some true)
              |> List.map (Array.get minterms) |> sum
            in
            Hashtbl.add expansions expression result;
            smt_edges := (expression, result) :: !smt_edges;
            result
      in
      let rec expand expression =
        if is_boolean expression then Some (expand_boolean expression)
        else
          match expression with
          | E.Cst value when Bitvector.is_zeros value -> Some expression
          | E.Cst value ->
              ensure_fill_expansion ();
              if Bitvector.is_fill value then Some all_minterms
              else
                let coefficient = E.constant (Bitvector.neg value) in
                let via_fill = E.binary E.Mul coefficient fill_expr in
                ring_edges := (expression, via_fill) :: !ring_edges;
                Some (E.binary E.Mul coefficient all_minterms)
          | E.Unary { f = E.Minus; x; _ } -> Option.map (E.unary E.Minus) (expand x)
          | E.Binary { f = E.Mul; x; y; _ } ->
              (match constant_value x, constant_value y with
              | Some _, _ -> Option.map (fun y -> E.binary E.Mul x y) (expand y)
              | _, Some _ -> Option.map (fun x -> E.binary E.Mul x y) (expand x)
              | _ ->
                  Option.bind (expand x) (fun x ->
                      Option.map (fun y -> E.binary E.Mul x y) (expand y)))
          | E.Binary { f = (E.Plus | E.Minus as op); x; y; _ } ->
              Option.bind (expand x) (fun x ->
                  Option.map (fun y -> E.binary op x y) (expand y))
          | E.Binary { f = E.Lsl; x; y; _ } ->
              (match constant_value y with
              | Some amount when bounded_count width amount < width ->
                  Option.map
                    (fun expanded_x ->
                      let power =
                        constant width
                          (Z.shift_left Z.one (bounded_count width amount))
                      in
                      let unexpanded = E.binary E.Mul x power in
                      smt_edges := (expression, unexpanded) :: !smt_edges;
                      E.binary E.Mul expanded_x power)
                    (expand x)
              | _ -> None)
          | _ -> None
      in
      Option.bind (expand original) (fun left ->
          Option.map
            (fun right ->
              (List.rev !smt_edges, List.rev ((left, right) :: !ring_edges),
               left, right))
            (expand candidate))

let minterm_ring_proof ?(opaque_atoms = []) original candidate =
  Option.map
    (fun (equalities, ring_equalities, _, _) -> (equalities, ring_equalities))
    (minterm_ring_expansion ~opaque_atoms original candidate)

(* Break constant-scaled complements into small replayable algebraic steps.
   This avoids one monolithic bit-blasted proof for otherwise linear MBAs. *)
let complement_product_steps original candidate =
  let negate value = Bitvector.neg value in
  let rec rewrite expression =
    let rewritten, child_edges =
      match expression with
      | E.Unary { f; x; _ } ->
          let x, edges = rewrite x in
          (E.unary f x, edges)
      | E.Binary { f; x; y; _ } ->
          let x, left = rewrite x in
          let y, right = rewrite y in
          (E.binary f x y, left @ right)
      | E.Ite { c; t; e; _ } ->
          let c, first = rewrite c in
          let t, second = rewrite t in
          let e, third = rewrite e in
          (E.ite c t e, first @ second @ third)
      | _ -> (expression, [])
    in
    match rewritten with
    | E.Unary { f = E.Not; x = term; _ } ->
        let replacement =
          E.binary E.Minus (E.unary E.Minus term) (integer (E.sizeof term) 1)
        in
        (replacement, (rewritten, replacement) :: child_edges)
    | E.Binary { f = E.Mul; x = E.Cst coefficient;
                 y = E.Unary { f = E.Not; x = term; _ }; _ }
    | E.Binary { f = E.Mul; x = E.Unary { f = E.Not; x = term; _ };
                 y = E.Cst coefficient; _ } ->
        let inverse = negate coefficient in
        let replacement =
          E.binary E.Plus (E.binary E.Mul (E.constant inverse) term)
            (E.constant inverse)
        in
        (replacement, (rewritten, replacement) :: child_edges)
    | _ -> (rewritten, child_edges)
  in
  let rewritten, edges = rewrite original in
  if edges = [] then None
  else
    let compact =
      canonical_candidates rewritten
      |> List.sort (fun left right ->
             Int.compare (Greysynth_utils.Utils.size_of_expr left)
               (Greysynth_utils.Utils.size_of_expr right))
      |> function head :: _ -> head | [] -> rewritten
    in
    Some (edges, [ rewritten, compact; compact, candidate ])

(* Linear arithmetic combinations of bitwise functions admit a conjunction
   basis over their atoms. Nonlinear/mixed-width subtrees are opaque atoms,
   never evaluated as independent bits inside an unsupported operation. *)
