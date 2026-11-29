module E = Libterm.Sexpr.Expr
module U = Greysynth_utils.Utils
module C = Greysynth__Config
module R = Greysynth__Rewrite
module N = Greysynth__Normalization
module G = Greysynth
module P = Rewrite_proof
module J = Yojson.Basic.Util

let require condition message = if not condition then failwith message
let c width value = E.constant (Bitvector.of_int ~size:width value)
let v name width = E.var name width name
let add = E.binary E.Plus
let sub = E.binary E.Minus
let mul = E.binary E.Mul

let setup original =
  C.reset_defaults ();
  C.evaluator := Sample_evaluator.make
      ~variables:(Sample_evaluator.variables_of_expr original) ~seed:0 96;
  C.g_total_timeout := 0.; C.g_has_timedout := false;
  C.c_reject_non_equiv_simplifications := true; C.c_equiv_timeout := 2;
  R.reset ~original (); R.start_recording original

let replay original candidate =
  let certificate = P.finish (Option.get !(R.journal)) candidate in
  require
    (J.member "verification"
       (P.verify ~timeouts:[ 1.; 5. ] ~original ~candidate certificate)
     = `String "proved_compositional")
    "independent certificate replay failed"

let () =
  (* Full crossed-radix pipeline: XOR-delta first, then unshadowed mask bridges. *)
  let xs = Array.init 10 (fun i -> v ("r86_x" ^ string_of_int i) 64) in
  let b = mul xs.(0) xs.(1) and guard = E.binary E.And xs.(2) xs.(3)
  and a = E.binary E.Or xs.(4) xs.(5) in
  let h1 = add (mul xs.(6) xs.(7)) (E.binary E.Xor xs.(6) xs.(7))
  and h2 = add (mul xs.(8) xs.(9)) (E.binary E.Or xs.(8) xs.(9)) in
  let u = mul (c 64 0x1_0000_0000) h1
  and w = mul (c 64 0x1_0000_0000) h2 in
  let ap = E.binary E.Xor u a and bp = E.binary E.Xor b w in
  let low_a = E.unary (E.Uext 32) (E.restrict ~lo:0 ~hi:31 a)
  and low_b = E.unary (E.Uext 32) (E.restrict ~lo:0 ~hi:31 b) in
  let delta_a = add u (mul (c 64 (-2)) (E.binary E.And u a)) in
  let correction = add (mul low_b delta_a) (mul low_a (sub bp b)) in
  let original = E.binary E.Xor guard (sub (mul ap bp) correction) in
  let expected_delta = sub (E.binary E.Xor u a) a in
  require
    (List.exists (E.is_equal expected_delta)
       (N.peepholes (Sample_evaluator.make 1).eval delta_a))
    "XOR-delta peephole missing";
  let second_product = mul low_a (sub bp b) in
  setup second_product;
  let second_candidate, second_edges, second_ring =
    match N.low_zero_algebra_candidate U.size_of_expr second_product with
    | Some result -> result | None -> failwith "second low-zero candidate missing" in
  require
    (R.accepts_compositional ~allow_equal_cost:true ~timeout:2.0
       ~pass:"round86-second-low" ~equalities:second_edges
       ~ring_equalities:second_ring second_product second_candidate)
    "second low-zero proof failed";
  let canonical_crossed = sub (mul bp ap)
      (add (mul (sub ap a) b) (mul low_a (sub bp b))) in
  require (Option.is_some (N.low_zero_algebra_candidate U.size_of_expr canonical_crossed))
    "canonical full crossed-radix candidate missing";
  setup original;
  let portfolio = G.run_preprocessing_portfolio None original in
  let result = N.dag_bottom_up_simplify ~smt_budget:10.0 portfolio in
  require (U.size_of_expr result <= 11)
    (Printf.sprintf "crossed-radix portfolio cost %d exceeds 11: %s"
       (U.size_of_expr result) (U.pp result));
  replay original result;

  (* Ten source variables remain hidden inside exactly two abstract operands. *)
  let left = add (mul xs.(0) xs.(1))
      (E.binary E.Xor (mul xs.(2) xs.(3)) xs.(4)) in
  let right = add (mul xs.(5) xs.(6))
      (E.binary E.Or (mul xs.(7) xs.(8)) xs.(9)) in
  let boolean_sum = add (E.binary E.And left right) (E.binary E.Or left right) in
  setup boolean_sum;
  let started = Unix.gettimeofday () in
  let candidate, equalities, ring_equalities =
    match N.boolean_pair_sum_candidate U.size_of_expr boolean_sum with
    | Some result -> result | None -> failwith "ten-variable Boolean pair missing" in
  require
    (R.accepts_compositional ~timeout:0.15 ~pass:"round86-boolean-pair"
       ~equalities ~ring_equalities boolean_sum candidate)
    "ten-variable abstract-pair proof failed";
  require (Unix.gettimeofday () -. started < 0.020)
    "ten-variable Boolean pair exceeded 20ms";
  replay boolean_sum candidate;
  Printf.printf "round86_test: crossed-radix pipeline and O(1) Boolean pair passed\n"
