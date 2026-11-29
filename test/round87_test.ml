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
  (* Common masks factor through all operand commutations. *)
  let a = v "r87_a" 64 and b = v "r87_b" 64 and m = v "r87_m" 64 in
  let inner = E.binary E.Xor (E.binary E.And a m) (E.binary E.And m b) in
  let original = E.binary E.Xor b inner in
  let expected = E.binary E.Xor b
      (E.binary E.And m (E.binary E.Xor a b)) in
  setup original;
  let result = N.dag_bottom_up_simplify ~smt_budget:2.0 original in
  require (E.is_equal result expected || U.size_of_expr result <= U.size_of_expr expected)
    "Boolean mask factoring missing";
  replay original result;

  (* 1 + ((1+p)*q + p) factors as (1+p)*(1+q) through ring replay only. *)
  let p = v "r87_p" 64 and q = v "r87_q" 64 in
  let factor_source = add (c 64 1) (add (mul (add (c 64 1) p) q) p) in
  setup factor_source;
  let factor_result = match N.ring_factor_unit_candidate U.size_of_expr factor_source with
    | Some candidate -> candidate | None -> failwith "ring unit factor candidate missing" in
  require (U.size_of_expr factor_result < U.size_of_expr factor_source)
    "ring unit factoring did not reduce cost";
  require
    (R.accepts_compositional ~pass:"round87-ring-factor" ~equalities:[]
       ~ring_equalities:[ factor_source, factor_result ] factor_source factor_result)
    "ring unit factor proof failed";
  replay factor_source factor_result;

  (* AC normalization precedes delta and mask-bridge processing. *)
  let xs = Array.init 10 (fun i -> v ("r87_x" ^ string_of_int i) 64) in
  let base_b = mul xs.(0) xs.(1) and guard = E.binary E.And xs.(2) xs.(3)
  and base_a = E.binary E.Or xs.(4) xs.(5) in
  let h1_left = add (E.binary E.Xor xs.(6) xs.(7)) (mul xs.(6) xs.(7))
  and h1_right = add (mul xs.(7) xs.(6)) (E.binary E.Xor xs.(7) xs.(6))
  and h2 = add (mul xs.(8) xs.(9)) (E.binary E.Or xs.(8) xs.(9)) in
  let u_top = mul h1_left (c 64 0x1_0000_0000)
  and u_delta = mul (c 64 0x1_0000_0000) h1_right
  and w = mul h2 (c 64 0x1_0000_0000) in
  let ap = E.binary E.Xor u_top base_a and bp = E.binary E.Xor base_b w in
  let low_a = E.unary (E.Uext 32) (E.restrict ~lo:0 ~hi:31 base_a)
  and low_b = E.unary (E.Uext 32) (E.restrict ~lo:0 ~hi:31 base_b) in
  let delta_a = add u_delta
      (mul (c 64 (-2)) (E.binary E.And u_delta base_a)) in
  let correction = add (mul low_b delta_a) (mul (sub bp base_b) low_a) in
  let crossed = E.binary E.Xor guard (sub (mul bp ap) correction) in
  setup crossed;
  let portfolio = G.run_preprocessing_portfolio None crossed in
  let crossed_result = N.dag_bottom_up_simplify ~smt_budget:10.0 portfolio in
  require (U.size_of_expr crossed_result <= 11)
    (Printf.sprintf "AC-ordered crossed-radix cost %d exceeds 11"
       (U.size_of_expr crossed_result));
  replay crossed crossed_result;
  Printf.printf "round87_test: Boolean/ring factoring and AC-ordered radix passed\n"
