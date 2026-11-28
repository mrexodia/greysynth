module E = Libterm.Sexpr.Expr
module U = Greysynth_utils.Utils
module C = Greysynth__Config
module R = Greysynth__Rewrite
module N = Greysynth__Normalization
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
      ~variables:(Sample_evaluator.variables_of_expr original) ~seed:0 64;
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
  (* Bottom-up partial linear cleanup feeds the ring passes. *)
  let xs = Array.init 8 (fun i -> v ("r84_x" ^ string_of_int i) 64) in
  let first = sub (add (mul xs.(4) xs.(5)) (add xs.(6) xs.(7)))
      (E.binary E.And xs.(6) xs.(7)) in
  let second = add
      (add (mul xs.(0) xs.(1))
         (mul (c 64 (-2)) (E.binary E.And xs.(2) xs.(3))))
      (add xs.(2) xs.(3)) in
  let order_three = mul first second in
  setup order_three;
  let cleaned = N.dag_bottom_up_simplify ~smt_budget:2.0 order_three in
  require (U.size_of_expr cleaned < U.size_of_expr order_three)
    "bottom-up partial linear sum made no progress";
  replay order_three cleaned;

  (* Mask bridges prove deep low-slice multiplication compositionally. *)
  let a = v "r84_a" 64 and b = v "r84_b" 64
  and p = v "r84_p" 64 and q = v "r84_q" 64 in
  let h1 = add (mul p q) (E.binary E.Xor p q) in
  let u = mul (c 64 0x1_0000_0000) h1 in
  let delta_a = sub (E.binary E.Xor u a) a in
  let low_b = E.unary (E.Uext 32) (E.restrict ~lo:0 ~hi:31 b) in
  let low_product = mul low_b delta_a in
  setup low_product;
  let low_candidate, low_edges, low_ring =
    match N.low_zero_algebra_candidate U.size_of_expr low_product with
    | Some result -> result | None -> failwith "low-zero mask bridge missing" in
  require
    (R.accepts_compositional ~allow_equal_cost:true ~timeout:2.0 ~pass:"round84-low-zero"
       ~equalities:low_edges ~ring_equalities:low_ring low_product low_candidate)
    "low-zero mask bridge proof failed";
  replay low_product low_candidate;

  (* Full crossed-radix cancellation composes low-slice and nilpotent proofs. *)
  let r = v "r84_r" 64 and s = v "r84_s" 64 in
  let h2 = add (mul r s) (E.binary E.Or r s) in
  let w = mul (c 64 0x1_0000_0000) h2 in
  let a' = E.binary E.Xor u a and b' = E.binary E.Xor w b in
  let low_a = E.unary (E.Uext 32) (E.restrict ~lo:0 ~hi:31 a) in
  ignore low_a;
  let correction = add (mul a (sub b' b)) (mul b (sub a' a)) in
  let crossed = sub (mul a' b') correction in
  setup crossed;
  let result, crossed_edges, crossed_ring =
    match N.low_zero_algebra_candidate U.size_of_expr crossed with
    | Some result -> result | None -> failwith "crossed-radix mask bridge missing" in
  require
    (R.accepts_compositional ~timeout:2.0 ~pass:"round84-crossed"
       ~equalities:crossed_edges ~ring_equalities:crossed_ring crossed result)
    "crossed-radix compositional proof failed";
  replay crossed result;
  Printf.printf "round84_test: partial linear and mask-bridge proofs passed\n"
