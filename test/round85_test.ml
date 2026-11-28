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
  (* Every XOR, multiplication, addition, and correction-factor order is commuted. *)
  let a = v "r85_a" 64 and b = v "r85_b" 64
  and p = v "r85_p" 64 and q = v "r85_q" 64
  and r = v "r85_r" 64 and s = v "r85_s" 64 in
  let h1 = add (mul p q) (E.binary E.Xor p q)
  and h2 = add (mul r s) (E.binary E.Or r s) in
  let u = mul (c 64 0x1_0000_0000) h1
  and w = mul (c 64 0x1_0000_0000) h2 in
  let ap = E.binary E.Xor u a and bp = E.binary E.Xor b w in
  let low_a = E.unary (E.Uext 32) (E.restrict ~lo:0 ~hi:31 a)
  and low_b = E.unary (E.Uext 32) (E.restrict ~lo:0 ~hi:31 b) in
  let first = mul (sub ap a) low_b
  and second = mul (sub bp b) low_a in
  let crossed = sub (mul bp ap) (add first second) in
  setup crossed;
  let candidate, equalities, ring_equalities =
    match N.low_zero_algebra_candidate U.size_of_expr crossed with
    | Some result -> result | None -> failwith "commuted bilinear candidate missing" in
  require (E.is_equal candidate (mul a b) || E.is_equal candidate (mul b a))
    "commuted bilinear result was not a*b";
  let debug = P.create crossed in
  List.iter (fun (l,r) -> P.record debug ~pass:"debug" l r) equalities;
  List.iter (fun (l,r) -> P.record_ring debug ~pass:"debug" l r) ring_equalities;
  let report = P.verify ~timeouts:[2.0] ~original:crossed ~candidate
      (P.finish debug candidate) in
  require
    (R.accepts_compositional ~timeout:2.0 ~pass:"round85-crossed"
       ~equalities ~ring_equalities crossed candidate)
    ("commuted bilinear mask-bridge proof failed: " ^ Yojson.Basic.to_string report);
  replay crossed candidate;

  (* Boolean pairs combine even when both operands are nonlinear/compound. *)
  let xs = Array.init 5 (fun i -> v ("r85_x" ^ string_of_int i) 64) in
  let left = mul xs.(0) xs.(1) and right = E.binary E.Xor xs.(2) xs.(3) in
  let boolean_sum = add (E.binary E.And left right)
      (add xs.(4) (add (c 64 1) (E.binary E.Or left right))) in
  setup boolean_sum;
  let result, ring_equalities, linear_mba_equalities =
    match N.boolean_pair_sum_candidate U.size_of_expr boolean_sum with
    | Some result -> result | None -> failwith "Boolean-pair sum candidate missing" in
  require (U.size_of_expr result < U.size_of_expr boolean_sum)
    "Boolean-pair sum did not reduce cost";
  require
    (R.accepts_compositional ~pass:"round85-boolean-pair" ~equalities:[]
       ~ring_equalities ~linear_mba_equalities boolean_sum result)
    "Boolean-pair decidable proof failed";
  replay boolean_sum result;
  Printf.printf "round85_test: commuted mask bridges and Boolean pairs passed\n"
