module E=Libterm.Sexpr.Expr
module U=Greysynth_utils.Utils
module C=Greysynth__Config
module R=Greysynth__Rewrite
module N=Greysynth__Normalization
module P=Rewrite_proof
module J=Yojson.Basic.Util
let req x m=if not x then failwith m
let c w x=E.constant(Bitvector.of_int ~size:w x)
let v n w=E.var n w n
let setup o=C.reset_defaults();C.evaluator:=Sample_evaluator.make ~variables:(Sample_evaluator.variables_of_expr o) ~seed:0 64;C.g_total_timeout:=0.;C.g_has_timedout:=false;C.c_reject_non_equiv_simplifications:=true;R.reset ~original:o ();R.start_recording o
let replay o r=let cert=P.finish(Option.get !(R.journal)) r in req(J.member "verification"(P.verify ~timeouts:[1.;5.] ~original:o ~candidate:r cert)=`String"proved_compositional")"replay"
let ()=
 let a=v"r91_a"64 and b=v"r91_b"64 and h=v"r91_h"64 in
 let u=E.binary E.Mul(c 64 0x1_0000_0000)h in
 let vv=E.binary E.Mul(c 64 0x1_0000_0000)(v"r91_v"64) in
 let ap=E.binary E.Xor u a and vp=E.binary E.Xor b vv in
 let raw=E.binary E.Plus u(E.binary E.Mul(c 64(-2))(E.binary E.And u a)) in
 let source=E.binary E.Minus(E.binary E.Mul ap vp)(E.binary E.Plus(E.binary E.Mul b raw)(E.binary E.Mul(E.binary E.Minus vp b)a)) in
 req(Option.is_some(N.low_zero_algebra_candidate U.size_of_expr source))"bilinear";
 let small=v"r91_s"8 in let masked=E.binary E.And(c 64 1)(E.unary(E.Uext 56)(E.binary E.Mul(c 8 2)small)) in
 req(Option.is_some(N.lowk_restrict_homomorphism_candidate U.size_of_expr masked))"bit0";
 let x=v"r91_x"64 and y=v"r91_y"64 in let nx=E.binary E.Mul x y in
 let poly=E.binary E.Plus(E.binary E.Plus(E.binary E.Mul nx a)(E.binary E.Mul nx b))(c 64 0) in
 req(Option.is_some(N.cofactor_polynomial_factor_candidate U.size_of_expr poly))"cofactor";
 setup poly;let candidate=match N.ring_factor_unit_candidate U.size_of_expr poly with Some z->z|None->failwith"factor" in
 req(R.accepts_compositional ~allow_equal_cost:true ~pass:"r91" ~equalities:[] ~ring_equalities:[poly,candidate] poly candidate)"proof";replay poly candidate;
 Printf.printf"round91_test: cofactor, bilinear and bit0 passed\n"
