module E=Libterm.Sexpr.Expr
module U=Greysynth_utils.Utils
module C=Greysynth__Config
module R=Greysynth__Rewrite
module N=Greysynth__Normalization
module P=Rewrite_proof
module J=Yojson.Basic.Util
let req x m=if not x then failwith m
let v n w=E.var n w n
let c w n=E.constant(Bitvector.of_int~size:w n)
let setup o=C.reset_defaults();C.evaluator:=Sample_evaluator.make
 ~variables:(Sample_evaluator.variables_of_expr o)~seed:105 128;C.g_total_timeout:=0.;
 C.g_has_timedout:=false;C.c_reject_non_equiv_simplifications:=true;R.reset~original:o();R.start_recording o
let accept o candidate equalities linear rings=
 setup o;req(R.accepts_compositional~pass:"r105"~equalities
  ~linear_mba_equalities:linear~ring_equalities:rings o candidate)"producer";
 let cert=P.finish(Option.get!(R.journal))candidate in
 req(J.member"verification"(P.verify~timeouts:[1.;5.]~original:o~candidate cert)=`String"proved_compositional")"replay"
let power base exponent=List.init exponent(fun _->base)|>N.build_balanced E.Mul
let ()=
 List.iter(fun width->
  let a=v"r105_a"width and x=v"r105_x"width and y=v"r105_y"width in
  let b=E.binary E.Minus x y and comp=E.binary E.Plus(E.unary E.Not x)y in
  let borrow=E.binary E.Minus(E.binary E.Xor a b)
    (E.binary E.Mul(c width 2)(E.binary E.And a comp))in
  let candidate,rings,linear=match N.compound_borrow_candidate U.size_of_expr borrow with
   |Some value->value|None->failwith"compound complement"in
  accept borrow candidate[]linear rings;
  let u=E.binary E.And a x and vv=E.binary E.Xor y a in
  let shifted=E.binary E.Plus u vv in
  let square z=E.binary E.Mul z z in
  let polynomial=E.binary E.Minus(E.binary E.Minus(square shifted)(square u))
    (E.binary E.Mul(E.binary E.Plus(E.binary E.Mul(c width 2)u)vv)vv)in
  let candidate,linear,rings=match N.opaque_ring_polynomial_candidate U.size_of_expr polynomial with
   |Some value->value|None->failwith"opaque polynomial"in
  accept polynomial candidate[]linear rings) [16;32;64];
 List.iter(fun width->
  let s=v"r105_s"width in let exponent=1 lsl(width-2)in
  let p=power s exponent in
  let candidate=match N.carmichael_parity_power_candidate U.size_of_expr p with
   |Some value->value|None->failwith"Carmichael"in
  setup p;req(R.accepts~pass:"r105-carmichael"p candidate)"Carmichael proof";
  let cert=P.finish(Option.get!(R.journal))candidate in
  req(J.member"verification"(P.verify~timeouts:[1.;5.]~original:p~candidate cert)=`String"proved_compositional")"Carmichael replay") [4;5;6];
 let s=v"r105_narrow"5 and n=v"r105_n"5 in
 let i=E.binary E.Mul(c 5 8)n in
 let conjugate=E.binary E.Mul(E.binary E.Plus s i)(E.binary E.Minus s i)in
 let candidate=match N.conjugate_nilpotent_product_candidate U.size_of_expr conjugate with
  |Some value->value|None->failwith"conjugate"in
 accept conjugate candidate[][][conjugate,candidate];
 let bad=v"r105_bad"3 in req(N.carmichael_parity_power_candidate U.size_of_expr(power bad 2)=None)"w3 negative";
 Printf.printf"round105_test: complement polynomials and 2-adic powers passed\n"
