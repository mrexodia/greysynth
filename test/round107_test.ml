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
let setup o=C.reset_defaults();C.evaluator:=Sample_evaluator.make~variables:(Sample_evaluator.variables_of_expr o)~seed:107 128;C.g_total_timeout:=0.;C.g_has_timedout:=false;C.c_reject_non_equiv_simplifications:=true;R.reset~original:o();R.start_recording o
let replay o candidate=let cert=P.finish(Option.get!(R.journal))candidate in req(J.member"verification"(P.verify~timeouts:[1.;5.]~original:o~candidate cert)=`String"proved_compositional")"replay"
let accept o candidate equalities linear semilinear rings=setup o;req(R.accepts_compositional~pass:"r107"~equalities~linear_mba_equalities:linear~semilinear_mba_equalities:semilinear~ring_equalities:rings o candidate)"producer";replay o candidate
let ()=List.iter(fun width->
 let x=v"r107_x"width and y=v"r107_y"width and z=v"r107_z"width in let k=max 1(width/2)in
 let ideal=E.binary E.Lsl z(c width k)in let body=E.binary E.Mul ideal x in
 let masked=E.binary E.And(N.top_mask width k)body in
 let candidate,equalities,rings=match N.low_zero_ideal_candidate U.size_of_expr masked with Some q->q|None->failwith"mask strip"in accept masked candidate equalities[][]rings;
 let factor=E.binary E.Minus(c width 1)ideal in let product=E.binary E.Mul y factor in
 let slice=E.restrict~lo:0~hi:(k-1)product in
 let candidate,equalities,rings=match N.low_zero_ideal_candidate U.size_of_expr slice with Some q->q|None->failwith"slice erase"in accept slice candidate equalities[][]rings;
 let m=v"r107_m"width and a=v"r107_a"width and b=v"r107_b"width in
 let semi=E.binary E.Minus(E.binary E.Plus(E.unary E.Not m)(E.binary E.And m a))(E.binary E.And(E.unary E.Not m)(E.binary E.Xor a b))in
 let candidate,semilinear=match N.semilinear_masked_complement_sum_candidate U.size_of_expr semi with Some q->q|None->failwith"semilinear"in accept semi candidate[][]semilinear[];
 let majority=E.binary E.Or(E.binary E.And x y)(E.binary E.And z(E.binary E.Xor x y))in
 let triangle=E.binary E.Minus(E.binary E.Plus x(E.binary E.Plus y z))(E.binary E.Mul(c width 2)majority)in
 let candidate,linear,rings=match N.three_xor_delta_candidate U.size_of_expr triangle with Some q->q|None->failwith"majority"in accept triangle candidate[]linear[]rings) [8;16;32;64];
 Printf.printf"round107_test: low-zero slices, majority, and semilinear masks passed\n"
