module E=Libterm.Sexpr.Expr
module U=Greysynth_utils.Utils
module C=Greysynth__Config
module R=Greysynth__Rewrite
module N=Greysynth__Normalization
module P=Rewrite_proof
module J=Yojson.Basic.Util
let req x m=if not x then failwith m
let c w x=E.constant(Bitvector.of_int~size:w x)
let v n w=E.var n w n
let setup o=C.reset_defaults();C.evaluator:=Sample_evaluator.make~variables:(Sample_evaluator.variables_of_expr o)~seed:0 64;C.g_total_timeout:=0.;C.g_has_timedout:=false;C.c_reject_non_equiv_simplifications:=true;R.reset~original:o();R.start_recording o
let replay o r=let cert=P.finish(Option.get!(R.journal))r in req(J.member"verification"(P.verify~timeouts:[1.;5.]~original:o~candidate:r cert)=`String"proved_compositional")"replay"
let simplify o=setup o;let r=N.dag_bottom_up_simplify~smt_budget:3. o in req(U.size_of_expr r<=U.size_of_expr o)"cleanup";replay o r;r
let ()=
 let u=v"r94_u"64 and a=v"r94_a"64 in let delta=E.binary E.Minus u(E.binary E.Mul(c 64 2)(E.binary E.And u a)) in ignore(simplify delta);
 let x=v"r94_x"64 and y=v"r94_y"64 and z=v"r94_z"64 in let atom=E.binary E.Plus x y in let partial=E.binary E.Minus(E.binary E.Plus z(E.binary E.And atom x))(E.binary E.Plus x atom) in ignore(simplify partial);

 ignore(simplify(E.binary E.Plus(E.unary E.Minus(E.binary E.Mul x y))z));
 let p=v"r94_p"8 and q=v"r94_q"8 in let inner=E.binary E.Plus(E.binary E.Mul(c 8 4)p)q in let bit=E.binary E.And(c 64 1)(E.unary(E.Uext 56)inner) in ignore(simplify bit);
 Printf.printf"round94_test: delta, compound atoms, negation and bit0 passed\n"
