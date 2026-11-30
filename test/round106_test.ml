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
 ~variables:(Sample_evaluator.variables_of_expr o)~seed:106 128;C.g_total_timeout:=0.;C.g_has_timedout:=false;
 C.c_reject_non_equiv_simplifications:=true;R.reset~original:o();R.start_recording o
let replay o candidate=let cert=P.finish(Option.get!(R.journal))candidate in
 req(J.member"verification"(P.verify~timeouts:[1.;5.]~original:o~candidate cert)=`String"proved_compositional")"replay"
let ()=List.iter(fun width->
 let a=v"r106_a"width and b=v"r106_b"width and m=v"r106_m"width in
 let mux=E.binary E.Plus(E.binary E.Minus(E.binary E.And m a)(E.binary E.And b m))b in
 let candidate,linear=match N.arithmetic_mux_candidate U.size_of_expr mux with Some x->x|None->failwith"mux"in
 setup mux;req(R.accepts_compositional~pass:"r106-mux"~equalities:[]~linear_mba_equalities:linear mux candidate)"mux proof";replay mux candidate;
 let x=v"r106_x"width and y=v"r106_y"width in
 let base=E.binary E.Minus x y and comp=E.binary E.Plus(E.unary E.Not x)y in
 let borrow=E.binary E.Minus(E.binary E.Xor a base)(E.binary E.Mul(c width 2)(E.binary E.And a comp))in
 let candidate,rings,linear=match N.compound_borrow_candidate U.size_of_expr borrow with Some x->x|None->failwith"borrow"in
 setup borrow;req(R.accepts_compositional~pass:"r106-borrow"~equalities:[]~ring_equalities:rings~linear_mba_equalities:linear borrow candidate)"borrow proof";replay borrow candidate) [16;32;64];
 Printf.printf"round106_test: top-down borrow and commuted mux kernels passed\n"
