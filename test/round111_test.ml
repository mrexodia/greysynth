module E=Libterm.Sexpr.Expr
module C=Greysynth__Config
module R=Greysynth__Rewrite
module P=Rewrite_proof
module J=Yojson.Basic.Util
module N=Greysynth__Normalization
let req x m=if not x then failwith m
let v n w=E.var n w n
let setup o=C.reset_defaults();C.evaluator:=Sample_evaluator.make~variables:(Sample_evaluator.variables_of_expr o)~seed:111 128;C.g_total_timeout:=0.;C.g_has_timedout:=false;C.c_reject_non_equiv_simplifications:=true;R.reset~original:o();R.start_recording o
let accept o candidate edges=setup o;req(R.accepts_compositional~pass:"r111"~equalities:[]~linear_mba_equalities:edges o candidate)"producer";let cert=P.finish(Option.get!(R.journal))candidate in req(J.member"verification"(P.verify~timeouts:[1.;5.]~original:o~candidate cert)=`String"proved_compositional")"replay"
let ()=List.iter(fun width->let a=v"r111_a"width and b=v"r111_b"width in
 let cases=[E.binary E.Plus(E.binary E.And a b)(E.binary E.Or a b);E.binary E.Plus(E.binary E.And a b)(E.binary E.Xor a b);E.binary E.Minus(E.binary E.Or a b)(E.binary E.And a b)]in
 List.iter(fun original->let candidate,edges=match N.boolean_overlap_sum_candidate Greysynth_utils.Utils.size_of_expr original with Some x->x|None->failwith"overlap"in accept original candidate edges)cases;
 let m=v"r111_m"width in let mux=E.binary E.Plus b(E.binary E.Minus(E.binary E.And m a)(E.binary E.And b m))in
 let candidate,edges=match N.arithmetic_mux_candidate Greysynth_utils.Utils.size_of_expr mux with Some x->x|None->failwith"mux"in accept mux candidate edges) [16;32;64];
 Printf.printf"round111_test: zero-SMT overlap and commuted mux rules passed\n"
