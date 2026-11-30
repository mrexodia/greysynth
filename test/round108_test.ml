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
let setup o=C.reset_defaults();C.evaluator:=Sample_evaluator.make~variables:(Sample_evaluator.variables_of_expr o)~seed:108 128;C.g_total_timeout:=0.;C.g_has_timedout:=false;C.c_reject_non_equiv_simplifications:=true;R.reset~original:o();R.start_recording o
let replay o candidate=let cert=P.finish(Option.get!(R.journal))candidate in req(J.member"verification"(P.verify~timeouts:[1.;5.]~original:o~candidate cert)=`String"proved_compositional")"replay"
let ()=List.iter(fun width->
 let a=v"r108_a"width and b=v"r108_b"width in let hi=max 0(width/2-1)in
 let ra=E.restrict~lo:0~hi a and rb=E.restrict~lo:0~hi b in
 let original=E.binary E.Xor ra rb in
 let rec restricts=function E.Unary { f=E.Restrict _;x;_ }->1+restricts x|E.Unary { x;_ }->restricts x|E.Binary { x;y;_ }->restricts x+restricts y|E.Ite { c;t;e;_ }->restricts c+restricts t+restricts e|_->0 in
 let weighted expression=U.size_of_expr expression+restricts expression in
 let candidate=match N.restrict_pullup_candidate weighted original with Some x->x|None->failwith(Printf.sprintf"pullup:%d"(U.size_of_expr original))in
 setup original;req(R.accepts~allow_equal_cost:true~pass:"r108-pullup"original candidate)"pullup proof";replay original candidate;
 let m=c width 2 in let complement=E.constant(Bitvector.lognot(Bitvector.of_int~size:width 2))in
 let semi=E.binary E.Minus(E.binary E.Plus complement(E.binary E.And m a))(E.binary E.And complement(E.binary E.Xor a b))in
 let candidate,edges=match N.semilinear_masked_complement_sum_candidate U.size_of_expr semi with Some x->x|None->failwith"constant semilinear"in
 setup semi;req(R.accepts_compositional~pass:"r108-semi"~equalities:[]~semilinear_mba_equalities:edges semi candidate)"semi proof";replay semi candidate) [8;16;32;64];
 Printf.printf"round108_test: restrict pull-up and constant semilinear masks passed\n"
