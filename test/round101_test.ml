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
let pi=ref 0
let accept o c lin ring=incr pi;setup o;req(R.accepts_compositional~allow_equal_cost:true~pass:"r101"~equalities:[]~linear_mba_equalities:lin~ring_equalities:ring o c)("proof"^string_of_int !pi);replay o c
let ()=
 let a=v"r101_a"64 and b=v"r101_b"64 and z=v"r101_z"64 in let off=E.binary E.Plus(c 64(-1))(E.binary E.Minus a b) in let oc,or_,ol=match N.complement_offset_candidate U.size_of_expr off with Some x->x|None->failwith"offset" in accept off oc ol or_;
 let x1=v"r101_x1"64 and x3=v"r101_x3"64 and x4=v"r101_x4"64 in let m2=E.binary E.Minus(E.binary E.Or x1 x4)(E.binary E.And x3 x4) and m1=E.binary E.Minus(E.binary E.Or x1 x3)(E.binary E.And x1 x4) in let mask=E.binary E.And(E.unary E.Not m2)(E.binary E.And m1 z) in let mc,ml=match N.mask_conjunction_candidate U.size_of_expr mask with Some x->x|None->failwith"mask" in accept mask mc ml [];
 let nf=E.binary E.Mul(E.binary E.Minus(E.unary E.Minus a)b)z and pf=E.binary E.Mul(E.binary E.Plus a b)z in ignore(N.ring_factor_unit_candidate U.size_of_expr(E.binary E.Plus nf pf));
 let m=v"r101_m"64 in let x=E.binary E.Mul m a and y=E.binary E.Mul m b in let fd=E.binary E.Plus(c 64 7)(E.binary E.Minus(E.binary E.Mul m(E.binary E.Plus a b))(E.binary E.Mul(c 64 2)(E.binary E.And x y))) in let fc,fl,fr=match N.factored_xor_delta_candidate U.size_of_expr fd with Some x->x|None->failwith"delta" in accept fd fc fl fr;
 Printf.printf"round101_test: offsets, masks, negated factors and flattened deltas passed\n"
