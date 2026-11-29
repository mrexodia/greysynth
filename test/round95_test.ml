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
 let a=v"r95_a"64 and b=v"r95_b"64 and m=v"r95_m"64 and z=v"r95_z"64 in
 let fallback=E.binary E.Xor b z in let selector=E.binary E.Xor fallback(E.binary E.And m(E.binary E.Xor a(E.binary E.Xor b z))) in setup selector;let sc=match N.bitwise_selector_candidate U.size_of_expr selector with Some x->x|None->failwith"selector" in req(R.accepts_compositional~pass:"r95-sel"~equalities:[]~linear_mba_equalities:[selector,sc]selector sc)"selector proof";replay selector sc;
 let comp=E.binary E.Plus(E.binary E.Mul(E.unary E.Not a)b)(E.binary E.Plus(E.binary E.Mul a z)z) in setup comp;let cc,lin,ring=match N.ring_complement_factor_candidate U.size_of_expr comp with Some x->x|None->failwith"complement" in req(R.accepts_compositional~pass:"r95-comp"~equalities:[]~linear_mba_equalities:lin~ring_equalities:ring comp cc)"comp proof";replay comp cc;
 let bit=v"r95_bit"1 in ignore(simplify(E.binary E.Mul bit bit));
 let u=E.binary E.Lsl a(c 64 32) and w=E.binary E.Lsl b(c 64 32) in let da=E.binary E.Minus(E.binary E.Xor u z)z and db=E.binary E.Minus(E.binary E.Xor w m)m in let additive=E.binary E.Plus(E.binary E.Mul z m)(E.binary E.Mul da db) in ignore(simplify additive);
 Printf.printf"round95_test: selectors, complement factors, bit squares and nilpotence passed\n"
