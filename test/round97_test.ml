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
let proof_index=ref 0
let accept o c lin ring=incr proof_index;setup o;req(R.accepts_compositional~pass:"r97"~equalities:[]~linear_mba_equalities:lin~ring_equalities:ring o c)("proof"^string_of_int !proof_index^":" ^ !(R.last_rejection));replay o c
let ()=
 let m=v"r97_m"64 and a=v"r97_a"64 and b=v"r97_b"64 in let x=E.binary E.Mul m a and y=E.binary E.Mul m b in let fd=E.binary E.Minus(E.binary E.Mul m(E.binary E.Plus a b))(E.binary E.Mul(c 64 2)(E.binary E.And x y)) in let fc,fl,fr=match N.factored_xor_delta_candidate U.size_of_expr fd with Some z->z|None->failwith"factored" in accept fd fc fl fr;
 let pos=E.binary E.Minus(E.binary E.And a b)(E.binary E.Plus a b) in let pc,pr,pl=match N.compound_borrow_candidate U.size_of_expr pos with Some z->z|None->failwith"borrow" in accept pos pc pl pr;
 let neg=E.binary E.Plus(E.unary E.Minus(E.binary E.And a b))(E.binary E.Plus a b) in let nc,nr,nl=match N.compound_borrow_candidate U.size_of_expr neg with Some z->z|None->failwith"or" in accept neg nc nl nr;
 let cd=E.binary E.Plus(E.binary E.Minus(E.binary E.Mul(c 64 2)(E.binary E.And a b))a)(E.unary E.Not b) in let cc,cr,cl=match N.complement_delta_candidate U.size_of_expr cd with Some z->z|None->failwith"delta" in req(U.size_of_expr cc<U.size_of_expr cd)"delta cost";accept cd cc cl cr;
 let k=v"r97_k"64 and p=v"r97_p"64 and q=v"r97_q"64 in let mt=E.binary E.Plus(E.binary E.Mul(E.binary E.Plus(c 64 1)k)a)(E.binary E.Plus(E.binary E.Mul k(E.binary E.Minus p q))(E.binary E.Minus p q)) in setup mt;let mc=match N.ring_unit_multiterm_candidate U.size_of_expr mt with Some z->z|None->failwith"multi" in req(R.accepts_compositional~pass:"r97-ring"~equalities:[]~ring_equalities:[mt,mc]mt mc)"ring";replay mt mc;
 Printf.printf"round97_test: factored delta, borrow, complement and multiterm passed\n"
