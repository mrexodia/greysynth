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
let accept o c lin ring=incr pi;setup o;req(R.accepts_compositional~pass:"r99"~equalities:[]~linear_mba_equalities:lin~ring_equalities:ring o c)("proof"^string_of_int !pi);replay o c
let ()=
 let a=v"r99_a"64 and b=v"r99_b"64 in let loa=E.unary(E.Uext 32)(E.restrict~lo:0~hi:31 a) and lob=E.unary(E.Uext 32)(E.restrict~lo:0~hi:31 b) and hia=E.binary E.And(c 64 (-4294967296))a in let limb=E.binary E.Plus(E.binary E.Mul loa b)(E.binary E.Mul lob hia) in setup limb;let lc,le,lr=match N.limb_product_candidate U.size_of_expr limb with Some x->x|None->failwith"limb" in let pb=P.create limb in List.iter(fun(l,r)->P.record pb~pass:"r99" l r)le;List.iter(fun(l,r)->P.record_ring pb~pass:"r99" l r)lr;let rep=P.verify~timeouts:[5.]~original:limb~candidate:lc(P.finish pb lc)in req(R.accepts_compositional~timeout:5.~pass:"r99-limb"~equalities:le~ring_equalities:lr limb lc)("limb proof:"^Yojson.Basic.to_string rep);replay limb lc;
 let m=v"r99_m"64 in let x=E.binary E.Mul m a and y=E.binary E.Mul m b in let fd=E.binary E.Plus(c 64 7)(E.binary E.Minus(E.binary E.Mul m(E.binary E.Plus a b))(E.binary E.Mul(c 64 2)(E.binary E.And x y))) in let fc,fl,fr=match N.factored_xor_delta_candidate U.size_of_expr fd with Some z->z|None->failwith"delta" in accept fd fc fl fr;
 let cb=E.binary E.Plus(E.binary E.Mul(c 64 2)(E.binary E.And a b))(E.binary E.Plus(E.unary E.Minus a)(E.unary E.Minus b)) in let cc,cr,cl=match N.compound_borrow_candidate U.size_of_expr cb with Some z->z|None->failwith"borrow" in accept cb cc cl cr;
 let comp=E.unary E.Minus(E.binary E.Plus(E.binary E.Mul a b)b) in let pc,pl,pr=match N.complement_unit_factor_candidate U.size_of_expr comp with Some z->z|None->failwith"unit" in accept comp pc pl pr;
 Printf.printf"round99_test: limb, flattened delta, compound xor and complement unit passed\n"
