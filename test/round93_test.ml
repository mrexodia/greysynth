module E=Libterm.Sexpr.Expr
module U=Greysynth_utils.Utils
module C=Greysynth__Config
module R=Greysynth__Rewrite
module N=Greysynth__Normalization
module P=Rewrite_proof
module J=Yojson.Basic.Util
let req x m=if not x then failwith m
let c w x=E.constant(Bitvector.of_int ~size:w x)
let v n w=E.var n w n
let setup o=C.reset_defaults();C.evaluator:=Sample_evaluator.make ~variables:(Sample_evaluator.variables_of_expr o) ~seed:0 64;C.g_total_timeout:=0.;C.g_has_timedout:=false;C.c_reject_non_equiv_simplifications:=true;R.reset ~original:o ();R.start_recording o
let replay o r=let cert=P.finish(Option.get !(R.journal))r in req(J.member"verification"(P.verify~timeouts:[1.;5.]~original:o~candidate:r cert)=`String"proved_compositional")"replay"
let simplify o=setup o;let r=N.dag_bottom_up_simplify~smt_budget:3. o in req(U.size_of_expr r<U.size_of_expr o)"no cleanup";replay o r;r
let peephole o=setup o;let cs=N.peepholes(Sample_evaluator.make 1).eval o in let r=match List.find_opt(fun c->U.size_of_expr c<=U.size_of_expr o&&R.samples_agree o c)cs with Some x->x|None->failwith"no peephole" in req(R.accepts~allow_equal_cost:true~timeout:2.~pass:"r93" o r)"peephole proof";replay o r;r
let ()=
 let a=v"r93_a"4 and b=v"r93_b"4 in let d=E.binary E.Plus(E.binary E.Plus(E.binary E.Udiv a b)(c 4 0))(c 4 0) in setup d;let q=match N.probe_narrow_divrem U.size_of_expr d with Some x->x|None->failwith"div" in req(R.accepts~timeout:1.~pass:"r93-div" d q)"div proof";replay d q;
 let x=v"r93_x"32 in let rot=E.binary E.Concat(E.restrict~lo:0~hi:15 x)(E.restrict~lo:16~hi:31 x) in ignore(peephole rot);
 let p=v"r93_p"16 and s=v"r93_s"16 and bit=v"r93_bit"1 in let stripped=E.restrict~lo:0~hi:15(E.binary E.Minus(E.binary E.Minus(E.unary(E.Uext 1)p)(E.unary(E.Uext 1)s))(E.unary(E.Uext 16)bit)) in ignore(peephole stripped);
 let sign=E.unary(E.Sext 15)(E.restrict~lo:15~hi:15 p) and zero=c 16 0 in let low=E.binary E.Plus p s in let carry=E.restrict~lo:16~hi:16(E.binary E.Plus(E.unary(E.Uext 1)p)(E.unary(E.Uext 1)s)) in let high=E.binary E.Plus(E.binary E.Plus sign zero)(E.unary(E.Uext 15)carry) in ignore(simplify(E.binary E.Concat high low));
 Printf.printf"round93_test: div, barrel, borrow and extended limbs passed\n"
