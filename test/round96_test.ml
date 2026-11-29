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
 let x=v"r96_x"32 and k=v"r96_k"32 in let bit=E.restrict~lo:31~hi:31 x and s=E.unary(E.Sext 31)(E.restrict~lo:31~hi:31 x) in ignore(simplify(E.binary E.Xor s(E.binary E.Lsr(E.binary E.Xor s x)k)));
 let p=v"r96_p"4 in let wide=E.restrict~lo:0~hi:31(E.binary E.Lsl(E.unary(E.Uext 32)x)(E.unary(E.Uext 60)p)) in ignore(simplify wide);
 let cond=v"r96_c"1 and a=v"r96_a"32 and b=v"r96_b"32 in let mask=E.unary(E.Sext 31)cond in ignore(simplify(E.binary E.Or(E.binary E.And(E.unary E.Not mask)a)(E.binary E.And mask b)));
 ignore(simplify(E.binary E.Eq(E.binary E.Xor a b)(c 32 0)));
 ignore(simplify(E.ite cond(E.binary E.Ror a k)a));
 let low=v"r96_low"4 in let assembled=E.binary E.Plus(E.unary(E.Uext 28)low)(E.binary E.And(c 32 16)(E.unary(E.Sext 31)cond)) in ignore(simplify assembled);
 let a16=v"r96_a16"16 and b16=v"r96_b16"16 in let sum=E.binary E.Plus(E.unary(E.Uext 16)a16)(E.unary(E.Uext 16)b16) in let carry=E.restrict~lo:16~hi:16(E.binary E.Plus(E.unary(E.Uext 1)a16)(E.unary(E.Uext 1)b16)) in let corrected=E.binary E.Minus sum(E.binary E.Lsl(E.unary(E.Uext 31)carry)(c 32 16)) in ignore(simplify corrected);
 let high=v"r96_high"3 and low5=v"r96_low5"5 in let rotate_count=E.unary(E.Uext 24)(E.binary E.Concat high low5) in ignore(simplify(E.binary E.Rol x rotate_count));
 let y17=v"r96_y17"17 and lowx=E.restrict~lo:0~hi:16 x in let borrow=E.binary E.Ult lowx y17 in let highx=E.binary E.Minus(E.restrict~lo:17~hi:31 x)(E.unary(E.Uext 14)borrow) in let limb=E.binary E.Concat highx(E.binary E.Minus lowx y17) in ignore(simplify limb);
 ignore bit;Printf.printf"round96_test: typed wave-7 identities passed\n"
