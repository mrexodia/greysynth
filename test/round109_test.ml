module E=Libterm.Sexpr.Expr
module U=Greysynth_utils.Utils
module C=Greysynth__Config
module R=Greysynth__Rewrite
module P=Rewrite_proof
module J=Yojson.Basic.Util
module N=Greysynth__Normalization
let req x m=if not x then failwith m
let v n w=E.var n w n
let c w n=E.constant(Bitvector.of_int~size:w n)
let setup o=C.reset_defaults();C.evaluator:=Sample_evaluator.make~variables:(Sample_evaluator.variables_of_expr o)~seed:109 128;C.g_total_timeout:=0.;C.g_has_timedout:=false;C.c_reject_non_equiv_simplifications:=true;R.reset~original:o();R.start_recording o
let accept o candidate=setup o;req(R.accepts~allow_equal_cost:true~timeout:1.~pass:"r109"o candidate)"producer";let cert=P.finish(Option.get!(R.journal))candidate in req(J.member"verification"(P.verify~timeouts:[1.;5.]~original:o~candidate cert)=`String"proved_compositional")"replay"
let ()=List.iter(fun width->
 let a=v"r109_a"width and b=v"r109_b"width in
 let sign=Z.shift_left Z.one(width-1)in
 let cmp=E.binary E.Ult(E.binary E.Xor(N.constant width(Z.pred sign))a)(E.binary E.Xor(N.constant width sign)b)in
 let candidate=N.peepholes(fun expression _->Bitvector.zeros(E.sizeof expression))cmp|>List.hd in accept cmp candidate;
 let m=Z.trailing_zeros(Z.of_int width)in
 let p=v"r109_p"(max 1(m-1))and guard=v"r109_g"1 in
 let amount=E.ite guard(c width(width-1))(E.unary(E.Uext(width-E.sizeof p))p)in
 let shift=E.binary E.Asr a amount in
 let candidate=N.peepholes(fun expression _->Bitvector.zeros(E.sizeof expression))shift|>List.find(fun x->U.size_of_expr x<U.size_of_expr shift)in accept shift candidate;
 let mask=E.unary(E.Sext(width-1))guard in
 let mux=E.binary E.And(E.unary E.Not(E.binary E.And mask a))(E.binary E.Or(E.unary E.Not b)mask)in
 let candidate=match N.typed_demorgan_mux_candidate U.size_of_expr mux with Some x->x|None->failwith"mux"in accept mux candidate;
 let h=width/2 and cin=v"r109_cin"1 in
 let hi x=E.restrict~lo:h~hi:(width-1)x and lo x=E.restrict~lo:0~hi:(h-1)x in
 let low=E.binary E.Minus(E.binary E.Minus(E.unary(E.Uext 1)(lo a))(E.unary(E.Uext 1)(lo b)))(E.unary(E.Uext h)cin)in
 let borrow=E.restrict~lo:h~hi:h low in
 let upper=E.binary E.Minus(E.binary E.Minus(E.unary(E.Uext 1)(hi a))(E.unary(E.Uext 1)(hi b)))(E.unary(E.Uext h)borrow)in
 let flag=E.restrict~lo:h~hi:h upper in
 let candidate=match N.nested_borrow_flag_candidate U.size_of_expr flag with Some x->x|None->failwith"borrow"in accept flag candidate;
 let count=v"r109_k"(m+1)in let low_count=E.restrict~lo:0~hi:(m-2)count in
 let low_amount=E.unary(E.Uext(width-m+1))low_count in
 let low_shift=E.binary E.Lsr a low_amount in
 let high_shift=E.unary(E.Uext h)(E.binary E.Lsr(E.restrict~lo:h~hi:(width-1)a)(E.unary(E.Uext(h-m+1))low_count))in
 let inner=E.ite(E.restrict~lo:(m-1)~hi:(m-1)count)high_shift low_shift in
 let barrel=E.ite(E.restrict~lo:m~hi:m count)(c width 0)inner in
 let candidate=match N.typed_barrel_decoder_candidate U.size_of_expr barrel with Some x->x|None->failwith"barrel"in accept barrel candidate) [16;32;64];
 Printf.printf"round109_test: typed barrel, borrow, comparison, mux, and clamp passed\n"
