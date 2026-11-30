module E=Libterm.Sexpr.Expr
module U=Greysynth_utils.Utils
module N=Greysynth__Normalization
let req x m=if not x then failwith m
let v n w=E.var n w n
let c w n=E.constant(Bitvector.of_int~size:w n)
let ()=let x=v"r113_x"32 and y=v"r113_y"32 and z=v"r113_z"32 in
 let expression=E.ite(E.binary E.Ult x y)(E.binary E.Plus(E.binary E.Mul x(E.unary E.Not y))(E.unary(E.Uext 16)(E.restrict~lo:0~hi:15 z)))(E.binary E.Concat(E.restrict~lo:16~hi:31 x)(E.binary E.Xor(E.restrict~lo:0~hi:15 y)(c 16 7)))in
 List.iter(fun model->U.cost_model:=model;let memoized=N.memoized_cost_function()in req(memoized expression=U.size_of_expr expression)("cost parity:"^U.string_of_cost_model model);req(memoized expression=U.size_of_expr expression)"cached parity")[U.Legacy;U.PaperAst;U.Instruction;U.Readability];U.cost_model:=U.Legacy;
 Printf.printf"round113_test: memoized cost parity passed\n"
