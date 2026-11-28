module E = Libterm.Sexpr.Expr
module U = Greysynth_utils.Utils
module N = Greysynth__Normalization
let require x m = if not x then failwith m
let c w v = E.constant (Bitvector.of_int ~size:w v)
let () =
  let x = E.var "r71_x" 64 "r71_x" and y = E.var "r71_y" 64 "r71_y" in
  let bucket m = E.binary E.Plus (E.binary E.And x (c 64 m))
      (E.binary E.Minus y (E.binary E.And x (c 64 m))) in
  let sum = E.binary E.Plus (bucket 0x55) (bucket 0x33) in
  let source = E.binary E.Mul (c 64 3) (E.binary E.Plus sum sum) in
  let result = N.dag_bottom_up_simplify ~zero_smt:true source in
  require (U.size_of_expr result < U.size_of_expr source) "maximal mask bucket did not reduce";
  Printf.printf "round71_test: maximal mask bucket passed\n"
