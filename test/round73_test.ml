module E = Libterm.Sexpr.Expr
module U = Greysynth_utils.Utils
module N = Greysynth__Normalization
let require x m = if not x then failwith m
let c w v = E.constant (Bitvector.of_int ~size:w v)
let () =
  let x = E.var "r73_x" 64 "r73_x" in
  let source = E.binary E.Minus (E.binary E.Mul (c 64 7) x) (c 64 1) in
  let candidates = N.peepholes (Sample_evaluator.make 1).eval source in
  require (List.exists (fun v -> U.size_of_expr v < U.size_of_expr source) candidates)
    "scaled-minus-one peephole missing";
  let neg = E.unary E.Not (E.binary E.Plus (c 64 (-1)) x) in
  require (E.is_equal (N.demorgan_not (match neg with E.Unary {x;_}->x|_->assert false))
      (E.unary E.Minus x)) "De Morgan minus-one rewrite missing";
  Printf.printf "round73_test: two's-complement peepholes passed\n"
