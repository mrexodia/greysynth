module E = Libterm.Sexpr.Expr
module U = Greysynth_utils.Utils
module C = Greysynth__Config
module R = Greysynth__Rewrite
let require x m = if not x then failwith m
let c w v = E.constant (Bitvector.of_int ~size:w v)
let add = E.binary E.Plus and sub = E.binary E.Minus and mul = E.binary E.Mul
let band = E.binary E.And and bor = E.binary E.Or and bxor = E.binary E.Xor
let bnot = E.unary E.Not
let check maximum source expected =
  C.reset_defaults (); C.evaluator := Sample_evaluator.make
      ~variables:(Sample_evaluator.variables_of_expr source) 32;
  C.g_total_timeout := 0.; R.reset ~original:source (); R.start_recording source;
  require (U.size_of_expr expected <= maximum)
    (Printf.sprintf "expected form size %d exceeds %d" (U.size_of_expr expected) maximum);
  require (R.accepts_compositional ~pass:"r72" ~equalities:[]
      ~linear_mba_equalities:[source,expected] source expected)
    "exact linear identity did not certify"
let () =
  let v0=E.var "v0" 64 "v0" and v1=E.var "v1" 64 "v1" in
  check 12 (add (sub (sub (c 64 (-7)) (mul (c 64 8) v0)) (mul (c 64 15) v1))
      (mul (c 64 23) (band v0 v1)))
    (sub (mul (c 64 7) (bor v0 (bnot v1))) (mul (c 64 8) (bxor v0 v1)));
  let x=E.var "x" 64 "x" and b=E.var "b" 64 "b" in
  check 8 (sub (mul (c 64 2) (bnot b)) (mul (c 64 4) (band (bnot b) x)))
    (mul (c 64 2) (sub (bnot x) (bxor x b)));
  check 10 (sub (mul (c 64 2) (bor (bnot x) b)) (mul (c 64 4) (band (bnot x) b)))
    (mul (c 64 2) (sub (bor x (bnot b)) (bxor x b)));
  let y=E.var "y" 64 "y" and z=E.var "z" 64 "z" in
  check 10 (mul (c 64 11) (bxor (band (bxor x y) z) (band (bnot y) x)))
    (mul (c 64 11) (band (bxor x y) (bnot (bxor y z))));
  check 10 (mul (c 64 6) (bxor (band (bnot (bxor x z)) b) (band x z)))
    (mul (c 64 6) (band (bnot (bxor x z)) (bxor b x)));
  Printf.printf "round72_test: five exact linear identities passed\n"
