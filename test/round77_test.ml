module E = Libterm.Sexpr.Expr
module U = Greysynth_utils.Utils
module N = Greysynth__Normalization
let require x m = if not x then failwith m
let c w v = E.constant (Bitvector.of_int ~size:w v)
let () =
  let x = E.var "r77_x" 64 "r77_x" in
  let low = E.binary E.And (E.binary E.Mul (c 64 1) x) (c 64 127) in
  require (Option.is_some (N.lowk_restrict_homomorphism_candidate U.size_of_expr low))
    "low-k masked candidate missing";
  let ring = E.binary E.Plus (E.binary E.Mul (E.unary E.Not x) x)
      (E.binary E.Mul (E.binary E.Plus (c 64 1) x) x) in
  require (Option.is_some (N.ring_not_bridge_candidate U.size_of_expr ring))
    "ring NOT bridge missing";
  Printf.printf "round77_test: low-k and ring-NOT upgrades passed\n"
