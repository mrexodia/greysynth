module E = Libterm.Sexpr.Expr
module N = Greysynth__Normalization
module U = Greysynth_utils.Utils

let require condition message = if not condition then failwith message
let c width value = E.constant (Bitvector.of_int ~size:width value)
let v name width = E.var name width name
let candidates expression = N.peepholes (Sample_evaluator.make 1).eval expression

let () =
  let x = v "r79_x" 64 and y = v "r79_y" 64 in
  let rec deep n value =
    if n = 0 then value else deep (n - 1) (E.binary E.Plus value (E.binary E.Xor x y))
  in
  let inner = E.binary E.Mul (c 64 256) (deep 80 x) in
  let restricted = E.restrict ~lo:0 ~hi:7 inner in
  (match N.lowk_restrict_pushdown restricted with
  | Some (_, pushed, smt, _, ring, _, true) ->
      require (E.is_equal pushed (c 8 0)) "low-k annihilator did not produce zero";
      require (smt <> [] && ring <> []) "low-k proof was not decomposed"
  | _ -> failwith "low-k decomposed pushdown missing");

  let atom = E.binary E.Plus (E.binary E.Mul x y) (E.binary E.Xor x y) in
  let rec power n = if n = 1 then atom else E.binary E.Mul (power (n - 1)) atom in
  let polynomial = E.binary E.Minus (power 9) (power 9) in
  require
    (match N.ring_polynomial_candidate U.size_of_expr polynomial with
     | Some candidate -> E.is_equal candidate (c 64 0)
     | None -> false)
    "opaque ring-polynomial fallback missing";

  let narrow_x = v "r79_nx" 8 and narrow_y = v "r79_ny" 8 in
  let opaque = E.restrict ~lo:0 ~hi:4 (E.binary E.Or narrow_x narrow_y) in
  let rec npower n = if n = 1 then opaque else E.binary E.Mul (npower (n - 1)) opaque in
  let narrow = npower 8 in
  require
    (match N.probe_low_width_opaque U.size_of_expr narrow with
     | Some candidate -> U.size_of_expr candidate < U.size_of_expr narrow
                         && Greysynth__Rewrite.samples_agree narrow candidate
     | None -> false)
    "low-width opaque exact probe missing";

  let z = v "r79_z" 64 in
  let boolean_sum = E.binary E.Plus (E.binary E.And x y)
      (E.binary E.Plus z (E.binary E.Or y x)) in
  let expected = E.binary E.Plus z (E.binary E.Plus x y) in
  require (List.exists (E.is_equal expected) (candidates boolean_sum))
    "associated Boolean-sum peephole missing";
  Printf.printf "round79_test: decomposed low-k, opaque ring/probe and Boolean sum passed\n"
