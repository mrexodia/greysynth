module E = Libterm.Sexpr.Expr
module N = Greysynth__Normalization
module C = Greysynth__Config
module U = Greysynth_utils.Utils

let require condition message = if not condition then failwith message
let c width value = E.constant (Bitvector.of_int ~size:width value)
let v name width = E.var name width name
let candidates expression = N.peepholes (Sample_evaluator.make 1).eval expression
let has expected expression = List.exists (E.is_equal expected) (candidates expression)

let () =
  (* Overflow, not merely no-gain, enables opaque ring strategies under e-graph. *)
  let x = v "r83_x" 64 and y = v "r83_y" 64 in
  let atom = E.binary E.Plus (E.binary E.Mul x y) (E.binary E.Xor x y) in
  let rec power base n = if n = 1 then base else E.binary E.Mul (power base (n - 1)) base in
  let polynomial = E.binary E.Minus (power atom 9) (power atom 9) in
  let saved = !(C.c_egraph_extraction) in
  C.c_egraph_extraction := true;
  require
    (match N.ring_polynomial_candidate U.size_of_expr polynomial with
     | Some candidate -> E.is_equal candidate (c 64 0)
     | None -> false)
    "overflowed opaque ring fallback was disabled under e-graph";
  let neg_atom = E.unary E.Not atom in
  let not_polynomial = E.binary E.Minus (power neg_atom 9) (power neg_atom 9) in
  require (Option.is_some (N.ring_not_bridge_candidate U.size_of_expr not_polynomial))
    "widened ring-NOT bridge missing";
  C.c_egraph_extraction := saved;

  (* Low-zero products, XOR deltas, and crossed-radix cancellation. *)
  let a = v "r83_a" 64 and b = v "r83_b" 64 in
  let shifted_b = E.binary E.Lsl b (c 64 32) in
  require (N.low_zero_bits shifted_b >= 32) "low-zero analysis missed a shift";
  let low_a = E.unary (E.Uext 32) (E.restrict ~lo:0 ~hi:31 a) in
  require
    (match N.low_zero_algebra_candidate U.size_of_expr (E.binary E.Mul low_a shifted_b) with
     | Some (candidate, _, _) -> E.is_equal candidate (E.binary E.Mul a shifted_b)
     | None -> false)
    "redundant low product slice missing";
  let shifted_a = E.binary E.Lsl a (c 64 32) in
  require
    (match N.low_zero_algebra_candidate U.size_of_expr
             (E.binary E.Mul shifted_a shifted_b) with
     | Some (candidate, _, _) -> E.is_equal candidate (c 64 0)
     | None -> false)
    "nilpotent product missing";
  let delta = E.binary E.Plus shifted_a
      (E.binary E.Mul (c 64 (-2)) (E.binary E.And shifted_a a)) in
  require (has (E.binary E.Minus (E.binary E.Xor shifted_a a) a) delta)
    "XOR-delta recovery missing";
  let u = shifted_a and w = shifted_b in
  require (N.low_zero_bits u + N.low_zero_bits w >= 64)
    "bilinear perturbations were not recognized as high-half";
  let a' = E.binary E.Xor u a and b' = E.binary E.Xor w b in
  let correction = E.binary E.Plus
      (E.binary E.Mul a (E.binary E.Minus b' b))
      (E.binary E.Mul b (E.binary E.Minus a' a)) in
  let crossed = E.binary E.Minus (E.binary E.Mul a' b') correction in
  require
    (match N.low_zero_algebra_candidate U.size_of_expr crossed with
     | Some (candidate, _, _) -> E.is_equal candidate (E.binary E.Mul a b)
     | None -> false)
    "bilinear crossed-radix cancellation missing";

  (* Parity-XOR and unified bit-zero pushdown. *)
  let bit = E.unary (E.Uext 63) (E.restrict ~lo:0 ~hi:0 x) in
  let parity = E.binary E.Minus (E.binary E.Mul (c 64 2) bit) x in
  require (has (E.binary E.Minus (c 64 1) (E.binary E.Xor x (c 64 1))) parity)
    "parity-XOR recovery missing";
  let z32 = v "r83_z32" 32 and q32 = v "r83_q32" 32 in
  let inner = E.binary E.Plus (E.binary E.Mul (c 32 2) q32) z32 in
  let masked = E.binary E.And (c 64 1) (E.unary (E.Uext 32) inner) in
  require
    (match N.lowk_restrict_pushdown masked with
     | Some (_, pushed, equalities, _, ring, _, _) ->
         U.size_of_expr pushed < U.size_of_expr masked && equalities <> [] && ring <> []
     | None -> false)
    "unified bit-zero pushdown missing";
  Printf.printf "round83_test: overflow ring, low-zero algebra and parity passed\n"
