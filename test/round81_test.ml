module E = Libterm.Sexpr.Expr
module N = Greysynth__Normalization
module U = Greysynth_utils.Utils

let require condition message = if not condition then failwith message
let c width value = E.constant (Bitvector.of_int ~size:width value)
let v name width = E.var name width name
let candidates expression = N.peepholes (Sample_evaluator.make 1).eval expression
let has expected expression = List.exists (E.is_equal expected) (candidates expression)
let slice lo hi value = E.restrict ~lo ~hi value

let () =
  (* Split equality, zero-high comparison, and arbitrary contiguous ranges. *)
  let a = v "r81_a" 16 and b = v "r81_b" 16 in
  let ah = slice 8 15 a and bh = slice 8 15 b
  and al = slice 0 7 a and bl = slice 0 7 b in
  let split_eq = E.binary E.And (E.binary E.Eq al bl) (E.binary E.Eq ah bh) in
  require (has (E.binary E.Eq a b) split_eq) "split equality missing";
  let narrow = v "r81_narrow" 8 in
  let zero_cmp = E.binary E.Or
      (E.binary E.And (E.binary E.Eq (c 8 0) bh)
         (E.binary E.Ult narrow bl))
      (E.binary E.Ult (c 8 0) bh) in
  require (has (E.binary E.Ult (E.unary (E.Uext 8) narrow) b) zero_cmp)
    "zero-high comparison missing";
  let wa = v "r81_wa" 64 and wb = v "r81_wb" 64 in
  let ha = slice 21 37 wa and hb = slice 21 37 wb
  and la = slice 0 20 wa and lb = slice 0 20 wb in
  let range_cmp = E.binary E.Or
      (E.binary E.And (E.binary E.Eq ha hb) (E.binary E.Ult la lb))
      (E.binary E.Ult ha hb) in
  require (has (E.binary E.Ult (slice 0 37 wa) (slice 0 37 wb)) range_cmp)
    "contiguous-range comparison missing";

  (* Bitwise operation over concatenated adjacent slices. *)
  let bitwise_concat = E.binary E.Concat
      (E.binary E.Xor ah bh) (E.binary E.Xor al bl) in
  require (has (E.binary E.Xor a b) bitwise_concat)
    "bitwise concat factoring missing";

  (* Sign and wrapped unsigned extension identities. *)
  let x8 = v "r81_x8" 8 in
  let sign = slice 7 7 x8 in
  let sign_term = E.binary E.Lsl (E.unary (E.Uext 15) sign) (c 16 8) in
  let sign_extend = E.binary E.Minus (E.unary (E.Uext 8) x8) sign_term in
  require (has (E.unary (E.Sext 8) x8) sign_extend)
    "sign extension identity missing";
  let y8 = v "r81_y8" 8 in
  let base_diff = E.binary E.Minus (E.unary (E.Uext 8) x8)
      (E.unary (E.Uext 8) y8) in
  let correction = E.binary E.Mul (c 16 256)
      (E.unary (E.Uext 15) (E.binary E.Ult x8 y8)) in
  let wrapped = E.binary E.Plus base_diff correction in
  require (has (E.unary (E.Uext 8) (E.binary E.Minus x8 y8)) wrapped)
    "wrapped unsigned subtraction missing";
  let sum8 = E.binary E.Plus x8 y8 in
  let carry = E.binary E.Ult sum8 x8 in
  let negative_power = c 16 65280 in
  let add_correction = E.binary E.Mul negative_power (E.unary (E.Uext 15) carry) in
  let wrapped_add = E.binary E.Plus
      (E.binary E.Plus (E.unary (E.Uext 8) x8) (E.unary (E.Uext 8) y8))
      add_correction in
  require (has (E.unary (E.Uext 8) sum8) wrapped_add)
    "wrapped unsigned addition missing";
  let signed_correction = E.binary E.Mul negative_power
      (E.unary (E.Uext 15) (slice 7 7 sum8)) in
  let wrapped_signed = E.binary E.Plus (E.unary (E.Uext 8) sum8) signed_correction in
  require (has (E.unary (E.Sext 8) sum8) wrapped_signed)
    "wrapped signed extension missing";

  (* Variable-driven narrow div/rem recovery. *)
  let da = v "r81_da" 4 and db = v "r81_db" 4 in
  let inflated = List.fold_left (fun value _ -> E.binary E.Plus value (c 4 0))
      (E.binary E.Smod da db) (List.init 6 Fun.id) in
  require
    (match N.probe_narrow_divrem U.size_of_expr inflated with
     | Some candidate -> E.is_equal candidate (E.binary E.Smod da db)
     | None -> false)
    "variable-driven div/rem probe missing";

  (* Half swap and conditional logarithmic barrel shift. *)
  let swap = E.binary E.Concat (slice 0 7 a) (slice 8 15 a) in
  require (has (E.binary E.Rol a (c 16 8)) swap) "half rotate missing";
  let count = v "r81_count" 4 in
  let low_count = E.unary (E.Uext 13) (slice 0 2 count) in
  let shifted_half = E.unary (E.Uext 8) (slice 8 15 a) in
  let selected = E.ite (E.binary E.Eq (slice 3 3 count) (c 1 0)) a shifted_half in
  let barrel = E.binary E.Lsr selected low_count in
  let full_count = E.unary (E.Uext 12) (slice 0 3 count) in
  require (has (E.binary E.Lsr a full_count) barrel)
    "conditional barrel shift missing";
  Printf.printf "round81_test: typed wave-3 identities passed\n"
