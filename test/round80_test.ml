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
  (* Universal restriction composition. *)
  let wide = v "r80_wide" 16 in
  require (has (slice 5 8 wide) (slice 2 5 (slice 3 12 wide)))
    "nested restrict composition missing";
  let low = v "r80_low" 8 and high = v "r80_high" 8 in
  require (has high (slice 8 15 (E.binary E.Concat high low)))
    "concat projection missing";
  require (has (c 4 0) (slice 10 13 (E.unary (E.Uext 8) low)))
    "zero-extension projection missing";

  (* Split-limb comparison and signed-mask selection. *)
  let a = v "r80_a" 16 and b = v "r80_b" 16 in
  let ah = slice 8 15 a and bh = slice 8 15 b
  and al = slice 0 7 a and bl = slice 0 7 b in
  let split_cmp = E.binary E.Or
      (E.binary E.And (E.binary E.Eq ah bh) (E.binary E.Ult al bl))
      (E.binary E.Slt ah bh) in
  require (has (E.binary E.Slt a b) split_cmp) "split signed comparison missing";
  let cond = v "r80_cond" 1 and yes = v "r80_yes" 16 and no = v "r80_no" 16 in
  let mask = E.unary (E.Sext 15) cond
  and not_mask = E.unary (E.Sext 15) (E.unary E.Not cond) in
  let select = E.binary E.Or (E.binary E.And mask yes) (E.binary E.And not_mask no) in
  require (has (E.ite cond yes no) select) "signed-mask select missing";

  (* Two-limb carry/borrow and a three-input carry-in. *)
  let carry = slice 8 8
      (E.binary E.Plus (E.unary (E.Uext 1) al) (E.unary (E.Uext 1) bl)) in
  let add_high = E.binary E.Plus (E.binary E.Plus ah bh) (E.unary (E.Uext 7) carry) in
  let add_limb = E.binary E.Concat add_high (E.binary E.Plus al bl) in
  require (has (E.binary E.Plus a b) add_limb) "multi-limb carry missing";
  let borrow = E.binary E.Ult al bl in
  let sub_high = E.binary E.Minus (E.binary E.Minus ah bh)
      (E.unary (E.Uext 7) borrow) in
  let sub_limb = E.binary E.Concat sub_high (E.binary E.Minus al bl) in
  require (has (E.binary E.Minus a b) sub_limb) "multi-limb borrow missing";
  let cin = v "r80_cin" 1 in
  let low3 = E.binary E.Plus (E.binary E.Plus al bl) (E.unary (E.Uext 7) cin) in
  let high3 = E.binary E.Plus (E.binary E.Plus ah bh) (E.unary (E.Uext 7) carry) in
  let add3 = E.binary E.Concat high3 low3 in
  require
    (has (E.binary E.Plus (E.binary E.Plus a b) (E.unary (E.Uext 15) cin)) add3)
    "three-input carry-in missing";

  (* Sign-mask XOR becomes arithmetic right shift. *)
  let amount = v "r80_amount" 16 in
  let sign = E.unary (E.Sext 15) (slice 15 15 a) in
  let sign_shift = E.binary E.Xor sign
      (E.binary E.Lsr (E.binary E.Xor sign a) amount) in
  require (has (E.binary E.Asr a amount) sign_shift) "sign-mask ASR missing";

  (* Guard-bit SWAR lanes can be projected independently. *)
  let left_guarded = E.binary E.Concat ah
      (E.binary E.Concat (c 1 1) al) in
  let right_guarded = E.binary E.Concat bh (E.unary (E.Uext 1) bl) in
  let guarded = slice 9 16 (E.binary E.Minus left_guarded right_guarded) in
  require (has (E.binary E.Minus ah bh) guarded) "SWAR guarded lane missing";

  (* Signed division/remainder through unsigned absolute values. *)
  let sign_b = E.unary (E.Sext 15) (slice 15 15 b) in
  let abs_a = E.binary E.Minus (E.binary E.Xor sign a) sign
  and abs_b = E.binary E.Minus (E.binary E.Xor sign_b b) sign_b in
  let quotient_mask = E.binary E.Xor sign sign_b in
  let sdiv = E.binary E.Minus
      (E.binary E.Xor quotient_mask (E.binary E.Udiv abs_a abs_b)) quotient_mask in
  require (has (E.binary E.Sdiv a b) sdiv) "signed division recovery missing";
  let smod = E.binary E.Minus
      (E.binary E.Xor sign (E.binary E.Umod abs_a abs_b)) sign in
  require (has (E.binary E.Smod a b) smod) "signed remainder recovery missing";
  let na = v "r80_na" 4 and nb = v "r80_nb" 4 in
  let inflated = List.fold_left (fun value _ -> E.binary E.Plus value (c 4 0))
      (E.binary E.Udiv na nb) (List.init 6 Fun.id) in
  require
    (match N.probe_narrow_divrem U.size_of_expr inflated with
     | Some candidate -> E.is_equal candidate (E.binary E.Udiv na nb)
     | None -> false)
    "narrow div/rem probe missing";
  Printf.printf "round80_test: typed compiler idioms passed\n"
