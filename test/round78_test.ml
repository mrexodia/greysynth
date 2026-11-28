module E = Libterm.Sexpr.Expr
module N = Greysynth__Normalization

let require condition message = if not condition then failwith message
let c width value = E.constant (Bitvector.of_int ~size:width value)
let v name width = E.var name width name
let candidates expression = N.peepholes (Sample_evaluator.make 1).eval expression
let has expected expression =
  List.exists (E.is_equal expected) (candidates expression)

let () =
  (* Disjoint shifted zero-extended fields become one concatenation. *)
  let hi = v "r78_hi" 8 and lo = v "r78_lo" 8 in
  let hi16 = E.unary (E.Uext 8) hi and lo16 = E.unary (E.Uext 8) lo in
  let packing = E.binary E.Or (E.binary E.Lsl hi16 (c 16 8)) lo16 in
  require (has (E.binary E.Concat hi lo) packing) "packing peephole missing";

  (* ITE cancellation, factoring, and borrow recovery. *)
  let condition = v "r78_c" 1 and mask = v "r78_m" 8
  and a = v "r78_a" 8 and b = v "r78_b" 8 in
  let cancellation = E.binary E.Xor mask
      (E.ite condition (E.binary E.Xor mask a) b) in
  require (has (E.ite condition a (E.binary E.Xor mask b)) cancellation)
    "ITE cancellation missing";
  let factoring = E.ite condition (E.binary E.Plus mask a)
      (E.binary E.Plus mask b) in
  require (has (E.binary E.Plus mask (E.ite condition a b)) factoring)
    "ITE factoring missing";
  let left = v "r78_bl" 4 and right = v "r78_br" 5 in
  let borrow = E.restrict ~lo:7 ~hi:7
      (E.binary E.Minus (E.unary (E.Uext 4) left)
         (E.unary (E.Uext 3) right)) in
  let borrow_expected = E.binary E.Ult (E.unary (E.Uext 3) left)
      (E.unary (E.Uext 2) right) in
  require (has borrow_expected borrow) "unsigned-borrow recovery missing";

  (* Sign-fill concatenation commutes with arithmetic shift. *)
  let word = v "r78_word" 8 and amount = v "r78_p" 8 in
  let sign = E.restrict ~lo:7 ~hi:7 word in
  let sign_fill = E.binary E.Concat (E.unary (E.Sext 1) sign)
      (E.binary E.Asr word amount) in
  let sign_expected = E.binary E.Asr (E.unary (E.Sext 2) word)
      (E.unary (E.Uext 2) amount) in
  require (has sign_expected sign_fill) "sign-fill shift missing";
  let bare = E.binary E.Concat sign (E.binary E.Asr word amount) in
  require (has (E.binary E.Asr (E.unary (E.Sext 1) word)
                  (E.unary (E.Uext 1) amount)) bare)
    "bare sign-fill shift missing";

  (* Funnel shifts become rotates. *)
  let doubled = E.binary E.Concat word word in
  let wide_amount = E.unary (E.Uext 8) amount in
  let funnel = E.restrict ~lo:8 ~hi:15
      (E.binary E.Lsl doubled wide_amount) in
  require (has (E.binary E.Rol word amount) funnel) "funnel rotate missing";

  (* A provably single conditional wrap becomes unsigned modulo. *)
  let modulus = c 8 200 in
  let modulo = E.ite (E.binary E.Ult word modulus) word
      (E.binary E.Minus word modulus) in
  require (has (E.binary E.Umod word modulus) modulo) "single-wrap modulo missing";
  Printf.printf "round78_test: compiler bitvector peepholes passed\n"
