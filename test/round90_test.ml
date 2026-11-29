module E = Libterm.Sexpr.Expr
module N = Greysynth__Normalization
module U = Greysynth_utils.Utils
module C = Greysynth__Config
module R = Greysynth__Rewrite
module P = Rewrite_proof
module J = Yojson.Basic.Util
let require x m = if not x then failwith m
let c w x = E.constant (Bitvector.of_int ~size:w x)
let v n w = E.var n w n
let setup original =
  C.reset_defaults (); C.evaluator := Sample_evaluator.make
    ~variables:(Sample_evaluator.variables_of_expr original) ~seed:0 64;
  C.g_total_timeout:=0.; C.g_has_timedout:=false; C.c_reject_non_equiv_simplifications:=true;
  R.reset ~original (); R.start_recording original
let replay o r = let cert=P.finish (Option.get !(R.journal)) r in
  require (J.member "verification" (P.verify ~timeouts:[1.;5.] ~original:o ~candidate:r cert)
    = `String "proved_compositional") "independent replay failed"
let () =
  let a=v "r90_a" 4 and b=v "r90_b" 4 in
  let source=E.binary E.Plus
      (E.binary E.Plus (E.binary E.Umod a b) (c 4 0)) (c 4 0) in
  setup source;
  let div=match N.probe_narrow_divrem U.size_of_expr source with
    | Some x->x|None->failwith "low-cost narrow div/rem probe missing" in
  require (R.accepts ~timeout:1. ~pass:"round90-div" source div) "div proof failed";
  replay source div;
  let x=v "r90_x" 16 and y=v "r90_y" 16 and z=v "r90_z" 16 in
  let pair=E.binary E.Or
      (E.binary E.Lsl (E.unary (E.Uext 8) (E.restrict ~lo:8 ~hi:15 x)) (c 16 8))
      (E.unary (E.Uext 8) (E.restrict ~lo:0 ~hi:7 y)) in
  ignore z;
  require (N.peepholes (Sample_evaluator.make 1).eval pair <> [])
    "packing candidate missing";
  let count=v "r90_k" 5 in
  let lo_count=E.unary (E.Uext 12) (E.restrict ~lo:0 ~hi:3 count) in
  let guard=E.unary E.Not
      (E.unary (E.Sext 15) (E.restrict ~lo:4 ~hi:4 count)) in
  let guarded=E.binary E.And guard (E.binary E.Lsr x lo_count) in
  require (List.exists (R.samples_agree guarded)
      (N.peepholes (Sample_evaluator.make 1).eval guarded))
    "branchless clamp candidate missing";
  let clamp=E.ite (E.restrict ~lo:4 ~hi:4 count) (c 16 0)
      (E.binary E.Lsl x lo_count) in
  require (List.exists (R.samples_agree clamp)
      (N.peepholes (Sample_evaluator.make 1).eval clamp))
    "ITE clamp candidate missing";
  let a8=v "r90_a8" 8 and b8=v "r90_b8" 8 in
  let sum=E.binary E.Plus a8 b8 in
  let carry=E.binary E.Ult sum a8 in
  let correction=E.binary E.Mul (c 16 65280) (E.unary (E.Uext 15) carry) in
  let wrapped=E.binary E.Plus (E.unary (E.Uext 8) a8)
      (E.binary E.Plus (E.unary (E.Uext 8) b8) correction) in
  require (List.exists (R.samples_agree wrapped)
      (N.peepholes (Sample_evaluator.make 1).eval wrapped))
    "four-term wrap candidate missing";
  let bit=v "r90_bit" 1 in
  let extended=E.restrict ~lo:0 ~hi:7
      (E.binary E.Plus
         (E.binary E.Plus (E.unary (E.Uext 1) a8) (E.unary (E.Uext 1) b8))
         (E.unary (E.Uext 8) bit)) in
  require (List.exists (R.samples_agree extended)
      (N.peepholes (Sample_evaluator.make 1).eval extended))
    "redundant extension candidate missing";
  Printf.printf "round90_test: division, clamps, wrap, limbs and packing passed\n"
