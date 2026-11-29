module E = Libterm.Sexpr.Expr
module U = Greysynth_utils.Utils
module C = Greysynth__Config
module R = Greysynth__Rewrite
module N = Greysynth__Normalization
module P = Rewrite_proof
module J = Yojson.Basic.Util

let require x m = if not x then failwith m
let c w v = E.constant (Bitvector.of_int ~size:w v)
let v n w = E.var n w n
let setup original =
  C.reset_defaults (); C.evaluator := Sample_evaluator.make
    ~variables:(Sample_evaluator.variables_of_expr original) ~seed:0 64;
  C.g_total_timeout := 0.; C.g_has_timedout := false;
  C.c_reject_non_equiv_simplifications := true; R.reset ~original ();
  R.start_recording original
let replay original candidate =
  let cert = P.finish (Option.get !(R.journal)) candidate in
  require (J.member "verification" (P.verify ~timeouts:[1.;5.] ~original
    ~candidate cert) = `String "proved_compositional") "replay failed"
let simplify source = setup source; let result = N.dag_bottom_up_simplify
    ~smt_budget:2.0 source in require (U.size_of_expr result < U.size_of_expr source)
    "peephole made no progress"; replay source result; result

let () =
  let x = v "r88_x" 32 in
  let flat = E.binary E.Concat (E.restrict ~lo:16 ~hi:31 x)
      (E.binary E.Concat (E.restrict ~lo:8 ~hi:15 x)
         (E.restrict ~lo:0 ~hi:7 x)) in
  ignore (simplify flat);
  let cond = v "r88_c" 1 and a = v "r88_a" 32 and b = v "r88_b" 32
  and m = v "r88_m" 32 in
  let fallback = E.binary E.Xor b m in
  let blend = E.binary E.Xor fallback
      (E.binary E.And (E.binary E.Xor m (E.binary E.Xor a b))
         (E.unary (E.Sext 31) cond)) in
  ignore (simplify blend);
  let count = v "r88_k" 32 in
  let asr_stage = E.binary E.Asr
      (E.ite (E.binary E.Eq (E.restrict ~lo:4 ~hi:4 count) (c 1 0)) x
         (E.unary (E.Sext 16) (E.restrict ~lo:16 ~hi:31 x)))
      (E.unary (E.Uext 28) (E.restrict ~lo:0 ~hi:3 count)) in
  ignore (simplify asr_stage);
  let da = v "r88_da" 4 and db = v "r88_db" 4 in
  let wide_div = E.restrict ~lo:0 ~hi:3
      (E.binary E.Umod (E.unary (E.Uext 1) da) (E.unary (E.Uext 1) db)) in
  let inflated = List.fold_left
      (fun value _ -> E.binary E.Plus value (c 4 0)) wide_div
      (List.init 8 Fun.id) in
  require (Option.is_some (N.probe_narrow_divrem U.size_of_expr inflated))
    "width-crossing div/rem probe missing";
  Printf.printf "round88_test: typed wave-4 peepholes passed\n"
