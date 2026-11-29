module E = Libterm.Sexpr.Expr
module U = Greysynth_utils.Utils
module C = Greysynth__Config
module R = Greysynth__Rewrite
module N = Greysynth__Normalization
module P = Rewrite_proof
module J = Yojson.Basic.Util
let require x m = if not x then failwith m
let c w x = E.constant (Bitvector.of_int ~size:w x)
let v n w = E.var n w n
let setup original = C.reset_defaults (); C.evaluator := Sample_evaluator.make
  ~variables:(Sample_evaluator.variables_of_expr original) ~seed:0 64;
  C.g_total_timeout:=0.; C.g_has_timedout:=false; C.c_reject_non_equiv_simplifications:=true;
  R.reset ~original (); R.start_recording original
let replay o r = let cert=P.finish (Option.get !(R.journal)) r in
  require (J.member "verification" (P.verify ~timeouts:[1.;5.] ~original:o ~candidate:r cert)
    = `String "proved_compositional") "replay failed"
let simplify o = setup o; let r=N.dag_bottom_up_simplify ~smt_budget:2. o in
  require (U.size_of_expr r < U.size_of_expr o) "no reduction"; replay o r; r
let () =
  let a=v "r89_a" 64 and b=v "r89_b" 64 and x=v "r89_x" 64 in
  ignore (simplify (E.binary E.Plus (E.unary E.Minus a) b));
  ignore (simplify (E.unary E.Minus (E.binary E.Plus (c 64 1) x)));
  ignore (simplify (E.binary E.Mul (E.unary E.Minus a) (E.unary E.Minus b)));
  let masked=E.binary E.And (c 64 1)
      (E.unary (E.Uext 56) (E.restrict ~lo:0 ~hi:7 x)) in
  ignore (simplify masked);
  let fallback=E.binary E.Mul a b and selected=E.binary E.Xor a x
  and mask=v "r89_m" 64 in
  let selector=E.binary E.Xor fallback
      (E.binary E.And mask (E.binary E.Xor selected fallback)) in
  setup selector;
  let candidate=match N.bitwise_selector_candidate U.size_of_expr selector with
    | Some x->x|None->failwith "selector candidate missing" in
  require (R.accepts_compositional ~pass:"round89-selector" ~equalities:[]
    ~linear_mba_equalities:[selector,candidate] selector candidate) "selector proof failed";
  replay selector candidate;
  let key=E.binary E.Mul a x in
  let selector4=E.binary E.Xor key
      (E.binary E.Xor
         (E.binary E.And (E.unary E.Not mask) (E.binary E.Xor key selected))
         (E.binary E.And mask b)) in
  require (Option.is_some (N.bitwise_selector_candidate U.size_of_expr selector4))
    "four-variable selector candidate missing";
  let factor=E.binary E.Plus (E.binary E.Mul (E.binary E.Minus a b) x)
      (E.binary E.Minus a b) in
  setup factor;
  let factored=match N.ring_factor_unit_candidate U.size_of_expr factor with
    | Some x->x|None->failwith "factor candidate missing" in
  require (R.accepts_compositional ~pass:"round89-factor" ~equalities:[]
    ~ring_equalities:[factor,factored] factor factored) "factor proof failed";
  replay factor factored;
  let opposite=E.binary E.Plus
      (E.binary E.Mul (E.binary E.Minus a b) x)
      (E.binary E.Mul (E.binary E.Minus b a) selected) in
  require (Option.is_some (N.ring_factor_unit_candidate U.size_of_expr opposite))
    "opposite-factor pullout missing";
  Printf.printf "round89_test: cofactor, low-bit, negation and selector passed\n"
