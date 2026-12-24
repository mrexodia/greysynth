module E = Libterm.Sexpr.Expr
module U = Greysynth_utils.Utils
module C = Greysynth__Config
module R = Greysynth__Rewrite
module P = Rewrite_proof
module J = Yojson.Basic.Util
module N = Greysynth__Normalization

let req x m = if not x then failwith m
let v n w = E.var n w n
let cst w z = E.constant (Bitvector.create z w)
let c w n = cst w (Z.of_int n)

let setup original =
  C.reset_defaults ();
  C.evaluator :=
    Sample_evaluator.make
      ~variables:(Sample_evaluator.variables_of_expr original)
      ~seed:114 128;
  C.g_total_timeout := 0.;
  C.g_has_timedout := false;
  C.c_reject_non_equiv_simplifications := true;
  R.reset ~original ();
  R.start_recording original

let verify_zero_smt ?(ring_equalities = []) ?(poly_equalities = [])
    ?(linear_mba_equalities = []) ?(semilinear_mba_equalities = [])
    label original candidate =
  setup original;
  req
    (R.accepts_compositional ~pass:label ~equalities:[]
       ~ring_equalities ~poly_equalities ~linear_mba_equalities
       ~semilinear_mba_equalities original candidate)
    ("producer rejected: " ^ label);
  let cert = P.finish (Option.get !(R.journal)) candidate in
  let report = P.verify ~timeouts:[ 1.; 5. ] ~original ~candidate cert in
  req (J.member "verification" report = `String "proved_compositional")
    ("replay failed: " ^ label);
  req (J.member "direct_proofs" report = `Int 0)
    ("expected zero SMT direct_proofs: " ^ label)

let () =
  List.iter
    (fun width ->
      let x = v "r114_x" width and y = v "r114_y" width in
      (* 1. Rank-1 bilinear factoring: unit c11, odd non-unit c11, and negative *)
      let bil_unit =
        E.binary E.Plus
          (E.binary E.Plus (c width 143) (E.binary E.Mul (c width 13) x))
          (E.binary E.Mul (E.binary E.Plus (c width 11) x) y)
      in
      let cand_unit =
        match N.ring_bilinear_factor_candidate U.size_of_expr bil_unit with
        | Some cand -> cand
        | None -> failwith "bilinear unit failed"
      in
      req (U.size_of_expr cand_unit < U.size_of_expr bil_unit) "bilinear unit cost";
      verify_zero_smt ~ring_equalities:[ bil_unit, cand_unit ] "r114-bil-unit"
        bil_unit cand_unit;

      let bil_odd =
        E.binary E.Plus
          (E.binary E.Plus (c width 35) (E.binary E.Mul (c width 21) x))
          (E.binary E.Mul
             (E.binary E.Plus (c width 5) (E.binary E.Mul (c width 3) x)) y)
      in
      let cand_odd =
        match N.ring_bilinear_factor_candidate U.size_of_expr bil_odd with
        | Some cand -> cand
        | None -> failwith "bilinear odd failed"
      in
      req (U.size_of_expr cand_odd < U.size_of_expr bil_odd) "bilinear odd cost";
      verify_zero_smt ~ring_equalities:[ bil_odd, cand_odd ] "r114-bil-odd"
        bil_odd cand_odd;

      let bil_non_rank1 =
        E.binary E.Plus
          (E.binary E.Plus (c width 144) (E.binary E.Mul (c width 13) x))
          (E.binary E.Mul (E.binary E.Plus (c width 11) x) y)
      in
      req (Option.is_none (N.ring_bilinear_factor_candidate U.size_of_expr bil_non_rank1))
        "bilinear negative must return None";

      (* 2. Ring-bridged bitwise linear MBA: P & (-P - 1) -> 0 *)
      let p_expr = E.binary E.Mul (E.binary E.Plus x (c width 3)) x in
      let neg_m1_p =
        E.binary E.Minus
          (E.binary E.Minus (E.unary E.Minus (c width 1))
             (E.binary E.Mul (c width 3) x))
          (E.binary E.Mul x x)
      in
      let conj_zero = E.binary E.And p_expr neg_m1_p in
      let cand_z, ring_z, lin_z =
        match N.ring_bridged_bitwise_linear_candidate U.size_of_expr conj_zero with
        | Some res -> res
        | None -> failwith "ring-bridged P & (-P-1) failed"
      in
      req (U.size_of_expr cand_z = 1) "P & (-P-1) should simplify to 0";
      verify_zero_smt ~ring_equalities:ring_z ~linear_mba_equalities:lin_z
        "r114-bridged-zero" conj_zero cand_z;

      (* 3. Ring-bridged with ring-embedded ~t inside (~t) + P(t) == ~B *)
      let t = E.binary E.And x y in
      let t2 = E.binary E.Mul t t in
      let t3 = E.binary E.Mul t2 t in
      let a_poly = E.binary E.Plus t (E.binary E.Mul (c width 5) t2) in
      let b_poly = E.binary E.Plus a_poly (E.binary E.Mul (c width 8) t3) in
      let not_b_ring =
        E.binary E.Plus (E.unary E.Not t)
          (E.binary E.Minus
             (E.unary E.Minus (E.binary E.Mul (c width 5) t2))
             (E.binary E.Mul (c width 8) t3))
      in
      let sub_mba =
        E.binary E.Minus
          (E.binary E.And (E.unary E.Not a_poly) b_poly)
          (E.binary E.And not_b_ring a_poly)
      in
      let cand_sub, ring_sub, lin_sub =
        match N.ring_bridged_bitwise_linear_candidate U.size_of_expr sub_mba with
        | Some res -> res
        | None -> failwith "ring-bridged embedded-not sub failed"
      in
      req (U.size_of_expr cand_sub < U.size_of_expr sub_mba) "bridged sub cost";
      verify_zero_smt ~ring_equalities:ring_sub ~linear_mba_equalities:lin_sub
        "r114-bridged-embedded-not" sub_mba cand_sub;

      (* 4. Ring-bridged distinct polynomial forms: (P1 & y) - (P2 & y) -> 0 *)
      let p1 = E.binary E.Mul (E.binary E.Plus x (c width 1)) (E.binary E.Plus x (c width 2)) in
      let p2 =
        E.binary E.Plus (E.binary E.Mul x x)
          (E.binary E.Plus (E.binary E.Mul (c width 3) x) (c width 2))
      in
      let eq_diff = E.binary E.Minus (E.binary E.And p1 y) (E.binary E.And p2 y) in
      let cand_eq, ring_eq, lin_eq =
        match N.ring_bridged_bitwise_linear_candidate U.size_of_expr eq_diff with
        | Some res -> res
        | None -> failwith "ring-bridged equal forms failed"
      in
      req (U.size_of_expr cand_eq = 1) "(P1 & y) - (P2 & y) should simplify to 0";
      verify_zero_smt ~ring_equalities:ring_eq ~linear_mba_equalities:lin_eq
        "r114-bridged-eq" eq_diff cand_eq;

      (* 4b. Ring-bridged + complementary constant collapse:
             (u & ~c0) - ((-u - 1) & c0) -> u - c0 -> x*x *)
      let mask_full = Z.pred (Z.shift_left Z.one width) in
      let c0_val = Z.of_int 0x1357 in
      let not_c0_val = Z.logxor mask_full c0_val in
      let u_poly = E.binary E.Plus (cst width c0_val) (E.binary E.Mul x x) in
      let not_u_ring =
        E.binary E.Minus (cst width not_c0_val) (E.binary E.Mul x x)
      in
      let semi_mask_sub =
        E.binary E.Minus
          (E.binary E.And u_poly (cst width not_c0_val))
          (E.binary E.And not_u_ring (cst width c0_val))
      in
      let cand_sm, ring_sm, lin_sm =
        match N.ring_bridged_bitwise_linear_candidate U.size_of_expr semi_mask_sub with
        | Some res -> res
        | None -> failwith "ring-bridged complementary constant sub failed"
      in
      req (U.size_of_expr cand_sm <= 3) "(u & ~c0) - ((-u-1) & c0) should collapse to x*x";
      verify_zero_smt ~ring_equalities:ring_sm ~linear_mba_equalities:lin_sm
        "r114-bridged-complementary-const" semi_mask_sub cand_sm;

      (* 5. Low-degree 2-adic modular polynomial reduction (deg 2 and deg 5) *)
      let pow_m1 = cst width (Z.shift_left Z.one (width - 1)) in
      let deg2_null =
        E.binary E.Plus x
          (E.binary E.Mul pow_m1 (E.binary E.Minus (E.binary E.Mul x x) x))
      in
      let cand_d2, eq_d2, poly_d2 =
        match N.reduce_modular_polynomial U.size_of_expr deg2_null with
        | Some res -> res
        | None -> failwith "deg2 modular poly failed"
      in
      req (eq_d2 = [] && E.is_equal cand_d2 x) "deg2 modular poly should reduce to x";
      verify_zero_smt ~poly_equalities:poly_d2 "r114-poly-deg2" deg2_null cand_d2;

      let pow_m3 = cst width (Z.shift_left Z.one (width - 3)) in
      let x2 = E.binary E.Mul x x in
      let deg5_null =
        E.binary E.Mul
          (E.binary E.Plus (c width 1)
             (E.binary E.Mul
                (E.binary E.Mul pow_m3 (E.binary E.Minus (c width 1) x2))
                x2))
          x
      in
      let cand_d5, eq_d5, poly_d5 =
        match N.reduce_modular_polynomial U.size_of_expr deg5_null with
        | Some res -> res
        | None -> failwith "deg5 modular poly failed"
      in
      req (eq_d5 = [] && E.is_equal cand_d5 x) "deg5 modular poly should reduce to x";
      verify_zero_smt ~poly_equalities:poly_d5 "r114-poly-deg5" deg5_null cand_d5;

      let pow_m2 = cst width (Z.shift_left Z.one (width - 2)) in
      let non_null =
        E.binary E.Plus x
          (E.binary E.Mul pow_m2 (E.binary E.Minus (E.binary E.Mul x x) x))
      in
      req (Option.is_none (N.reduce_modular_polynomial U.size_of_expr non_null))
        "non-null deg2 polynomial must not reduce")
    [ 16; 32; 64 ];
  Printf.printf "round114_test: bilinear factor, ring-bridged bitwise MBA, and low-degree poly_mod2w passed\n"
