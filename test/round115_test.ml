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
      ~seed:115 128;
  C.g_total_timeout := 0.;
  C.g_has_timedout := false;
  C.c_reject_non_equiv_simplifications := true;
  R.reset ~original ();
  R.start_recording original

let verify_proof ?(require_zero_smt = false) ?(equalities = [])
    ?(ring_equalities = []) ?(linear_mba_equalities = [])
    label original candidate =
  setup original;
  req
    (R.accepts_compositional ~timeout:1.0 ~pass:label ~equalities
       ~ring_equalities ~linear_mba_equalities original candidate)
    ("producer rejected: " ^ label);
  let cert = P.finish (Option.get !(R.journal)) candidate in
  let report = P.verify ~timeouts:[ 1.; 5. ] ~original ~candidate cert in
  req (J.member "verification" report = `String "proved_compositional")
    ("replay failed: " ^ label);
  if require_zero_smt then
    req (J.member "direct_proofs" report = `Int 0 && J.member "abstract_proofs" report = `Int 0)
      ("expected zero SMT: " ^ label)

let () =
  List.iter
    (fun width ->
      let x = v "r115_x" width and y = v "r115_y" width and z = v "r115_z" width in
      let s = v "r115_s" width in
      let full_mask = Z.pred (Z.shift_left Z.one width) in

      (* 1. Arbitrary non-half limb product (k = 3*w/4 > w/2) *)
      let k_hi = (3 * width) / 4 in
      let lo_mask = Z.pred (Z.shift_left Z.one k_hi) in
      let hi_mask = Z.logxor full_mask lo_mask in
      let lo_x = E.unary (E.Uext (width - k_hi)) (E.restrict ~lo:0 ~hi:(k_hi - 1) x) in
      let lo_y = E.unary (E.Uext (width - k_hi)) (E.restrict ~lo:0 ~hi:(k_hi - 1) y) in
      let hi_x = E.binary E.And (cst width hi_mask) x in
      let limb_expr =
        E.binary E.Plus (E.binary E.Mul lo_x y) (E.binary E.Mul lo_y hi_x)
      in
      let lc, ls, ll, lr =
        match N.limb_product_candidate_decomposed U.size_of_expr limb_expr with
        | Some res -> res
        | None -> failwith "nonhalf limb_product_candidate_decomposed failed"
      in
      req (E.is_equal lc (E.binary E.Mul x y) || E.is_equal lc (E.binary E.Mul y x))
        "nonhalf limb product should yield x*y";
      verify_proof ~equalities:ls ~linear_mba_equalities:ll ~ring_equalities:lr
        "r115-nonhalf-limb" limb_expr lc;

      (* 2. Zero-multiplier nilpotent product with ring-distributed XOR delta *)
      let k1 = width / 2 - 1 and k2 = width - (width / 2 - 1) in
      let p1 = E.binary E.Mul (cst width (Z.shift_left Z.one k1)) z in
      let p2 = E.binary E.Mul (cst width (Z.shift_left Z.one k2)) (E.binary E.Xor x z) in
      let sum_xy = E.binary E.Plus x y in
      let dist_da =
        E.binary E.Plus (E.binary E.Mul (cst width full_mask) y)
          (E.binary E.Plus (E.binary E.Mul (cst width full_mask) x)
             (E.binary E.Xor sum_xy p1))
      in
      let dist_db =
        E.binary E.Plus (E.binary E.Mul (cst width full_mask) z)
          (E.binary E.Xor z p2)
      in
      let nilp_expr = E.binary E.Mul dist_da dist_db in
      let nc, ns, nl, nr =
        match N.low_zero_algebra_candidate_decomposed U.size_of_expr nilp_expr with
        | Some res -> res
        | None -> failwith "distributed xor-delta nilpotent failed"
      in
      req (U.size_of_expr nc = 1) "nilpotent should collapse to 0";
      verify_proof ~equalities:ns ~linear_mba_equalities:nl ~ring_equalities:nr
        "r115-nilpotent-dist-delta" nilp_expr nc;

      (* 3. High-mask ideal cancel with (~a)-b inside commuted Mul + nested 2^k*A*B *)
      let kh = width / 2 in
      let m_hi = Z.logand (Z.shift_left full_mask kh) full_mask in
      let m1 =
        E.binary E.Mul
          (E.binary E.Or (E.binary E.Minus (E.unary E.Not x) y) x)
          (E.binary E.Or z (E.binary E.Mul x y))
      in
      let m2 =
        E.binary E.Mul
          (E.binary E.Or (E.binary E.Mul x y) z)
          (E.binary E.Or (E.unary E.Not (E.binary E.Plus y x)) x)
      in
      let ideal =
        E.binary E.Mul
          (E.binary E.Mul (cst width (Z.shift_left Z.one kh)) (E.binary E.Plus x z))
          (E.binary E.Xor y z)
      in
      let hm_expr =
        E.binary E.Minus
          (E.binary E.And (cst width m_hi) m1)
          (E.binary E.And (cst width m_hi) (E.binary E.Plus ideal m2))
      in
      let hc, hs, hl, hr =
        match N.high_mask_ideal_cancel_candidate U.size_of_expr hm_expr with
        | Some res -> res
        | None -> failwith "high_mask_ideal_cancel_candidate failed"
      in
      req (U.size_of_expr hc < U.size_of_expr hm_expr) "high mask cancel cost";
      verify_proof ~equalities:hs ~linear_mba_equalities:hl ~ring_equalities:hr
        "r115-high-mask-cancel" hm_expr hc;

      (* 4. Bitwise mux factoring (zero SMT!) *)
      let p_branch = E.binary E.Xor x (E.binary E.Plus y z) in
      let q_branch = E.binary E.Xor (E.binary E.Mul y z) x in
      let mux_expr =
        E.binary E.Or
          (E.binary E.And (E.unary E.Not s) p_branch)
          (E.binary E.And s q_branch)
      in
      let mc =
        match N.bitwise_mux_factor_candidate U.size_of_expr mux_expr with
        | Some res -> res
        | None -> failwith "bitwise_mux_factor_candidate failed"
      in
      req (U.size_of_expr mc < U.size_of_expr mux_expr) "mux factor cost";
      verify_proof ~require_zero_smt:true ~linear_mba_equalities:[ mux_expr, mc ]
        "r115-mux-factor" mux_expr mc;

      (* 5. Deep opaque ring polynomial: recursive bitwise canonicalization & Lsl->Mul *)
      let h1 = E.binary E.And (E.binary E.Plus x y) (E.unary E.Not (E.binary E.Xor z s)) in
      let h2 = E.binary E.And (E.binary E.Xor (E.unary E.Not s) z) (E.binary E.Plus y x) in
      let div_diff =
        E.binary E.Minus
          (E.binary E.Mul (E.binary E.Plus h1 z) (E.binary E.Plus h1 z))
          (E.binary E.Plus (E.binary E.Mul z z)
             (E.binary E.Mul h2 (E.binary E.Plus h2 (E.binary E.Mul (c width 2) z))))
      in
      let dc, dl, dr =
        match N.deep_opaque_ring_polynomial_candidate U.size_of_expr div_diff with
        | Some res -> res
        | None -> failwith "deep_opaque_ring_polynomial recursive bw failed"
      in
      req (U.size_of_expr dc = 1) "deep opaque recursive bw diff should cancel to 0";
      verify_proof ~require_zero_smt:true ~linear_mba_equalities:dl ~ring_equalities:dr
        "r115-deep-opaque-bw" div_diff dc;

      let sh = width / 3 in
      let lsl_poly =
        E.binary E.Minus
          (E.binary E.Lsl (E.binary E.Mul (E.binary E.Plus (c width 3) x) x) (c width sh))
          (E.binary E.Plus
             (E.binary E.Mul (cst width (Z.shift_left (Z.of_int 3) sh)) x)
             (E.binary E.Mul (cst width (Z.shift_left Z.one sh)) (E.binary E.Mul x x)))
      in
      let sc, sl, sr =
        match N.ring_not_bridge_candidate U.size_of_expr lsl_poly with
        | Some res -> res
        | None -> failwith "ring_not_bridge Lsl->Mul failed"
      in
      req (U.size_of_expr sc = 1) "Lsl->Mul ring polynomial should cancel to 0";
      verify_proof ~require_zero_smt:true ~linear_mba_equalities:sl ~ring_equalities:sr
        "r115-ring-lsl-bridge" lsl_poly sc)
    [ 16; 32; 64 ];
  Printf.printf "round115_test: nonhalf limb, zero-mul low-zero, high-mask, mux-factor, and deep-opaque bw/lsl passed\n"
