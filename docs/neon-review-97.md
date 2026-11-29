# Neon Review — Round 97 (Leeky v2 Core Wave 11: Factored-Sum `xor_delta`, Symmetric Compound-Borrow/Or, Complement-Delta Linear Fold, Multi-Term `(1+K)` Ring Factoring & Polynomial `-(~X)` Unwrapping)

## Round 96 + 96B Verification Summary
- **Zero `src/proof/rewrite_proof.ml` edits** across both commits (`8958ca1` + Round 96B polish).
- **`make test`:** warning-clean build and full test suite passing (`round96_test` green).
- **`r96b-smoke`:** `62/62` proved (`0` refutations, `0` unknowns, `0.7942x`).
- **Authoritative `r96b-v2-typed64` (`208/208` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - **`typed/mba-typed-boundaries-v2`:** **`164/200` (`82.0%`, `fam-eq=76.2%`) @ `1.1142x`** (**`+22` exact over R93**, **`+128` exact / `4.55x` over R76 baseline `36/200`!**).
  - **`typed/mba-regression-v2`:** **`8/8` (`100.0%`, `1.0000x`)**.
  - **Uninspected `typed/val` (aggregate-only):** **`38/47` (`80.9%`) @ `1.1160x`** (first time `> 80%` on uninspected `typed/val` — up from `21.3%` at R76!).
  - **FIVE of 12 typed families at `100.0%`:** `typed-comparison-flag-consumers` (`24/24`), `typed-count-cast-sign-fill` (`24/24`), `typed-total-division` (`18/18`), `typed-biased-motion-windows` (`8/8`), `typed-guarded-lane-updates` (`8/8`).
- **Unseen 32-bit `r96b-v2-typed32` (`208/208` proved, `0` refutations, `0` unknowns):**
  - **`typed/mba-typed-boundaries-v2` (w32):** **`169/200` (`84.5%`, `fam-eq=77.9%`) @ `1.0951x`** (SUB-`1.10x` geomean on unseen 32-bit!! `typed-predicate-operand-routing` `22/24 = 91.7%`, `typed-decoded-boundary-placement` cut to `3.714x`).

---

## Round 97 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All 4 general, width-polymorphic, **ZERO-SMT (`linear_mba_mod2w` + `ring_mod2w`)** algebraic passes below come **strictly from `"dev"`-split misses** of `/tmp/r95-v2-core64/out.jsonl` (`core/val` remains strictly uninspected and aggregate-only), targeting **`core/mba-core-capabilities-v2 >= 330/448` (`73%+`)**, **`core/mba-oses-inspired-v2 >= 112/190` (`59%+`)**, and a new all-time record on uninspected `core/val`!

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 97.**

### 1. Factored-Sum `xor_delta` (`M * (A + B) - 2 * ((M * A) & (M * B)) -> (M * A) ^ (M * B)`) (`threshold-xor-product-triangles`: `13/39 -> ~30+/39`)
- **Exact Gaps (`dev` examples):**
  1. `threshold-xor-product-triangles/2095192b6bee889d_w64` (`52 -> 33` GT):
     `((A + B) * M) + ((-2) * ((M * A) & (M * B)))` where `M = (~x0) - x1`, `A = (~x6) ^ x5`, `B = ((~x4) | x3) ^ x2`!
     Because `(M * A) + (M * B)` was factored into `(A + B) * M` BEFORE `xor_delta`, `xor_delta` (`X + Y - 2*(X & Y) -> X ^ Y`) could no longer match `X = M * A` and `Y = M * B`!
  2. `threshold-xor-product-triangles/40e19018d3c99029_w64` (`64 -> 47` GT):
     `((-2) * ((M * A) & (M * B))) + (S * M)` where `S == A + B` up to AC reassociation!
  3. `threshold-xor-product-triangles/cd57a8ff50ac9e58_w64` (`67 -> 47` GT):
     `(S * M) - (2 * ((A * M) & (M * B)))` where `S = (x2 - (x3 ^ x4)) + (((~x4) & x3) + B)` and `A = ((x3 & x4) + x2) - x4`, so `S == A + B` via a 2-var `linear_mba_mod2w` equality `((~x4) & x3) - (x3 ^ x4) == (x3 & x4) - x4`!
- **General Fix (`src/greysynth/norm_nonlinear.ml` + `norm_probes.ml` + `normalization.ml` — ZERO SMT!):**
  - Add `factored_xor_delta_candidate cost expression` (wired into `dag_bottom_up_simplify` and `local_candidates`):
    - Match `E1 - (2 * (X & Y))` or `E1 + ((-2) * (X & Y))` (all commutations of `+` and `*`, and `-2 = 2^w - 2`).
    - When `cost (E.binary E.Xor X Y) < cost expression` AND `Rewrite.samples_agree E1 (E.binary E.Plus X Y)`:
      - First try direct `ring_mod2w` (`[ E1, X + Y ]`) + `linear_mba_mod2w` (`[ (X + Y) - 2*(X & Y), X ^ Y ]` — or `(-2)*(X & Y) + (X + Y)`).
      - Also, when `E1 = M * S` (either order) and `X, Y` share common factor `M` (`X = M * A`, `Y = M * B`, any factor order):
        - Check if `S == A + B` via `ring_mod2w` OR `linear_mba_mod2w` (recording `[ S, A + B ]` as a `linear_mba_mod2w` equality when `linear_mba_mod2w` accepts it, then `[ M * (A + B), X + Y ]` as a `ring_mod2w` equality, and `[ (X + Y) - 2*(X & Y), X ^ Y ]` as a `linear_mba_mod2w` equality — 100% ZERO SMT!).
- **Mandatory dev self-checks:** `2095192b6bee889d_w64 <= 33`, `40e19018d3c99029_w64 <= 47`, `cd57a8ff50ac9e58_w64 <= 47` (all `proved_compositional`!).

### 2. Symmetric Zero-SMT Compound-Borrow & Compound-Or (`signed_wrapping_borrow`: `9/21 -> ~18+/21`)
- **Exact Gaps (`dev` examples):**
  1. `signed_wrapping_borrow/3254e9a366b50c2a_w64` (`20 -> 15` GT) & `f06126ddf614357d_w64` (`20 -> 15` GT):
     `((x5 + x6) & x4) - (((x3 + x4) + (x5 + x6)) - C)` == `C - x3 - ((x5 + x6) | x4)`!
     Notice `(U & V) - U - V == -(U | V)` with `U = x5 + x6`, `V = x4`!
  2. `signed_wrapping_borrow/24578873f5b48535_w64` (`23 -> 14` GT):
     `(((~x0) | x1) - ((x4 | x5) + ((((~x0) | x1) - x2) & x3))) + (x3 - (x2 + x6))` == `((((~x0) | x1) - x2) | x3) - (x4 | x5) - x6`!
     Notice `-(U & V) + U + V == +(U | V)` with split `U = ((~x0) | x1) - x2` and `V = x3`!
- **General Fix (`compound_borrow_candidate` in `src/greysynth/norm_nonlinear.ml` — ZERO SMT!):**
  - Remove the `if cost expression < 20 then None` cutoff (remember `permutation64 line 3` failed in R95 ONLY because `compound_borrow` used SMT — using **ZERO SMT (`ring_mod2w` + `linear_mba_mod2w`)** keeps `permutation64` 100% zero-SMT!).
  - Handle BOTH signs on flattened additive terms `terms = flatten true expression`:
    - `+(U & V)` matched with `-U` and `-V` (including when `U` itself flattens into signed subterms all present with opposite signs in `terms`!) -> replace with `-(U | V)`!
    - `-(U & V)` matched with `+U` and `+V` (including when `U` itself flattens into signed subterms all present with matching signs in `terms`!) -> replace with `+(U | V)`!
  - Emit zero-SMT proof edges: `ring_mod2w` reordering `expression` to `remainder +/- ((U & V) - U - V)` (with `U` grouped) + 2-var `linear_mba_mod2w` `(U & V) - U - V == -(U | V)` (or `U + V - (U & V) == U | V`).
- **Mandatory dev self-checks:** `3254e9a366b50c2a_w64 <= 15`, `f06126ddf614357d_w64 <= 15`, `24578873f5b48535_w64 <= 14`, AND `permutation64 line 3` remains 100% zero-SMT!

### 3. Complement-Delta Linear Fold (`2 * (a & b) - a + (~b) -> ~(a ^ b)`) (`interacting-product-convolutions`: `15/39 -> ~25+/39`)
- **Exact Gaps (`dev` examples):**
  1. `interacting-product-convolutions/f5192e20e462ef46_w64` (`24 -> 20` GT):
     `(((x1 & x2) + x0) - (x5 - (~x6))) + (2 * (x5 & x6))` == `((x1 & x2) + x0) + (~ (x5 ^ x6))`!
  2. `interacting-product-convolutions/cdb2b615931a42d7_w64` (`32 -> 29` GT):
     `((2 * (x3 & x4)) + ((x1 & x2) + x0)) - ((x2 + x3) - (~x4))` == `((x1 & x2) + x0) - x2 + (~ (x3 ^ x4))`!
- **General Fix (`src/greysynth/norm_nonlinear.ml` — ZERO SMT!):**
  - On flattened additive sums `terms = flatten true expression`, look for `+(2 * (a & b))` (or `-((-2) * (a & b))`) paired with `-a` and `+(~b)` (or `-b` and `+(~a)`): replace the 3 terms with `+(~ (a ^ b))`!
  - Symmetrically, look for `-(2 * (a & b))` (or `+((-2) * (a & b))`) paired with `+a` and `-(~b)` (or `+b` and `-(~a)`): replace with `-(~ (a ^ b))` (or `+(a ^ b) + 1` when `-1` cancels elsewhere, saving nodes)!
  - Verify purely via `ring_mod2w` (reassociating the 3 terms together) + 2-var `linear_mba_mod2w` (`2 * (a & b) - a + (~b) == ~(a ^ b)`).
- **Mandatory dev self-checks:** `f5192e20e462ef46_w64 <= 20`, `cdb2b615931a42d7_w64 <= 29`.

### 4. Multi-Term `(1 + K)` Ring Factoring & Polynomial `-(~X)` Unwrapping (`oses-dyadic-quotient-products`: `13/39 -> ~20+/39`, `order-three-dual-readouts`: `9/18 -> ~15+/18`)
- **Exact Gaps (`dev` examples):**
  1. `oses-dyadic-quotient-products/060906593e7a5a18_w64` (`36 -> 25` GT):
     `(((1 + K) * A) + (((-x2 + x0) * K) + x0)) - x2` == `(1 + K) * (A + x0 - x2)`!
     Notice `((-x2 + x0) * K) + x0 - x2` IS `(1 + K) * (x0 - x2)` where the linear term `x0 - x2` was split into `+x0` and `-x2` across the flattened sum!
  2. `order-three-dual-readouts/4358f4f82db088e1_w64` (`645 -> 17` GT) & `bfd9247091e2118c_w64` (`674 -> 21` GT):
     Contain `(x0*x1) - (~ (P * Q))` inside a degree-3 nonlinear polynomial! Because `-(~X) == X + 1` stays behind bitwise `~`, `ring_mod2w` / `poly_mod2w` / cofactor factoring CANNOT expand or cancel the cubic polynomial!
- **General Fix (`src/greysynth/norm_nonlinear.ml` — ZERO SMT!):**
  - Extend `ring_factor_unit_candidate` (on flattened signed additive sums `terms`): when a term `K * B` appears AND all signed subterms of `B` appear with matching signs elsewhere in `terms`, group them as `(1 + K) * B`, and immediately combine with any other `(1 + K) * A` term into `(1 + K) * (A + B)` (pure `ring_mod2w`!).
  - In `poly_mod2w` / `cofactor_factor_candidate` / `dag_bottom_up_simplify` on nonlinear expressions (only when the expression contains `Mul` and a subterm `E.Binary { f = E.Minus; x = a; y = E.Unary { f = E.Not; x = b; _ }; _ }` or `E.Unary { f = E.Minus; x = E.Unary { f = E.Not; x = b; _ }; _ }` where `b` contains `Mul`!):
    - Try bridging `-(~b)` -> `b + 1` (via 1-var `linear_mba_mod2w`: `(~b, -(b + 1))`!) before running polynomial/ring simplification & cofactor factoring, accepting strictly when final simplified cost drops!
- **Mandatory dev self-checks:** `060906593e7a5a18_w64 <= 25`, `4358f4f82db088e1_w64 <= 17`, `bfd9247091e2118c_w64 <= 21`!

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Verify ALL 11 mandatory `dev` self-checks BEFORE the full 660-case benchmark (`2095192b6bee889d <= 33`, `40e19018d3c99029 <= 47`, `cd57a8ff50ac9e58 <= 47`, `3254e9a366b50c2a <= 15`, `f06126ddf614357d <= 15`, `24578873f5b48535 <= 14`, `f5192e20e462ef46 <= 20`, `cdb2b615931a42d7 <= 29`, `060906593e7a5a18 <= 25`, `4358f4f82db088e1 <= 17`, `bfd9247091e2118c <= 21`).
3. Add `test/round97_test.ml` (registered in `test/dune`) with independent `Rewrite_proof.verify` replay for all 4 passes, and run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, all tests green including `permutation64` zero-SMT).
4. Run `r97-smoke` (`62/62`, `0` refutations) and `r97-v2-core64` (`--workers 8`, `660/660` proved, **`0` refutations, `0` unknowns, `0` errors, `0` timeouts**; score -> `/tmp/r97-v2-core64-score.txt` — do NOT inspect individual `core/val` cases).
5. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage` (do NOT push; I will verify and push).
