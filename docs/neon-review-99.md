# Neon Review — Round 99 (Leeky v2 Core Wave 12: Half-Width Limb Product Recombination, Flattened `factored_xor_delta`, Split-Term Compound XOR-Delta, `-(A*B+B) -> (~A)*B` & 3-Var 2-Term Linear MBA Decomposition)

## Round 98 Verification Summary
- **Zero `src/proof/rewrite_proof.ml` edits** (single-file `+103 / -16` in `src/greysynth/norm_peepholes.ml`).
- **`make test`:** warning-clean build and full test suite passing.
- **Authoritative `typed_64` (`208/208` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - **`typed/mba-typed-boundaries-v2`:** **`175/200` (`87.5%`, `fam-eq=80.7%`) @ `1.0827x`** (**`+11` exact over R96B**, **`+139` exact / `4.86x` over R76 baseline `36/200`!**).
  - **`typed/mba-regression-v2`:** **`8/8` (`100.0%`, `1.0000x`)**.
  - **Uninspected `typed/val` (aggregate-only):** **`41/47` (`87.2%`) @ `1.1022x`** (virtually identical to `dev`'s `87.6%` — zero overfitting!).
  - **SIX of 12 typed families at `100.0%` (`1.000x`):** `typed-staggered-field-packing` (**`14/24 -> 24/24 = 100%`!**), `typed-comparison-flag-consumers` (`24/24`), `typed-count-cast-sign-fill` (`24/24`), `typed-total-division` (`18/18`), `typed-biased-motion-windows` (`8/8`), `typed-guarded-lane-updates` (`8/8`).
  - **`typed-nested-flag-arithmetic`:** geomean slashed **`2.035x -> 1.254x`** (`1/8 -> 2/8`).
- **Unseen 32-bit `typed/w32` (`208/208` proved, `0` refutations, `0` unknowns):**
  - **`typed/mba-typed-boundaries-v2` (w32):** **`176/200` (`88.0%`, `fam-eq=81.0%`) @ `1.0651x`** (**`1.0651x` geomean on unseen 32-bit!!** `typed-nested-flag-arithmetic` slashed to **`1.097x`**!).

---

## Round 99 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All 5 general, width-polymorphic passes below come **strictly from `"dev"`-split misses** of `/tmp/r97-v2-core64/out.jsonl` (`core/val` remains strictly uninspected and aggregate-only), targeting **`core/mba-core-capabilities-v2 >= 350/448` (`78%+`)**, **`core/mba-oses-inspired-v2 >= 118/190` (`62%+`)**, and **`projected_limb_products -> 39/39 (100%)`** ahead of our comprehensive **Milestone-100 Cross-Width & Held-Out Verification**!

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 99.**

### 1. Half-Width Limb Product Recombination (`lo(A) * B + lo(B) * hi(A) -> A * B`) (`projected_limb_products`: `26/39 -> 39/39 = 100%`!)
- **Exact Gaps (`dev` examples — ALL 12 remaining `dev` misses!):**
  1. `projected_limb_products/3fb5d5a933ed8936_w64` (`21 -> 14` GT) & `a0fe80facc016565_w64` (`21 -> 14` GT):
     `((uext(32) (restrict(0,31) x5<64>)) * ((~ x4<64>) | x3<64>)) + ((uext(32) ((~ (restrict(0,31) x4<64>)) | (restrict(0,31) x3<64>))) * (0xffffffff00000000<64> & x5<64>))` == `x5<64> * ((~ x4<64>) | x3<64>)`!
  2. `projected_limb_products/4568ff78fbb0aaf5_w64` (`24 -> 17` GT):
     `((uext(32) (restrict(0,31) x2<64>)) * ((~ x0<64>) ^ x1<64>)) + ((uext(32) ((~ (restrict(0,31) x0<64>)) ^ (restrict(0,31) x1<64>))) * (0xffffffff00000000<64> & x2<64>))` == `x2<64> * ((~ x0<64>) ^ x1<64>)`!
- **Mathematical Identity (width-polymorphic for ANY even width `w = 2 * half`):**
  Let `lo(X) = uext(half) (restrict(0, half-1) X)` (or `((1 << half) - 1) & X`) and `hi(X) = ((~0 << half) & X)`. Since `hi(A)` has `half = w/2` trailing zeros, `hi(A) * B == hi(A) * lo(B) (mod 2^w)`, so:
  `lo(A) * B + lo(B) * hi(A) == lo(A) * B + hi(A) * B == (lo(A) + hi(A)) * B == A * B`!
- **General Fix (`src/greysynth/norm_peepholes.ml` / `norm_nonlinear.ml`):**
  - Helper `extract_low_half half node`: recognizes `uext(half) (restrict(0, half-1) base)`, `((1 << half) - 1) & base`, AND `uext(half) body` where `body` is a bitwise combination (`Not`/`And`/`Or`/`Xor`) of `restrict(0, half-1)` slices (reconstructing `base` by lifting `restrict(0, half-1)` out of bitwise ops!).
  - Helper `extract_high_half half node`: recognizes `hi_mask & base` (both `&` orders) where `hi_mask = (~0 << half)` (or `(base >> half) << half`, `(restrict(half, w-1) base) ++ 0<half>`).
  - On `E.Binary { f = E.Plus; x = p1; y = p2; _ }` (all commutations of `+` and `*`): if `p1 = lo(A) * B` and `p2 = lo(B') * hi(A')` with `A = A'` and `B = B'` (or `Rewrite.samples_agree (E.binary E.Mul A B) expression`), emit `E.binary E.Mul A B` (verified via `Rewrite.accepts` or compositional `low_zero` + `linear_mba` + `ring_mod2w`!).
- **Mandatory dev self-checks:** `3fb5d5a933ed8936_w64 <= 14`, `a0fe80facc016565_w64 <= 14`, `4568ff78fbb0aaf5_w64 <= 17`!

### 2. Flattened-Sum `factored_xor_delta` (`threshold-xor-product-triangles`: `25/39 -> ~35+/39`)
- **Exact Gaps (`dev` examples):**
  - `threshold-xor-product-triangles/8792c9b7eff7fa84_w64` (`86 -> 33` GT) & `fd5aa9345c8e1436_w64` (`106 -> 47` GT):
    `((A * B) + ((A + B) * M)) - (2 * ((M * B) & (M * A)))` == `(A * B) + ((M * A) ^ (M * B))`!
  - `factored_xor_delta_candidate` only matched top-level 2-term `E1 - 2 * (X & Y)`, missing `Rest + E1 - 2 * (X & Y)`!
- **General Fix (`src/greysynth/norm_nonlinear.ml` — ZERO SMT!):**
  - Flatten signed additive terms `terms = flatten true expression` (up to 12 terms). For any `-(2 * (X & Y))` or `+((-2) * (X & Y))` term, search remaining positive terms for `E1` matching `X + Y` (via `ring_mod2w` or `E1 = M * S` with `X = M * A, Y = M * B` and `S == A + B` via `linear_mba_mod2w` + `ring_mod2w`), and replace `(E1, -2*(X & Y))` with `+(X ^ Y)` while preserving `Rest`!
  - Also check `cd57a8ff50ac9e58_w64` (why it was `41` in `r97-self` yet `67` in `r97-v2-core64` — ensure the `r97-v2-core64` pipeline hits `<= 47`!).
- **Mandatory dev self-checks:** `8792c9b7eff7fa84_w64 <= 33`, `fd5aa9345c8e1436_w64 <= 47`, `cd57a8ff50ac9e58_w64 <= 47`!

### 3. Split-Term Compound XOR-Delta (`2 * (U & V) - U - V -> -(U ^ V)`) (`signed_wrapping_borrow`: `13/21 -> ~18+/21`)
- **Exact Gaps (`dev` examples):**
  - `signed_wrapping_borrow/9e374bd0d9b1a2ea_w64` (`25 -> 14` GT) & `d00b12814cc238b6_w64` (`25 -> 14` GT):
    `(x6 - x3) + ((2 * ((((~x4) | x5) - x6) & x3)) - ((~x4) | x5)) + ((x0 + x1) & x2)` == `((x0 + x1) & x2) - ((((~x4) | x5) - x6) ^ x3)`!
- **General Fix (`compound_borrow_candidate` in `src/greysynth/norm_nonlinear.ml` — ZERO SMT!):**
  - On flattened additive terms `terms`, in addition to `+/- (U & V)` matched with `-/+ U, -/+ V`, ALSO match `+(2 * (U & V))` (or `-((-2) * (U & V))`) with `-U` and `-V` (including split `U = P - Q` / `P + Q`) -> `-(U ^ V)`, and symmetrically `-(2 * (U & V))` (or `+((-2) * (U & V))`) with `+U` and `+V` -> `+(U ^ V)`!
  - Prove purely via `ring_mod2w` + 2-var `linear_mba_mod2w` (`2 * (U & V) - U - V == -(U ^ V)`).
- **Mandatory dev self-checks:** `9e374bd0d9b1a2ea_w64 <= 14`, `d00b12814cc238b6_w64 <= 14`!

### 4. Complement-Unit Factoring (`-(A * B + B) -> (~A) * B`) & Subtracted Multi-Term `(1 + K)` Factoring (`oses-correlated-factor-lattices`: `27/39 -> ~33/39`, `oses-dyadic-quotient-products`: `12/39 -> ~18/39`)
- **Exact Gaps (`dev` examples):**
  1. `oses-correlated-factor-lattices/3f746833aa73f7f1_w64` (`30 -> 23` GT) & `822d657c346260e7_w64` (`30 -> 23` GT):
     `- ((S * B) + B)` == `-(S + 1) * B` == `(~S) * B`!
  2. `oses-dyadic-quotient-products/060906593e7a5a18_w64` (`33 -> 25` GT):
     `(((1 + K) * A) - ((K * x2) + x2))` == `(1 + K) * (A - x2)`!
- **General Fix (`src/greysynth/norm_nonlinear.ml` — ZERO SMT!):**
  - Add `-(A * B + B)` (and `-(B * A + B)`, `-A * B - B`) -> `(~A) * B` via 1-var `linear_mba_mod2w` (`(-(A + 1), ~A)`) + `ring_mod2w` (`-(A * B + B) == (-(A + 1)) * B`)!
  - Extend `ring_unit_multiterm_candidate` to handle BOTH added (`+ K * B + B`) AND subtracted (`- (K * B + B)` / `- K * B - B`) terms with `(1 + K) * A`, producing `(1 + K) * (A - B)` via pure `ring_mod2w`!
- **Mandatory dev self-checks:** `3f746833aa73f7f1_w64 <= 23`, `822d657c346260e7_w64 <= 23`, `060906593e7a5a18_w64 <= 25`!

### 5. Zero-SMT 3-Variable 2-Term Linear MBA Decomposer (`oses-dependent-feedback-inverse`: `23/39 -> ~30+/39`)
- **Exact Gaps (`dev` examples):**
  - `oses-dependent-feedback-inverse/1c2bd444ad005b74_w64` (`30 -> 24` GT) & `33c732207dc56d44_w64` (`30 -> 24` GT):
    Contain `(2 * ((~ x1) & (x0 & x2))) + ((x1 | x2) ^ x0)` == `(x0 ^ x1) + ((~ x1) & x2)` (saves 6 nodes: `30 -> 24` EXACT GT!)!
- **General Fix (`src/greysynth/norm_linear.ml` — ZERO SMT, `< 0.1 ms`!):**
  - In `linear_candidates` when a linear MBA subexpression has **3 variables `(a, b, c)`** and `cost expression > 6`:
    - Build the ~30 tiny 1-var & 2-var Boolean basis expressions over `(a, b, c)` (`x`, `~x`, `x&y`, `x|y`, `x^y`, `x&~y`, `~x&y`, `~(x&y)`, `~(x|y)`, `~(x^y)` for each pair) with their 8-entry truth-table vectors (`int array` of length 8).
    - Check if the expression's 8-entry vector `v` equals `u1 + u2`, `u1 - u2`, `-u1 - u2`, or `u1 + u2 +/- 1` (mod `2^w` via `Z` or exact small ints), picking the lowest-cost match strictly smaller than `cost expression`!
    - Verified purely by 3-var `linear_mba_mod2w` (ZERO SMT!).
- **Mandatory dev self-checks:** `1c2bd444ad005b74_w64 <= 24`, `33c732207dc56d44_w64 <= 24`!

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Verify ALL 13 mandatory `dev` self-checks BEFORE the full 660-case benchmark (`3fb5d5a933ed8936 <= 14`, `a0fe80facc016565 <= 14`, `4568ff78fbb0aaf5 <= 17`, `8792c9b7eff7fa84 <= 33`, `fd5aa9345c8e1436 <= 47`, `cd57a8ff50ac9e58 <= 47`, `9e374bd0d9b1a2ea <= 14`, `d00b12814cc238b6 <= 14`, `3f746833aa73f7f1 <= 23`, `822d657c346260e7 <= 23`, `060906593e7a5a18 <= 25`, `1c2bd444ad005b74 <= 24`, `33c732207dc56d44 <= 24`).
3. Add `test/round99_test.ml` (registered in `test/dune`) with independent `Rewrite_proof.verify` replay for all 5 passes, and run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, `permutation64` zero-SMT green).
4. Run `r99-smoke` (`62/62`, `0` refutations) and `r99-v2-core64` (`--workers 8`, `660/660` proved, **`0` refutations, `0` unknowns, `0` errors, `0` timeouts**; score -> `/tmp/r99-v2-core64-score.txt` — do NOT inspect individual `core/val` cases).
5. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage` (do NOT push; I will verify and push).
