# Neon Review — Round 90 (Leeky v2 Typed Wave 5: Narrow Div/Rem Threshold, Branchless Overshift/Barrel, 4-Term Wrap-Extend, 3-Limb Stripping & Associative Bit-Packing)

## Round 89 + 89B Verification Summary (Pushed @ `311f63b`)
- **Zero `src/proof/rewrite_proof.ml` edits** across `299e807` and `311f63b`.
- **`make test`:** warning-clean build and full test suite passing (`round89_test` green).
- **Authoritative `r89b-v2-core64` (`660/660` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - `core/mba-core-capabilities-v2`: **`282/448` (`62.9%`, `fam-eq=56.7%`) @ `1.5185x`** (all-time record; `+7` exact over R87B `275/448`, `+31` exact over R76 baseline `251/448`; `order-three-dual-readouts` jumped `6/18 -> 10/18 = 55.6% @ 5.498x`, `masked_lane_recoloring` `19/21 = 90.5%`).
  - `core/mba-oses-inspired-v2`: **`92/190` (`48.4%`, `fam-eq=42.4%`) @ `2.1207x`** (`oses-skew-cube-product-differences` `6/18 -> 7/18 @ 2.135x`).
  - `core/mba-regression-v2`: **`22/22` (`100.0%`, `1.0000x`)**.
  - **Uninspected `core/val` (aggregate-only):** **`71/124` (`57.3%`, `124/124` strict) @ `1.6361x`** (all-time validation record; up from R76 `61/124 @ 2.5245x`).

---

## Round 90 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All 5 fixes below come **strictly from `dev`-split cases** of `r88-v2-typed64` (`typed/val` remains strictly uninspected and aggregate-only). Every transformation is a 100% general, width-polymorphic compiler/bitvector identity verified through existing `Rewrite.accepts` proof gating (Bitwuzla + independent `mba_proof` replay).

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 90.**

### 1. Lower `probe_narrow_divrem` Minimum Cost Threshold from `12` to `6` (`src/greysynth/norm_probes.ml:875`, `src/greysynth/normalization.ml:413`)
- **Root Cause (`dev` example: `typed-total-division`, `d03da4d43c0631ab_w64` `27 -> 9` GT):**
  - Round 88 fixed `saw_division` and variable-extension seeding, but BOTH narrow division subexpressions in `d03da4d43c0631ab_w64` (`width = 4` and `width = 3`) have DAG cost **`11`**, missing the `cost expression >= 12` gate in `norm_probes.ml:875` and `normalization.ml:413` by a single node!
- **General Fix:**
  - Lower the minimum cost threshold in `probe_narrow_divrem` (`norm_probes.ml:875`) and its call site (`normalization.ml:413`) from `12` to `6` (since `a / b` / `a % b` with extensions has cost `3..5`, any width `2..8` division expression with `cost >= 6` can strictly improve, and `choose` already enforces `cost candidate < cost expression` + `Rewrite.samples_agree` + `Rewrite.accepts`).
  - Verify `dev` case `d03da4d43c0631ab_w64` collapses `27 -> 9` GT!

### 2. Branchless Overshift Clamp & `Ite`/Split-Half Shift/Rotate Barrel Merge (`src/greysynth/norm_peepholes.ml`)
- **Gap (`dev` example: `typed-decoded-boundary-placement`, `ec3961679b89db6d_w64` `71 -> 17` GT, `0be02b845a87a6c0_w64` `116 -> ~28` GT):**
  1. **Branchless overshift clamp (`E.And`):**
     `(~ (sext(w - 1) (restrict(log_w, log_w) k))) & (a >> uext(w - log_w) (restrict(0, log_w - 1) k))` (and commuted `And`, and `Lsl`!) `== a >> uext(w - w_k) k` (where `w` is a power of 2, `log_w = log2(w)`, `w_k = E.sizeof k = log_w + 1`; also handle wider `k` where the mask is `~ (sext(w - 1) (restrict(log_w, w_k - 1) k != 0))` or `sext(w - 1) (restrict(log_w, w_k - 1) k == 0)`!).
  2. **`Ite` overshift clamp (`E.Ite`):**
     - `(restrict(log_w, log_w) k) ? 0<w> : (a >> uext(w - log_w) (restrict(0, log_w - 1) k))` `-> a >> uext(w - w_k) k` (and `Lsl`, and `== 0` / `== 1` with appropriate arm order).
     - `(restrict(log_w, log_w) k) ? (sext(w - 1) (restrict(w - 1, w - 1) a)) : (a >>s uext(w - log_w) (restrict(0, log_w - 1) k))` `-> a >>s uext(w - w_k) k`.
  3. **Split-half `Asr` / `Rol` / `Ror` & `Ite` half-stage barrel merge:**
     - On `E.Concat`:
       `(restrict(0, half - 1) ((sext(half - 1) (restrict(w - 1, w - 1) b) ++ restrict(half, w - 1) b) >> lo)) ++ (restrict(0, half - 1) (b >> lo))` (and `sext(half) (restrict(half, w - 1) b)` variant) `-> b >>s lo`.
     - On `E.Ite`:
       `((bit == 0) ? (b op uext(lo)) : (half_op(b) op uext(lo)))` (and `bit == 1` / direct 1-bit `bit` with swapped arms, for `op in {Lsr, Lsl, Asr, Rol, Ror}`) `-> b op uext(w - log_w) (bit ++ lo)` (simplifying `bit ++ lo` via `recombine_slice_pair` -> `restrict(0, log_w - 1) k` when contiguous!).
  - Verify on `dev` cases `ec3961679b89db6d_w64` and `0be02b845a87a6c0_w64`.

### 3. 4-Term & Factored-Correction `wrap_extend` (`src/greysynth/norm_peepholes.ml:797-900`)
- **Gap (`dev` example: `typed-mixed-sort-arithmetic-projection`, `290589baa59a21b8_w64` `28 -> 14` GT):**
  - `uext(31) A<33> + (uext(31) B<33> + (-2^33 * (uext(63) (restrict(32,32) (A + B)) + uext(63) (carry(A, B)))))` (or 4 separate additive terms: `uext A + uext B - 2^33 * uext(carry) - 2^33 * uext(sign)`) equals `sext(31) (A + B)`!
- **General Fix:**
  - Flatten up to 4 additive terms (`Plus`/`Minus`) in `wrap_extend ()`.
  - When 2 terms are `Uext ext a` and `Uext ext b` (`ext >= 1`, `sizeof a = sizeof b = w_a`) and the remaining 1 or 2 terms are scaled by `±2^(w_a)` (including a single factored term `-2^(w_a) * (uext(flag1) + uext(flag2))` or `-2^(w_a) * uext(flag1)`):
    - Offer `E.unary (E.Sext ext) (E.binary E.Plus a b)` and `E.unary (E.Uext ext) (E.binary E.Plus a b)` (and similarly `E.Minus` for signed/unsigned difference forms!), letting `Rewrite.accepts` (Bitwuzla) verify exact equivalence!
  - Verify `dev` case `290589baa59a21b8_w64` collapses `28 -> 14` GT!

### 4. Redundant 1-Bit Extension Stripping (`restrict(0, w-1)(uext(1) a ± uext(1) b)`) & Left-Associated 3-Limb `limb_recombination` (`src/greysynth/norm_peepholes.ml:629-725`)
- **Gap (`dev` examples: `typed-cross-limb-carry-borrow` `becd38d95397f36c_w64` `46 -> 14` GT, `typed-nested-flag-arithmetic` `f41d96eb50fc9f0d_w64` `93 -> 53` GT):**
  1. **Universal low-slice `uext(1)` arithmetic stripping (on `E.Unary { f = E.Restrict { lo = 0; hi }; x; _ }`):**
     - When `x` is a sum/difference of `Uext 1 a` and `Uext 1 b` (with `E.sizeof a = E.sizeof b = hi + 1`, and optional `Uext (hi + 1) bit` where `E.sizeof bit = 1`, any associativity):
       - `restrict(0, hi) ((uext(1) a) + (uext(1) b)) -> a + b`
       - `restrict(0, hi) ((uext(1) a) + (uext(1) b) + (uext(hi + 1) bit)) -> (a + b) + (uext(hi) bit)`
       - `restrict(0, hi) ((uext(1) a) - (uext(1) b)) -> a - b`
       - `restrict(0, hi) ((uext(1) a) - (uext(1) b) - (uext(hi + 1) bit)) -> (a - b) - (uext(hi) bit)` (and `a - (b + uext bit)`).
  2. **Associativity-independent N-limb `limb_recombination`:**
     - In `limb_recombination ()` (on `E.Concat`): flatten up to 4 `Concat` limbs `[l_0; l_1; ...]` (so BOTH `(hi ++ mid) ++ lo` AND `hi ++ (mid ++ lo)` are handled identically!).
     - Try recombining any adjacent pair `(high_limb, low_limb)` into a single wider slice `restrict(0, hi) (wide_a ± wide_b)` (or `wide_a ± wide_b` when full-width), and rebuild the remaining limbs around it!
  - Verify `dev` cases `becd38d95397f36c_w64` (`46 -> 14` GT) and `f41d96eb50fc9f0d_w64`!

### 5. Associative 3/4-Way `shifted_uext_packing` (`src/greysynth/norm_peepholes.ml:745-795`)
- **Gap (`dev` example: `typed-staggered-field-packing`, `c0f086b1617ad6ef_w64` `25 -> 23` GT):**
  - `(uext(56) X_8) | (B_64 | ((uext(8) A_56) << 8))` misses `shifted_uext_packing` because `B_64` separates `(uext(56) X_8)` from `((uext(8) A_56) << 8)` in the 3-way `|`.
- **General Fix:**
  - In `shifted_uext_packing ()` (for `f = E.Or | E.Xor | E.Plus`): flatten up to 4 operands of the same operator `f`, try packing any pair `(t_i, t_j)` into `A ++ B` using the existing 2-operand packer, and rebuild `f` over the packed `Concat` and the remaining operands (only when `cost` strictly drops!).
  - Verify `dev` case `c0f086b1617ad6ef_w64` collapses `25 -> 23` GT!

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Add focused multi-width unit + independent proof-replay tests in `test/round90_test.ml` (registered in `test/dune`) covering all 5 fixes.
3. Run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, all tests green).
4. Run `audit_dataset.py` on `datasets/hard_cases/regression_smoke` -> `/tmp/r90-smoke/out.jsonl` (`62/62` proved, `0` refutations, `0` unknowns).
5. Run `audit_dataset.py` (`--workers 8`) on `datasets/leeky_v2/adapted/typed_64` -> `/tmp/r90-v2-typed64/out.jsonl` + `scripts/score_leeky_v2.py` -> `/tmp/r90-v2-typed64-score.txt`:
   - **`208/208` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts.**
   - Target: **`mba-typed-boundaries-v2` >= `145/200` (`72.5%+`, up from R88 `120/200 = 60.0% @ 1.4283x`)**, `typed/mba-regression-v2` `8/8 (100%)`, and strong aggregate-only gain on uninspected `typed/val` (up from R88 `29/47 = 61.7% @ 1.3756x`).
   - Do **NOT** inspect individual `typed/val` cases.
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit (do NOT push; I will verify and push).
