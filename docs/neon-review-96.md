# Neon Review — Round 96 (Leeky v2 Typed Wave 7: Bit-Hack `>>s`, Narrow-Count Shift Unwrap, Full `branchless_select`, Decoded Shift-Count Assembly, Carry-Out Limb Recombination & Aligned `bitwise_concat_factoring`)

## Round 95 Verification Summary (Pushed @ `b53017f`)
- **Zero `src/proof/rewrite_proof.ml` edits** in `b53017f`.
- **`make test`:** warning-clean build and full test suite passing (`round95_test` green).
- **`r95-smoke`:** held all-time record **`0.7892x`** (`62/62` proved, `0` refutations, `0` unknowns, `38.0s`).
- **Authoritative `r95-v2-core64` (`660/660` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - **`core/mba-core-capabilities-v2`:** **`302/448` (`67.4%`, `fam-eq=64.3%`) @ `1.4404x`** (all-time record — first time over `300/448`! `+7` exact and `+3.2%` fam-eq over R94B, `+51` exact over R76).
  - **`core/mba-oses-inspired-v2`:** **`104/190` (`54.7%`, `fam-eq=49.0%`) @ `1.8991x`** (all-time record — first time `< 1.90x`! `+42` exact and `-65.7%` geomean over R76 `5.5343x`).
  - **`core/mba-regression-v2`:** **`22/22` (`100.0%`, `1.0000x`)**.
  - **ZERO `0%` core families out of all 25!** (`cyclic-controlled-exchange` `0/8 -> 1/8`, `dyadic-norm-carry` `2/8 -> 4/8 = 50%`, `crossed-radix-phase-products` `7/18 -> 8/18 = 44.4%`, `threshold-xor-product-triangles` `11/39 -> 13/39`, `oses-dyadic-quotient-products` `12/39 -> 13/39`, `displaced-nonlinear-selectors` `7/39 -> 8/39`, `core/val` held at `76/124 = 61.3%`).

---

## Round 96 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All 5 general, width-polymorphic bitvector passes below come **strictly from `"dev"`-split misses** of `/tmp/r93-v2-typed64/out.jsonl` (`typed/val` remains strictly uninspected and aggregate-only). They address **every remaining typed family** — including knocking out `typed-decoded-boundary-placement` (`0/8`), our **very last `0%` family across ALL 37 core + typed families** — targeting **`mba-typed-boundaries-v2 >= 170/200` (`85%+`)** on BOTH `typed_64` AND unseen 32-bit `typed/w32`!

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 96.**

### 1. Bit-Hack Arithmetic Right Shift (`S ^ ((S ^ X) >> k) -> X >>s k`) & Sign-Fill Concat (`typed-count-cast-sign-fill`: `dev 16/21 -> 21/21`)
- **Exact Gaps (`dev` examples):**
  1. `66758970ae460f80_w64` (`17 -> 13` GT):
     `((sext(12) (restrict(5,5) (restrict(0,5) a<13>))) ^ (((sext(12) (restrict(5,5) (restrict(0,5) a<13>))) ^ ((restrict(0,5) a<13>) ++ (restrict(6,12) a<13>))) >> (uext(10) p<3>)))`.
     Let `X = (restrict(0,5) a<13>) ++ (restrict(6,12) a<13>)` (width `w = 13`) and `msb = restrict(5,5) (restrict(0,5) a<13>)` (the MSB of `X`!). With `S = sext(w-1) msb`:
     `S ^ ((S ^ X) >> k) == X >>s k` identically for ALL widths `w` and ALL shift counts `k`!
  2. `36caff660f4f0d6f_w64` (`21 -> 19` GT):
     `(sext(48) (restrict(6,6) (restrict(0,6) a<15>))) ++ (X >>s k) == sext(48) (X >>s k)` because `msb(X >>s k) == msb(X)`.
  3. `ea2e9972d1ca2ae0_w64` (`27 -> 19` GT):
     `(sext(49) (sext(14) msb)) ^ (uext(49) (((sext(14) msb) ^ X) >> k)) == sext(49) (X >>s k)`.
- **General Fix (`src/greysynth/norm_peepholes.ml`):**
  - Helper `top_bit_of node`: returns the 1-bit MSB expression of `node` (handling `E.Concat` by recursing into its left/high child, `E.Unary { f = E.Restrict { lo; hi }; x; _ } -> E.restrict ~lo:hi ~hi x`, `E.Binary { f = E.Asr; x; _ } -> top_bit_of x`, and general fallback `E.restrict ~lo:(w-1) ~hi:(w-1) node`; also normalize nested `restrict(a,a) (restrict(lo,hi) base) -> restrict(lo+a, lo+a) base` so `msb` matches cleanly!).
  - Emit:
    - `S ^ ((S ^ X) >> k) -> X >>s k` (all XOR commutations) when `S = sext(w-1) bit` (and `Rewrite.accepts` verifies equivalence — even when `bit` is only semantically equal to `msb(X)`!).
    - `(sext(m) bit) ++ (X >>s k) -> sext(m) (X >>s k)` (and `(sext(m) bit) ++ X -> sext(m) X` whenever `bit` is the MSB of `X`!).
    - `(sext(m) (sext(w-1) bit)) ^ (uext(m) (((sext(w-1) bit) ^ X) >> k))` (all XOR commutations, plus `sext(m+w-1) bit`) -> `sext(m) (X >>s k)`.
- **Mandatory dev self-checks:** `66758970ae460f80_w64 <= 13`, `36caff660f4f0d6f_w64 <= 19`, `ea2e9972d1ca2ae0_w64 <= 19`.

### 2. Narrow-Count Widened-Shift Unwrapping (`typed-guarded-movement`: `dev 9/14 -> 14/14`)
- **Exact Gaps (`dev` examples):**
  All 5 remaining `dev` misses (`1b4cd45ecce2988c_w64` `24->23`, `4514102d5ab4b602_w64` `20->19`, `96a32304227efff3_w64` `18->17`, `dca69b337e6f6ad7_w64` `18->16`, `4d22c320eabac66e_w64` `19->16`) contain `restrict(0, w-1) ((uext(m) X) << (uext(w+m-k) p<k>))`, `restrict(0, w-1) ((uext(m) X) >> (uext(w+m-k) p<k>))`, or `restrict(0, w-1) ((sext(m) X) >>s (uext(w+m-k) p<k>))` where `2^k <= w`!
- **General Fix (`src/greysynth/norm_peepholes.ml`):**
  - On `E.Unary { f = E.Restrict { lo = 0; hi }; x = E.Binary { f = op; x = widened; y = shift; _ }; _ }` with `w = hi + 1`:
    - When `shift = E.Unary { f = E.Uext _; x = p; _ }` with `k = E.sizeof p`, `k < 30`, and `(1 lsl k) <= w` (or constant `shift < w`):
      - `op = E.Lsl` and `widened = E.Unary { f = E.Uext _ | E.Sext _; x = base; _ }` with `E.sizeof base = w` -> `E.binary E.Lsl base (E.unary (E.Uext (w - k)) p)`!
      - `op = E.Lsr` and `widened = E.Unary { f = E.Uext _; x = base; _ }` with `E.sizeof base = w` -> `E.binary E.Lsr base (E.unary (E.Uext (w - k)) p)`!
      - `op = E.Asr` and `widened = E.Unary { f = E.Sext _; x = base; _ }` with `E.sizeof base = w` -> `E.binary E.Asr base (E.unary (E.Uext (w - k)) p)`!
- **Mandatory dev self-checks:** `1b4cd45ecce2988c_w64 <= 23`, `4514102d5ab4b602_w64 <= 19`, `96a32304227efff3_w64 <= 17`, `dca69b337e6f6ad7_w64 <= 16`, `4d22c320eabac66e_w64 <= 16`.

### 3. Full-Commutation `branchless_select`, `(X ^ Y) == 0 -> X == Y`, & ITE Shift-Operand Factoring (`typed-comparison-flag-consumers`: `dev 17/19 -> 19/19`, `typed-predicate-operand-routing`: `dev 11/18 -> ~17/18`)
- **Exact Gaps (`dev` examples):**
  1. `f384b5c83251484e_w64` (`32 -> 24` GT) & `ff2bce529b7c69b5_w64` (`32 -> 24` GT):
     `((~ (sext(63) C)) & A) | ((sext(63) C) & B)` missed `branchless_select` (`norm_peepholes.ml:1964`) solely because `| E.Or ->` only checked ONE of the 8 commutative orientations (`(a & mask) | (b & ~mask)`).
  2. `49028d5154af7590_w64` (`26 -> 24` GT):
     `(((0x1<1> ++ key<2>) ^ tag<3>) == 0x0<3>)` -> `(0x1<1> ++ key<2>) == tag<3>`.
  3. `25279a7e18f5c90d_w64` (`23 -> 21` GT):
     - `cond ? (B ror k) : B` -> `B ror (cond ? k : 0)` (saves duplicating `B`!).
     - `cond ? (a >>s k) : (sext(32) (restrict(32,63) a))` -> `a >>s (cond ? k : 32)`.
- **General Fix (`src/greysynth/norm_peepholes.ml`):**
  - Check all 8 commutative orientations in `branchless_select` `| E.Or ->` and both `&` orientations in `| E.Plus ->`.
  - Add universal peepholes:
    - `(X ^ Y) == 0<w> -> X == Y` (both sides of `==`), and `(X - Y) == 0<w> -> X == Y`.
    - `~(sext(m) (c == 0<1>)) -> sext(m) c` (for 1-bit `c`).
    - `(c == 0<1>) ? A : B -> c ? B : A` (for 1-bit `c`).
    - `(~ (sext(w-1) c)) & X -> c ? 0<w> : X` and `(sext(w-1) c) & X -> c ? X : 0<w>` (both `&` orders, strictly when cost drops).
  - Add ITE shared-base shift/rotate factoring (strictly when cost drops):
    - `c ? (X op k) : X -> X op (c ? k : 0<w>)` and `c ? X : (X op k) -> X op (c ? 0<w> : k)` for `op in {Lsl, Lsr, Asr, Rol, Ror}`.
    - `c ? (X op k1) : (X op k2) -> X op (c ? k1 : k2)` (also recognizing `sext(k) (restrict(k, w-1) X)` as `X >>s k` and `uext(k) (restrict(k, w-1) X)` as `X >> k` when paired with the same base `X`!).
- **Mandatory dev self-checks:** `f384b5c83251484e_w64 <= 24`, `49028d5154af7590_w64 <= 24`, `25279a7e18f5c90d_w64 <= 21`.

### 4. High-Bit Shift/Rotate Count Assembly & Split-Half Swap-Rotate (`typed-decoded-boundary-placement`: `dev 0/8 -> ~6–8/8` — ZERO `0%` Families Across Entire Benchmark!)
- **Exact Gaps (`dev` examples):**
  1. `ec3961679b89db6d_w64` (`22 -> 17` GT):
     `(uext(59) (restrict(26,30) S)) + (0x20<64> & (~ (sext(63) (cond == 0<1>))))` -> `uext(58) (cond ++ restrict(26,30) S)`.
  2. `923a39acb8575de5_w64` (`29 -> 17` GT):
     `(uext(59) (restrict(32,36) S)) + (((restrict(37,37) S) == 0<1>) ? 0 : 0x20)` -> `uext(58) (restrict(32,37) S)`.
  3. `0be02b845a87a6c0_w64` (`32 -> 20` GT):
     `(((b == 0<1>) ? c : ((restrict(0,31) c) ++ 0<32>)) << (uext(59) low5))` -> `c << (uext(58) (b ++ low5))` (and `b ++ low5` merges to `restrict(1,6) S`!).
  4. `92202d6b4bd61058_w64` (`56 -> 17` GT):
     `(restrict(32,63) (c_swap << low5)) ++ (restrict(32,63) (c << low5))` where `c_swap = (restrict(0,31) c) ++ (restrict(32,63) c)` -> `c_swap rol low5`, and `(b == 0<1>) ? (c rol low5) : (c_swap rol low5)` -> `c rol (uext(58) (b ++ low5))` -> `c rol (uext(58) (restrict(0,5) T))`!
- **General Fix (`src/greysynth/norm_peepholes.ml`, width-polymorphic for any even/power-of-2 width `w` with `half = w / 2` and `2^k = half`):**
  - **Bit + low-slice shift-count assembly** (in `E.Plus` / `E.Or` / `E.Xor`, all commutations):
    - `(uext(w-k) low_k) + ((1 << k) & (sext(w-1) b<1>))` -> `uext(w-k-1) (b ++ low_k)` (where `flat_concat_merge` immediately merges contiguous slices `b ++ low_k`!).
    - `(uext(w-k) low_k) + (b ? (1 << k) : 0)` (and `b ? 0 : (1 << k)` with `~b`, or `(b == 0<1>) ? 0 : (1 << k)`) -> `uext(w-k-1) (b ++ low_k)`.
  - **Half-width barrel merge** (for `op in {Lsl, Lsr, Asr, Rol, Ror}`, `half = w / 2`, `low_k` width `k` with `1 lsl k = half`):
    - `(b ? half_shifted_X : X) op (uext(w-k) low_k)` -> `X op (uext(w-k-1) (b ++ low_k))` (where `half_shifted_X` is `X op half`, or `(restrict(0, half-1) X) ++ 0<half>` for `Lsl`, `0<half> ++ (restrict(half, w-1) X)` for `Lsr`, `sext(half) (restrict(half, w-1) X)` for `Asr`, `(restrict(0, half-1) X) ++ (restrict(half, w-1) X)` for `Rol`/`Ror`, plus swapped-branch `b == 0<1>`!).
    - `b ? (half_shifted_X op (uext(w-k) low_k)) : (X op (uext(w-k) low_k))` -> `X op (uext(w-k-1) (b ++ low_k))`!
  - **Split-half swap-rotate recovery** (on `E.Concat` of width `w = 2 * half`):
    - `(restrict(half, w-1) (X_swap << s)) ++ (restrict(half, w-1) (X << s))` where `X_swap = (restrict(0, half-1) X) ++ (restrict(half, w-1) X)` and `s = uext(w-k) low_k` (`2^k <= half`) -> `X_swap rol s`!
    - Symmetric `(restrict(0, half-1) (X >> s)) ++ (restrict(0, half-1) (X_swap >> s))` -> `X_swap ror s`!
- **Mandatory dev self-checks:** `ec3961679b89db6d_w64 <= 17`, `0be02b845a87a6c0_w64 <= 20`, `923a39acb8575de5_w64 <= 17`, `92202d6b4bd61058_w64 <= 17`.

### 5. General Limb Recombination (Zero-High-Limb, Mixed-Pair Concat, Carry-Strip, & 2-Limb Carry/Borrow-Out) + Aligned `bitwise_concat_factoring` (`typed-cross-limb-carry-borrow`, `typed-mixed-sort-arithmetic-projection`, `typed-nested-flag-arithmetic`, `typed-staggered-field-packing`)
- **Exact Gaps (`dev` examples):**
  1. `bf381a348e48ce88_w64` (`34 -> 19` GT, `typed-cross-limb-carry-borrow`):
     `((restrict(33,63) X) - (uext(30) ((restrict(0,32) X) <u Y<33>))) ++ ((restrict(0,32) X) - Y<33>)` -> `X - (uext(31) Y<33>)` (zero-high-limb `limb_recombination`!).
  2. `f1c200c74ab41b90_w64` (`27 -> 17` GT, `typed-mixed-sort-arithmetic-projection`):
     `((uext(w-k) A<k>) + (uext(w-k) B<k>)) - ((uext(w-1) (restrict(k, k) ((uext(1) A<k>) + (uext(1) B<k>)))) << k)` -> `uext(w-k) (A<k> + B<k>)`!
  3. `5cec35911355035e_w64` (`94 -> 48` GT) & `b3437f4eacd27c1b_w64` (`114 -> 54` GT, `typed-nested-flag-arithmetic`):
     - Mixed-pair `limb_recombination`: `((hi(X) - hi_B) - borrow) ++ ((lo(X) - lo_B) - bin)` -> `(X - (hi_B ++ lo_B)) - uext(w-1) bin` when `recombine_slice_pair` succeeds on one operand and the other is `(hi_B, lo_B)`!
     - **2-limb carry-out / borrow-out recombination** on `restrict(hi_w, hi_w) ((uext(1) hi_A) +/- (uext(1) hi_B) +/- uext(hi_w) (restrict(lo_w, lo_w) ((uext(1) lo_A) +/- (uext(1) lo_B) +/- uext(lo_w) cin)))` -> `restrict(hi_w + lo_w, hi_w + lo_w) ((uext(1) wide_A) +/- (uext(1) wide_B) +/- uext(hi_w + lo_w) cin)` (recombining `wide_A = hi_A ++ lo_A`, `wide_B = hi_B ++ lo_B` via `recombine_slice_pair` or `Concat`, working iteratively bottom-up for 2-limb AND 4-limb chains!).
  4. `46f714d95ea0c79e_w64` (`33 -> 23` GT, `typed-staggered-field-packing`):
     In `bitwise_concat_factoring` (`norm_peepholes.ml:1024`): flatten nested `Concat`s inside each branch of every `a op b` leaf before merging adjacent `restrict` slices, AND for commutative `op in {And, Or, Xor}`, greedily orient each leaf `(a, b)` vs `(b, a)` so adjacent slices of the same base merge across leaf boundaries!
- **Mandatory dev self-checks:** `bf381a348e48ce88_w64 <= 19`, `f1c200c74ab41b90_w64 <= 17`, `46f714d95ea0c79e_w64 <= 23`, `5cec35911355035e_w64 <= 48`, `b3437f4eacd27c1b_w64 <= 54`.

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Verify ALL mandatory `dev` self-checks BEFORE the full typed benchmarks (`66758970ae460f80 <= 13`, `36caff660f4f0d6f <= 19`, `ea2e9972d1ca2ae0 <= 19`, `1b4cd45ecce2988c <= 23`, `4514102d5ab4b602 <= 19`, `96a32304227efff3 <= 17`, `dca69b337e6f6ad7 <= 16`, `4d22c320eabac66e <= 16`, `f384b5c83251484e <= 24`, `49028d5154af7590 <= 24`, `25279a7e18f5c90d <= 21`, `ec3961679b89db6d <= 17`, `0be02b845a87a6c0 <= 20`, `923a39acb8575de5 <= 17`, `92202d6b4bd61058 <= 17`, `bf381a348e48ce88 <= 19`, `f1c200c74ab41b90 <= 17`, `46f714d95ea0c79e <= 23`, `5cec35911355035e <= 48`, `b3437f4eacd27c1b <= 54`).
3. Add `test/round96_test.ml` (registered in `test/dune`) with independent `Rewrite_proof.verify` replay for all 5 passes across multiple bitwidths (`32` and `64`).
4. Run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, all tests green).
5. Run `r96-smoke` (`62/62`, `0` refutations), `r96-v2-typed64` (`--workers 8`, `208/208` proved, **`0` refutations, `0` unknowns, `0` errors, `0` timeouts**; score -> `/tmp/r96-v2-typed64-score.txt`), AND unseen 32-bit `r96-v2-typed32` (`--workers 8`, `208/208` proved, `0` refutations, `0` unknowns; score -> `/tmp/r96-v2-typed32-score.txt`) — confirming **ZERO `0%` typed families** and width-polymorphic 64b/32b parity! (Do NOT inspect individual `typed/val` cases.)
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage` (do NOT push; I will verify and push).
