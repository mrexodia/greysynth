# Neon Review — Round 95 (Leeky v2 Core Wave 10: Flattened-XOR Bitwise Selector & Mask Conjunction, `~A` Complement-Factor Pullout, 1-Bit Square Idempotence & Zero `0%` Core Families)

## Round 94B Verification Summary (Pushed @ `c953547`)
- **Zero `src/proof/rewrite_proof.ml` edits** in `c953547`.
- **`make test`:** warning-clean build and full test suite passing (`round94_test` green).
- **`r94b-smoke`:** **all-time record `0.7892x`** (`62/62` proved, `0` refutations — first time ever below `0.79x`!).
- **Authoritative `r94b-v2-core64` (`660/660` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - `core/mba-core-capabilities-v2`: **`295/448` (`65.8%`, `fam-eq=61.1%`) @ `1.4568x`** (all-time record; `+12` exact over R91B, `+44` exact over R76 baseline; `masked_payload_splicing` `37/39 = 94.9%`, `projected_limb_products` `26/39 = 66.7%`, `crossed-radix-phase-products` `7/18 @ 8.689x`, `dyadic-norm-carry` `2/8 @ 4.108x`).
  - `core/mba-oses-inspired-v2`: **`102/190` (`53.7%`, `fam-eq=48.3%`) @ `1.9421x`** (all-time record; `+8` exact over R91B, `+40` exact and `-64.9%` geomean over R76 `5.5343x`; `oses-dyadic-quotient-products` doubled `6/39 -> 12/39`, `oses-skew-cube-product-differences` `9/18 = 50.0% @ 1.466x`).
  - `core/mba-regression-v2`: **`22/22` (`100.0%`, `1.0000x`)**.
  - **Uninspected `core/val` (aggregate-only):** **`76/124` (`61.3%`, `124/124` strict) @ `1.5944x`** (all-time record — first time `> 61%` and `< 1.60x`!).

---

## Round 95 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All 4 general, width-polymorphic algebraic passes below come **strictly from `dev`-split cases** of `r94b-v2-core64` (`core/val` remains strictly uninspected and aggregate-only), aiming to eliminate the **very last `0%` core family** (`cyclic-controlled-exchange`, leaving **0 of 25 core families at 0%!**) and push `mba-core-capabilities-v2` past **`310/448` (`69%+`)** and `mba-oses-inspired-v2` past **`55%+`**.

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 95.**

### 1. Flattened-XOR `bitwise_selector_candidate` & Mask-Conjunction Association (`displaced-nonlinear-selectors`: `7/39 -> ~20+/39`, `cyclic-controlled-exchange`: `0/8 -> ~4–8/8`)
- **Exact Gaps (`dev` examples):**
  1. `displaced-nonlinear-selectors/3f1080cdfdff1246_w64` (`31 -> 27` GT):
     `B ^ (m & (A1 ^ (A2 ^ B)))` missed `bitwise_selector_candidate` (`norm_nonlinear.ml:889`) because `xor_other` only checked immediate 2-leaf `Xor(x, y)` instead of flattening XOR leaves!
  2. `cyclic-controlled-exchange/86fb6b8253033231_w64` (`51 -> 35` GT):
     `(M1 & P) ^ (M2 & ((Q ^ (M1 & P)) ^ R))` has the exact same flattened-XOR shape `T ^ (M2 & (X ^ T))` with `T = M1 & P` and `X = Q ^ R`!
     Rewriting `T ^ (M2 & (X ^ T)) -> ((~M2) & T) ^ (M2 & X)` AND associating `((~M2) & (M1 & P)) -> ((M1 & (~M2)) & P)` allows `linear_candidates` to immediately collapse `M1 & (~M2)` (`((x1|x3)^(x1&x4)) & (~((x1|x4)^(x3&x4)))`) to `x3 & (~x1)` (shrinking `86fb6b8253033231_w64` straight from `51 -> 35` GT)!
- **General Fix (`bitwise_selector_candidate` in `src/greysynth/norm_nonlinear.ml` — ZERO SMT, `linear_mba_mod2w` ONLY!):**
  - Flatten XOR leaves (up to 6 leaves) inside `M & inner_xor` (and inside `fallback` up to 4 leaves) when matching `fallback ^ (M & inner_xor)`:
    - If `fallback` (or a sub-XOR `T` of `fallback`) appears among the flattened leaves of `inner_xor`, let `A = xor(remaining_leaves of inner_xor)`:
      1. Offer `(M & A) | ((~M) & fallback)` (strictly when cost drops — handles `3f1080cdfdff1246_w64` `31 -> 27`!).
      2. When `fallback` is `M1 & P` (or `P & M1`), ALSO try associating `((~M) & (M1 & P))` into `((M1 & (~M)) & P)`, running `linear_candidates ~max_atoms:5 cost (M1 & (~M))` to see if `M1 & (~M)` simplifies to a smaller mask `M1'`, and if so offer `(M1' & P) ^ (M & A)` (recording `((~M) & M1, M1')` and the selector rewrite as `linear_mba_mod2w` equalities — ZERO SMT!).
  - **Mandatory dev self-check:** `displaced-nonlinear-selectors/3f1080cdfdff1246_w64 <= 27` (GT `27`) AND `cyclic-controlled-exchange/86fb6b8253033231_w64 <= 35` (GT `35`), both `proved_compositional`!

### 2. Complement-Factor Pullout (`(~A) * B + (A * C + C) -> (A + 1) * (C - B)`) & Generalized `-(1 + X + Y) -> (~X) - Y` (`threshold-xor-product-triangles`: `11/39 -> ~25+/39`)
- **Exact Gaps (`dev` examples):**
  1. `threshold-xor-product-triangles/002c4b4c5c79a23b_w64` (`48 -> 41` GT):
     `((~ A) * B) + ((A * C) + C)` where `A = (2 | x6) ^ x4`, `B = (1 ^ x2) * x1`, `C = x0`.
     Since `~A == -(A + 1)` and `(A * C) + C == (A + 1) * C`, `((~ A) * B) + ((A + 1) * C) == (A + 1) * (C - B)`!
  2. `threshold-xor-product-triangles/e332c21f01329cb4_w64` (`51 -> 39` GT):
     `- (((1 + x3) * (x1 & x2) + (x0 * x3)) + (((x1 & x2) + x0) * x5 + x0))` factors to `- (((1 + x3) + x5) * ((x1 & x2) + x0))`, and `-(1 + x3 + x5) == (~x5) - x3` -> `((~x5) - x3) * ((x1 & x2) + x0)`!
- **General Fix (ZERO SMT — `linear_mba_mod2w` + `ring_mod2w`!):**
  - In `ring_factor_unit_candidate` (or a sibling `ring_complement_factor_candidate` in `src/greysynth/norm_nonlinear.ml` wired into `dag_bottom_up_simplify` + `local_candidates`):
    - Recognize `~A` as the negated complement of `A + 1` (emitting `(~A, -(A + 1))` as a 1-var `linear_mba_mod2w` equality!):
      - `((~A) * B) + ((A + 1) * C) -> (A + 1) * (C - B)` (all commutations and `A * C + C` unfactored form!).
      - `((~A) * B) - ((A + 1) * C) -> (~A) * (B + C)`.
  - In `unary_neg_cleanup_candidate`: also recognize `-( (1 + X) + Y )` / `-( 1 + (X + Y) )` -> `(~X) - Y` (or `(~Y) - X`, saving 2 nodes via `linear_mba_mod2w`!).
  - **Mandatory dev self-check:** `threshold-xor-product-triangles/002c4b4c5c79a23b_w64 <= 41` (GT `41`) and `e332c21f01329cb4_w64 <= 39` (GT `39`), both `proved_compositional`!

### 3. 1-Bit Multiplication Idempotence (`x<1> * x<1> -> x<1>`) & Narrow-Width Low-Bit Probe (`dyadic-norm-carry`: `2/8 -> ~6–8/8`)
- **Exact Gaps (`dev` examples):**
  1. `dyadic-norm-carry/cdf411b8922d427d_w64` (`35 -> 29` GT):
     Contains `uext(63) (S<1> * S<1>)`! For ANY 1-bit expression `S` (`E.sizeof S = 1`), `S * S == S` identically!
  2. `dyadic-norm-carry/24f526073d3f0f46_w64` (`27 -> 23` GT):
     Contains `uext(61) (((uext(2) (restrict(0,0) x1)) + (uext(2) (restrict(0,0) x2))) - (0x2<3> * (restrict(0,2) x1) * (restrict(0,2) x1) * (restrict(0,2) x2) * (restrict(0,2) x2)))`, which equals `uext(63) (restrict(0,0) (x1 ^ x2))` = `0x1<64> & (x1 + x2)`!
     Notice why `probe_low_width_opaque` missed that width-3 subexpression: it only depended on the 2 underlying variables `(x1, x2)` via `restrict(0,2)` / `restrict(0,0)`, so trying `(restrict(0,0) x1) ^ (restrict(0,0) x2)` / `uext(width-1)(restrict(0,0) x1 ^ restrict(0,0) x2)` when `width <= 8` and there are `<= 2` underlying variables immediately collapses it (verified by `Rewrite.samples_agree` + `Rewrite.accepts`!).
- **General Fix:**
  - In `norm_peepholes.ml` (`folded` / `unary_neg_cleanup_candidate`): for `E.Binary { f = E.Mul; x; y; _ }` with `E.sizeof expression = 1`: if `E.is_equal x y`, emit `x`! (Also `x<1> * y<1>` when `x = y` via zero-SMT `ring_mod2w` or `linear_mba_mod2w` — check: over `Z/2Z`, `x * x == x` is NOT a ring identity over arbitrary rings, it's a 1-bit Boolean/SMT/poly identity, so verify via `Rewrite.accepts` or `poly_mod2w`!)
  - Extend `probe_low_width_opaque` (for width `2..8`, 2 underlying variables `(v1, v2)`): include `uext(width-1) (restrict(0,0) v1 op restrict(0,0) v2)` for `op in {Xor, And, Or}` in the candidate pool (checked by `Rewrite.samples_agree` + `Rewrite.accepts`).
  - **Mandatory dev self-check:** `dyadic-norm-carry/cdf411b8922d427d_w64 <= 29` (GT `29`) and `24f526073d3f0f46_w64 <= 23` (GT `23`), both `proved`/`proved_compositional`!

### 4. Additive Low-Zero Cross-Term Cancellation (`crossed-radix-phase-products`: `7/18 -> ~14+/18`, `oses-dyadic-quotient-products`: `12/39 -> ~20+/39`)
- **Exact Gaps (`dev` examples):**
  - `crossed-radix-phase-products/aead05b7af95db63_w64` (`67 -> 13` GT):
    `((x0^x1) * (~x5 ^ x4)) + (((2^32 * H) ^ (x0^x1)) * ...)` — check the remaining `aead05b7af95db63_w64` shape and ensure `low_zero_algebra_candidate`'s `bilinear ()` also handles `+` (instead of `-`) when one factor is negated or the top product is `((a * b) + ...)`!
  - `oses-dyadic-quotient-products/296f1795f3169170_w64` (`105 -> 22` GT):
    `((x3 + x5) * (((2^32 * H + x0) - ((1 ^ x2) * x1)) * C)) - ...` where the `2^32 * H` perturbation cancels cleanly with the subtracted `2^32 * H * ...` term (or `low_zero_bits >= 32` modulo cancellation)!
  - **Mandatory dev self-check:** `aead05b7af95db63_w64 <= 13` (GT `13`) and `296f1795f3169170_w64 <= 22` (GT `22`), both `proved_compositional`!

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Verify mandatory `dev` self-checks BEFORE the full benchmark (`3f1080cdfdff1246_w64 <= 27`, `86fb6b8253033231_w64 <= 35`, `002c4b4c5c79a23b_w64 <= 41`, `e332c21f01329cb4_w64 <= 39`, `cdf411b8922d427d_w64 <= 29`, `24f526073d3f0f46_w64 <= 23`, `aead05b7af95db63_w64 <= 13`, `296f1795f3169170_w64 <= 22`).
3. Add `test/round95_test.ml` (registered in `test/dune`) with independent `Rewrite_proof.verify` replay for all 4 passes.
4. Run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, all tests green).
5. Run `r95-smoke` (`62/62`, `0` refutations) and `r95-v2-core64` (`--workers 8`, `660/660` proved, **`0` refutations, `0` unknowns, `0` errors, `0` timeouts**; score -> `/tmp/r95-v2-core64-score.txt` — target **ZERO `0%` core families**, `mba-core-capabilities-v2 >= 310/448 (69%+)`, `mba-oses-inspired-v2 >= 106/190 (55%+)`, and new record on uninspected `core/val`! Do NOT inspect individual `core/val` cases).
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit (do NOT push; I will verify and push).
