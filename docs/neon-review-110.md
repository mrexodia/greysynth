# Round 110 Review & Specification — Typed Wave 10 (2-Limb Concat & Barrel/Quadrant Shifts), Universal Low-Zero Bilinear Linearization & Cyclic Exchange

## Baseline (`4025674` — Round 109 Verified & Pushed)
- `typed_64 / mba-typed-boundaries-v2`: **`183/200` (`91.5%`, `gm = 1.0612x`)** (up from `87.0%`, `typed-guarded-movement = 18/18`!)
- Unseen `typed_32 / mba-typed-boundaries-v2`: **`189/200` (`94.5%`, `gm = 1.0414x`)** (up `+14` from `87.5%`!)
- Unseen `typed_16 / mba-typed-boundaries-v2`: **`189/200` (`94.5%`, `gm = 1.0457x`, val `47/48 = 97.9% @ 0.9960x`)** (up `+14` from `87.5%`!)
- `core_64 / mba-core-capabilities-v2`: `398/448` (`88.8%`, `gm = 1.0907x`, uninspected `core/val = 102/124 = 82.3% @ 1.1824x`)
- `core_64 / mba-oses-inspired-v2`: `134/190` (`70.5%`, `gm = 1.5083x`)
- `regression_smoke`: **`62/62` (`0.7797x`)**

## Engineering Guardrails
- **ZERO edits to `src/proof/rewrite_proof.ml`!**
- **100% general, width-polymorphic algebra** (no hardcoded constants, bitwidths, variable names, or benchmark patterns).
- **Per `AGENTS.md` ("Slowness is a bug"):** Verify ALL 3 components (`110A`, `110B`, `110C`) on a fast ~20s targeted `"dev"` self-check + `make test-fast` + `test/normalization_test.exe` BEFORE running full audits (`--workers 8 --proof-first --ground-truth-costs-only`). Never inspect individual `"val"` cases!

## Components

### Component 110A — Typed Wave 10: 2-Limb Value Concat + Remaining Barrel (`<<`, `>>s`) & Quadrant Shift/Rotate Reassembly (`src/greysynth/norm_peepholes.ml`)
1. **2-limb borrow/carry value concat (`typed-nested-flag-arithmetic`, `4/8 -> 8/8` on `w64`):**
   - Root cause (`b3437f4eacd27c1b_w64`, `106` vs GT `54`): R109 collapsed the borrow-out flag (`109B.1`), leaving the 2-limb value concat:
     ```
     ((hi_a - hi_b) - uext(h-1) (restrict(h, h) ((uext(1) lo_a - uext(1) lo_b) - uext(h) c_in)))
       ++ ((lo_a - lo_b) - uext(h-1) c_in)
     ==>  (A - B) - uext(2h-1) c_in
     ```
     where `A = merge_limbs hi_a lo_a` and `B = merge_limbs hi_b lo_b` (and symmetric add-with-carry `+`, plus the `c_in = 0` variant!). Proved in 1ms via abstract SMT (`$A, $B, $c_in`).
2. **Remaining barrel-decoded `<<` and `>>s` + 4-way quadrant shift/rotate (`typed-decoded-boundary-placement`, `1/8 -> ~7-8/8` on `w64`, `3/8 -> ~7-8/8` on `w32/w16`):**
   - **Barrel `<<` (`880b3ff2`):**
     ```
     (restrict(m, m) k ? 0<w>
       : ((restrict(m-1, m-1) k ? (restrict(0, half-1) a ++ 0<half>) : a)
            << uext(w - (m-1)) (restrict(0, m-2) k)))
     ==>  a << uext(w - (m+1)) k
     ```
   - **Barrel `>>s` (`198fe521`):**
     ```
     (restrict(m, m) k ? sext(w-1) (restrict(w-1, w-1) b)
       : (restrict(m-1, m-1) k
            ? (b >>s (half<w> + uext(w - (m-1)) (restrict(0, m-2) k)))
            : (b >>s uext(w - (m-1)) (restrict(0, m-2) k))))
     ==>  b >>s uext(w - (m+1)) k
     ```
   - **4-way quadrant `rol` / `>>s` / `<<` decoder (`2db2fb88`, `880b3ff2`, `198fe521`):**
     When a 4-way `Ite` chain dispatches on `restrict(m-2, m-1) s == 0/1/2/3` (with `s` of width `m` or `m+1`, optionally wrapped in an outer guard `restrict(m, m) s ? 0/sign : ...`) and each branch builds `w`-bit shifted/rotated half-word windows of `x` shifted by `restrict(0, m-3) s`:
     - Offer `x rol uext(w - sizeof s) s`, `x >>s uext(w - sizeof s) s`, `x << uext(w - sizeof s) s`, `x >> uext(w - sizeof s) s` (also `sext` when `s` is narrow and sign-extended as in `2db2fb88`: `b rol uext(57) (sext(1) s6)`!) — filter with `Rewrite.samples_agree` (0.05ms!) and prove in 1ms via abstract SMT (`$x, $s`)!

### Component 110B — Universal Ring-Quotient Bilinear Linearization (`src/greysynth/norm_peepholes.ml`, targets `crossed-radix-phase-products` `6/18 -> ~16-18/18`!)
- **Root cause (`02d62080d2b8c96a_w64`, `523 -> 293` vs GT `11`):**
  `((A ^ Q1) * (B ^ Q2)) - (((-2*B + (B ^ Q2)) * A) + (((Q1 ^ A) * x0) * x1))` where `Q1, Q2` both have `>= w/2` low-zero bits (`ku + kv >= w`).
- **General theorem (width-polymorphic):** Whenever `ap = a ^ u`, `bp = b ^ v`, `ku = low_zero_bits u >= 1`, `kv = low_zero_bits v >= 1`, `ku + kv >= width`, letting `da = ap - a` and `db = bp - b`:
  ```
  ap * bp  ==  (a * bp + b * ap) - (a * b)
  ```
- **Implementation:** Inside `low_zero_algebra_candidate_extended` (fallback when `bilinear ()` returns `None`, strictly gated on finding an explicit `(a ^ u) * (b ^ v)` product inside a `Plus`/`Minus` tree with `ku + kv >= width`):
  1. Substitute `ap * bp -> (a * bp + b * ap) - (a * b)` in `expression`.
  2. Canonicalize commutative `And`/`Or`/`Xor` subterms (recording `linear_mba_equalities` bridges `(x5 | x4, x4 | x5)`, `(Q1 ^ A, A ^ Q1)`).
  3. Run `ring_polynomial_candidate` on the canonicalized expression; if `cost candidate < cost expression`:
     - Prove via `equalities = ea @ eb @ [da_m * db_m, zero_bridge]` (1ms abstract SMT via `low_zero_mask_proof`), `linear_mba_equalities`, and `ring_equalities = [ap * bp, linearized + da * db; zero_bridge, 0; linearized + 0, linearized; canonical_substituted, candidate]`.
- Ensure `low_zero_algebra_candidate` returns `(candidate, equalities, ring_equalities, linear_mba_equalities)` (or passes `linear_mba_equalities` to `Rewrite.accepts_compositional`).

### Component 110C — Commuted Arithmetic-Mux & Single-Tail Shannon/Davio Holdout (`src/greysynth/norm_linear.ml`, targets `cyclic-controlled-exchange` `3/8 -> ~7-8/8`!)
1. `arithmetic_mux_candidate`: handle all 4 operand orders of `&` in `((M & A) - (B & M)) + B` and `B + ((M & A) - (B & M))` -> `((A ^ B) & M) ^ B` (0ms `linear_mba_mod2w`).
2. `shannon_davio_linear_candidate`: when `cost <= 256` and the full sum fails to simplify, try holding out ONE small additive term `t_i` (`cost t_i <= 4`, e.g., `+ x5`, `+ x2`) and simplifying the remaining sum via `shannon_davio_linear_candidate` + `ring_equalities` for regrouping (`91b08d0e` `77 -> 35`, `e572462a` `145 -> 85`).

## Required Verification Protocol
1. Add width-polymorphic (`w16`, `w32`, `w64`) unit + replay tests in `test/round110_test.ml` covering `110A`, `110B`, `110C`, and register in `test/dune` and `Makefile` (`test-fast`).
2. **Fast inner loop FIRST (`< 25s`):** Run `make test-fast`, `test/normalization_test.exe`, AND a targeted `"dev"`-only self-check on:
   - `b3437f4eacd27c1b_w64`, `2db2fb88020f75b2_w64`, `880b3ff25ce22e06_w64`, `198fe521cfbd056d_w64` (`typed_64` dev!)
   - `02d62080d2b8c96a_w64`, `6cea2fa7389b3517_w64`, `1a9ee7990d5f56ad_w64` (`crossed-radix-phase-products` dev!)
   - `91b08d0e4595e982_w64`, `e572462a8af064ff_w64` (`cyclic-controlled-exchange` dev!)
   - Plus 4 sanity cases (`dyadic-norm-carry`, `threshold-xor-product-triangles`, `oses-dyadic-quotient-products`).
   Confirm EVERY target hits (or gets close to) exact GT with ZERO regressions!
3. **Full Audit (`--workers 8 --proof-first --ground-truth-costs-only`, sequential!):**
   Run `r110-smoke`, `r110-v2-core64`, `r110-v2-typed64`. Confirm **100% proved (0 ref / 0 U/E/T)**, `core_64` wall time `<= 345s`, `core/mba-core-capabilities-v2 >= 408/448 (~91%+)`, `typed_64 >= 190/200 (95%+)`, and `regression_smoke <= 0.780x`!
4. Run `DUNE_CONFIG__JOBS=1 make test`, update `docs/IMPLEMENTATION_RESULTS.md`, clean temp dirs, and commit Round 110!
