# Round 108 Review & Specification — High-Mask Canonicalization Fix, Universal Bilinear Linearization, Restrict Pull-Up, Paired-Complement Poly & Cyclic Exchange

## Baseline (`cee91c7` — Round 107 Verified & Pushed)
- `core_64 / mba-core-capabilities-v2`: **`400/448` (`89.3%`, `fam-eq = 85.9%`, `gm = 1.0644x`)** (first time `>= 400/448`!)
- `core_64 / mba-oses-inspired-v2`: `133/190` (`70.0%`, `fam-eq = 65.9%`, `gm = 1.4794x`)
- `core_64 / mba-regression-v2`: `22/22` (`100.0%`, `1.0000x`)
- `core_64 / val` (aggregate-only): `101/124` (`81.5%`, `gm = 1.2267x`)
- `regression_smoke`: **`62/62` (`0.7797x`)** (first time sub-`0.78x`!)
- `660/660` proved (`0` ref / `0` U/E/T / `660` strict decrease), `338.7s` wall time.

## Engineering Guardrails
- **ZERO edits to `src/proof/rewrite_proof.ml`!**
- **100% general, width-polymorphic algebra** (no hardcoded constants, bitwidths, variable names, or benchmark patterns).
- **Per `AGENTS.md` ("Slowness is a bug"):** Profile and verify every component on the fast targeted `"dev"` self-check (`< 20s` total) + `make test-fast` BEFORE running full `r108-v2-core64` (`--proof-first --ground-truth-costs-only`).

## Components (All Diagnosed from `"dev"`-Only Forensics on `r107-v2-core64`)

### Component 108A — Fix `high_mask_ideal_cancel_candidate` Unperturbed-Partner Canonicalization Bug (`src/greysynth/norm_nonlinear.ml`)
- **Exact root cause (`26beca3dc33cc058_w64`, `oses-dyadic-quotient-products`, took `21.03s` with 91 inconclusive SMT queries!):**
  In `high_mask_ideal_cancel_candidate` (`norm_nonlinear.ml:1464-1472`), `canonicalize` rewrote `(~x3) + x2 -> ~(x3 - x2)` inside BOTH `lbase` and `rbase`, turning `B` into `B'`. However, `normalized_terms` ONLY replaced the perturbed term `hi_mask & (I + B)` with `distributed = (hi_mask & B') + (hi_mask & I')`, leaving the unperturbed partner term as `hi_mask & B` (uncanonicalized!). As a result, `ring_mod2w` could NOT cancel `-(hi_mask & B') + (hi_mask & B)`, rejecting the rewrite 91 times!
- **Fix:**
  1. In `normalized_terms`, replace the perturbed term with `distributed` AND replace the unperturbed partner term (`i` or `j`) with `masked base` (using the same canonicalized `base = B'`).
  2. Pass `complement_bridges` (from `(~a) - b -> ~(a + b)`, `(~a) + b -> ~(a - b)`, and `&/|/^` commutativity) in `linear_mba_equalities` (0ms, ZERO SMT!) instead of `equalities`!
- **Target impact:** Unlocks ~10–12 remaining `oses-dyadic-quotient-products` cases (`25/39 -> ~36-38/39`) AND cuts `26beca3dc33cc058_w64` from `21.03s` down to `< 0.5s`!

### Component 108B — Universal Ring-Quotient Bilinear Linearization (`src/greysynth/norm_peepholes.ml`)
- **Root cause (`02d62080d2b8c96a_w64` `523 -> 293` vs GT `11`, `crossed-radix-phase-products` `7/18`):**
  `norm_poly` regrouped the subtracted correction terms into `((-2*B + (B ^ Q2)) * A) + (((Q1 ^ A) * x0) * x1)`, missing `bilinear ()`'s rigid `top - (term_a + term_b)` pattern.
- **General theorem (width-polymorphic):** For ANY `ap = a ^ u`, `bp = b ^ v` with `ku = low_zero_bits u >= 1`, `kv = low_zero_bits v >= 1`, `ku + kv >= width`, letting `da = ap - a` and `db = bp - b`:
  ```
  ap * bp  ==  (a * bp + b * ap) - (a * b)   (since da * db == 0 mod 2^w)
  ```
- **Implementation:** Inside `low_zero_algebra_candidate` (as a fallback when `bilinear ()` returns `None`, strictly gated on finding an explicit `(a ^ u) * (b ^ v)` product inside a `Plus`/`Minus` tree with `ku + kv >= width`):
  1. Substitute `ap * bp -> (a * bp + b * ap) - (a * b)` in `expression`.
  2. Canonicalize commutative `And`/`Or`/`Xor` subterms (recording `linear_mba_equalities` bridges for swapped operands, e.g., `(x5 | x4, x4 | x5)`, `(Q1 ^ A, A ^ Q1)`).
  3. Run `ring_polynomial_candidate` on the canonicalized expression; if `cost candidate < cost expression`:
     - Prove via `equalities = ea @ eb @ [da_m * db_m, zero_bridge]` (1ms abstract SMT via `low_zero_mask_proof`), `linear_mba_equalities` (commutative `&/|/^` bridges), and `ring_equalities = [ap * bp, linearized + da * db; zero_bridge, 0; linearized + 0, linearized; canonical_substituted, candidate]`.
- **Target impact:** Unlocks `02d62080d2b8c96a_w64` (`293 -> 11`), `6cea2fa7389b3517_w64` (`773 -> 12`), and siblings (`crossed-radix-phase-products` `7/18 -> ~16-18/18`)!

### Component 108C — Fix Constant-Mask `semilinear_masked_complement_sum_candidate` & AC-`And` Linear Reassociation (`src/greysynth/norm_linear.ml`)
1. **Constant complement mask fix (`762338894f215baa_w64`, `oses-skew-cube-product-differences` `25 -> 17 <= 20`):**
   - In `r107`, `semilinear_masked_complement_sum_candidate` ONLY matched `E.Unary { f = E.Not; x = m }`, missing constant complements like `0xfffffffffffffffd + (2 & x0) - (0xfffffffffffffffd & (x0 ^ x4))` where `0xfffffffffffffffd = ~2` is an `E.Cst`!
   - Match BOTH `E.Unary { f = E.Not; x = m }` AND `E.Cst c` (with `m = constant width (Z.logand (Z.lognot (Bitvector.value_of c)) all_ones)` and matching negative term `- (E.Cst c & (a ^ b))` or `- ((~m) & (a ^ b))`). Proved in 0ms via `semilinear_mba_mod2w`!
2. **AC-`And` reassociation bridge (`ba32dc209dd16687_w64` `107 -> 21`, `05b000293a8dc67f_w64` `45 -> 25`):**
   - When an additive sum contains `c1 & (c2 & c3)` alongside `c1 & c3` (or `c2 & c3` / `c1 & c2`), re-associate `c1 & (c2 & c3) -> (c1 & c3) & c2` (via a 0ms `linear_mba_mod2w` bridge) so `linear_mba_mod2w` sees the shared opaque atom `U = c1 & c3` and immediately collapses `2 * (U & B) + (B ^ U) -> U + B` and `U + B - (U & B) -> U | B`!

### Component 108D — Strict-Cost-Decreasing `restrict(0, hi)` Pull-Up over Bitwise/Ring Ops (`src/greysynth/norm_peepholes.ml`)
- **Exact root cause (`33c732207dc56d44_w64`, `oses-dependent-feedback-inverse`, dropped `822 -> 294` in R107):**
  The remaining two copies of `H` in the 3-step Neumann inverse `(1 - 2^22 * H)(1 + 2^22 * H + 2^44 * H^2) = 1` differ ONLY by `restrict(0, 21) (x0 ^ x1)` vs `(restrict(0, 21) x0) ^ (restrict(0, 21) x1)`!
- **General theorem (width-polymorphic, strictly decreases AST cost!):**
  For ANY `op in {And, Or, Xor, Plus, Minus, Mul}` and ANY `hi >= 0`:
  ```
  (restrict(0, hi) a) op (restrict(0, hi) b)  -->  restrict(0, hi) (a op b)
  (~ (restrict(0, hi) a))                     -->  restrict(0, hi) (~ a)
  ```
  (when `E.sizeof a = E.sizeof b`). Strictly lowers cost (eliminates one `restrict` node!) AND unifies `H1` and `H2` so `ring_mod2w` collapses `33c73220` (`294 -> 24` EXACT GT!), `51b19cc7`, `d025255a`, and `809ddc9e`!

### Component 108E — Paired-Complement Ring Bridge & Repeated-Subtree Abstraction (`src/greysynth/norm_poly.ml`, `src/greysynth/greysynth.ml`)
- **Root cause (`correlated-divided-difference` `2/8`, `9806e1b1` `55 -> 24`, `09d4a44d` `6878 -> 1985` vs `24`):**
  1. In `deep_opaque_ring_polynomial_candidate`, scan once for subterms `E` that appear directly (outside `Not`). Whenever `~E` ALSO appears in the same ring expression (even if `E` is `Xor`, `And`, `Or`, `Var`), rewrite `~E -> (-E) - 1` with a 0ms `linear_mba_mod2w` bridge (`9806e1b1`: `S*(~D) + S*D + S -> 0`!).
  2. When a non-leaf additive subterm `S` occurs `>= 4` times inside `deep_opaque_ring_polynomial_candidate` (e.g. degree-8 Horner `S^8` in `09d4a44d`), try keeping `S` as an opaque polynomial atom first (so `S^8` is 1 monomial instead of 45!), AND allow `early_borrow_and_poly` to run `deep_opaque_ring_polynomial_candidate` on a depth-1 child of `Xor` when `size >= 512 && has_nonlinear_mul`!

### Component 108F — Commuted Arithmetic-Mux & Single-Tail Shannon/Davio Holdout (`src/greysynth/norm_linear.ml`)
- Targets `cyclic-controlled-exchange` (`3/8 -> ~7-8/8`):
  1. `arithmetic_mux_candidate`: handle all 4 operand orders of `&` in `((M & A) - (B & M)) + B` and `B + ((M & A) - (B & M))` -> `((A ^ B) & M) ^ B` (0ms `linear_mba_mod2w`).
  2. `shannon_davio_linear_candidate`: when `cost <= 256` and the full sum fails to simplify, try holding out ONE small additive term `t_i` (`cost t_i <= 4`, e.g., `+ x5`, `+ x2`) and simplifying the remaining sum via `shannon_davio_linear_candidate` + `ring_equalities` for regrouping (`91b08d0e` `77 -> 35`, `e572462a` `145 -> 85`).

## Required Verification Protocol
1. Add width-polymorphic (`w8/w16/w32/w64`) unit + replay tests in `test/round108_test.ml` covering `108A`–`108F` and register in `test/dune` and `Makefile` (`test-fast`).
2. **Fast inner loop FIRST (`< 25s`):** Run `make test-fast`, `test/normalization_test.exe`, AND a targeted `"dev"`-only self-check on:
   - `26beca3dc33cc058_w64`, `c3da9784e364a894_w64` (`oses-dyadic-quotient-products` — MUST drop `21.03s -> < 1s` and hit `30`, `29`!)
   - `02d62080d2b8c96a_w64`, `6cea2fa7389b3517_w64` (`crossed-radix-phase-products` — target `11`, `12`!)
   - `33c732207dc56d44_w64`, `05b000293a8dc67f_w64` (`oses-dependent-feedback-inverse` — target `24`, `25`!)
   - `762338894f215baa_w64`, `ba32dc209dd16687_w64` (`oses-skew-cube-product-differences` — target `<= 20`, `21`!)
   - `9806e1b1b2a14efe_w64`, `09d4a44d2379bcdd_w64` (`correlated-divided-difference` — target `24`, `24`!)
   - `91b08d0e4595e982_w64`, `e572462a8af064ff_w64` (`cyclic-controlled-exchange` — target `35`, `85`!)
   - Plus 4 sanity cases (`dyadic-norm-carry`, `oses-quadratic`, `threshold-xor-product-triangles`).
3. **Full audit (`--workers 8 --proof-first --ground-truth-costs-only`):** Run `r108-smoke` and `r108-v2-core64`. Confirm `660/660` proved (`0` ref / `0` U/E/T / `660` strict decrease), wall time `<= 340s`, and `regression_smoke <= 0.780x`.
4. Run `DUNE_CONFIG__JOBS=1 make test`, update `docs/IMPLEMENTATION_RESULTS.md`, remove temp dirs, and commit cleanly!
