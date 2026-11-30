# Round 107 Review & Specification — Universal Low-Zero Bilinear Linearization, Low-Slice Perturbation Erasure, Majority-Carry Collapse & Paired-Complement Ring Algebra

## Baseline (`d4d622d` — Round 106 Verified & Pushed)
- `core_64 / mba-core-capabilities-v2`: `395/448` (`88.2%`, `fam-eq = 85.3%`, `gm = 1.0748x`)
- `core_64 / mba-oses-inspired-v2`: `135/190` (`71.1%`, `fam-eq = 66.6%`, `gm = 1.4709x`)
- `core_64 / mba-regression-v2`: `22/22` (`100.0%`, `1.0000x`)
- `core_64 / val` (aggregate-only): `101/124` (`81.5%`, `gm = 1.2242x`)
- `regression_smoke`: `62/62` (`0.7824x`)
- `660/660` proved (`0` ref / `0` U/E/T / `660` strict decrease), `341.8s` wall time.

## Engineering Guardrails
- **ZERO edits to `src/proof/rewrite_proof.ml`!** Every rule below replays purely via existing proof-kernel primitives (`linear_mba_mod2w`, `semilinear_mba_mod2w`, `ring_mod2w`, and fast 1-ms abstract SMT edges via `low_zero_mask_proof`).
- **100% general, width-polymorphic algebra** (no hardcoded constants, bitwidths, variable names, or benchmark patterns).
- **Per `AGENTS.md` ("Slowness is a bug"):** Never introduce un-memoized exponential recursion or extra per-node passes on large ASTs. Keep every candidate structurally gated (O(1) trigger) and verify on a fast ~15s targeted `"dev"` self-check + `make test-fast` BEFORE running full `r107-v2-core64` (`--proof-first --ground-truth-costs-only`).

## Components (All Strictly General & Width-Polymorphic)

### Component 107A — Redundant High-Mask Stripping & Universal Low-Zero Bilinear Linearization (`src/greysynth/norm_peepholes.ml`)
1. **Redundant high-mask stripping (`oses-dyadic-quotient-products`, also fixes 21.35s / 91-inconclusive-SMT slowness on `26beca3dc33cc058_w64`):**
   - For ANY `E.Binary { f = E.And; x; y; _ }` where one operand is a top-bit mask `top_mask width k` (`1 <= k < width`, i.e., `(~0) << k`) and the other operand `body` satisfies `low_zero_bits body >= k`:
   - Candidate: `body`.
   - Proof: `low_zero_mask_proof body k` produces `equalities` proving `body = (top_mask width k) & body` (so passing `equalities` proves `(top_mask width k) & body = body` via symmetric congruence in ~1ms abstract SMT).
   - Once `0xffffffff00000000 & ((2^32 * L2) * ...)` strips to its body inside `oses-dyadic-quotient-products`, the entire 3-factor dyadic product collapses directly to `L1 * L2 * L3` via `ring_mod2w` in milliseconds!
2. **Universal ring-quotient bilinear linearization (`crossed-radix-phase-products` `7/18 -> ~16-18/18`):**
   - Root cause on `02d62080d2b8c96a_w64` (`523 -> 293` vs GT `11`): `norm_poly` regrouped the subtracted correction terms into `((-2*B + (B ^ Q2)) * A) + (((Q1 ^ A) * x0) * x1)`, which is ring-equal to `A*((B^Q2)-B) + B*((A^Q1)-A)` but misses `bilinear ()`'s rigid `top - (term_a + term_b)` pattern.
   - General theorem for ANY bitwidth `w`: whenever `ap = a ^ u` and `bp = b ^ v` satisfy `ku = low_zero_bits u >= 1`, `kv = low_zero_bits v >= 1`, `ku + kv >= w`, letting `da = ap - a` and `db = bp - b`, we have `da * db = 0 (mod 2^w)`, hence:
     ```
     ap * bp  ==  a * bp + b * ap - a * b
     ```
   - Inside `low_zero_algebra_candidate` (as a fallback when `bilinear ()` returns `None`, strictly gated on finding an explicit `(a ^ u) * (b ^ v)` product in a top-level `Plus`/`Minus` tree with `low_zero_bits u + low_zero_bits v >= width`):
     - Replace `ap * bp` with `linearized = (a * bp + b * ap) - (a * b)`.
     - Canonicalize commutative `And`/`Or`/`Xor` subterms (recording `linear_mba_equalities` bridges for any swapped operands, e.g., `(x5 | x4, x4 | x5)`, `(Q1 ^ A, A ^ Q1)`, and canonicalizing `(u ^ ~v) -> ~(u ^ v)`).
     - Run `ring_polynomial_candidate` on the substituted expression; if it strictly decreases cost (e.g., collapsing the entire 293-node difference straight to `a * b` = 7 nodes!):
       - Proof: `low_zero_mask_proof da ku` + `low_zero_mask_proof db kv` + `[da_m * db_m, zero_bridge]` (1ms abstract SMT) + `linear_mba_equalities` (commutative `|/&/^` bridges) + `ring_equalities = [ap * bp, linearized + da * db; zero_bridge, 0; linearized + 0, linearized; canonical_substituted, candidate]`.
   - Note: `low_zero_algebra_candidate` may need to return `(candidate, equalities, ring_equalities, linear_mba_equalities)` (or keep `linear_mba_equalities` passed through `Rewrite.accepts_compositional`).

### Component 107B — Low-Slice Perturbation Erasure under `restrict(0, hi)` (`src/greysynth/norm_peepholes.ml`)
- Root cause on `oses-dependent-feedback-inverse` (`33c73220` `2836 -> 822` vs `24`, `51b19cc7`, `d025255a`, `809ddc9e`): expressions contain `restrict(0, 21) (Y * (1 - 2^22 * F))` where `F` is a huge 2,000-node feedback subterm with `low_zero_bits (2^22 * F) = 22 >= 22`.
- General theorem for ANY `E.Unary { f = E.Restrict { lo = 0; hi }; x = body; _ }` with `k = hi + 1 < E.sizeof body`:
  1. If `body` is `Y * (1 + E)` or `Y * (1 - E)` (either operand order for `*` and `+`) where `low_zero_bits E >= k`:
     - Candidate: `E.restrict ~lo:0 ~hi Y`.
     - Proof: `low_zero_mask_proof E k` + ONE 1-ms abstract SMT edge `(E.restrict ~lo:0 ~hi (Y * (1 ± masked_E)), E.restrict ~lo:0 ~hi Y)`.
  2. If `body` is `A + E`, `A - E`, `A ^ E`, or `A | E` (either operand order for commutative ops) where `low_zero_bits E >= k`:
     - Candidate: `E.restrict ~lo:0 ~hi A`.
     - Proof: `low_zero_mask_proof E k` + ONE 1-ms abstract SMT edge `(E.restrict ~lo:0 ~hi (A op masked_E), E.restrict ~lo:0 ~hi A)`.
- Wire into `low_zero_algebra_candidate` (and/or `normalize_peepholes`) so `restrict(0, hi)` immediately erases high-bit perturbations before they duplicate!

### Component 107C — Majority-Carry Triangle Collapse (`src/greysynth/norm_nonlinear.ml`)
- Root cause on `threshold-xor-product-triangles` (`28/39`, ALL 10 dev misses at 2.4x–2.6x): `norm_poly` factored `P + Q + R = AB + CA + CB` into `AB + (A + B) * C`, hiding the 3-term sum from `linear_mba_mod2w` in:
  ```
  (AB + (A + B) * C) - 2 * ((CA & CB) | (AB & (CA ^ CB)))
  ```
- General theorem for ANY bitvectors `P, Q, R` of ANY width `w`:
  ```
  P + Q + R - 2 * maj(P, Q, R)  ==  P ^ Q ^ R
  ```
  where `maj(P, Q, R)` is either `((P & Q) | (R & (P ^ Q)))` or `((P & Q) | (P & R) | (Q & R))` (any permutation of arguments / commutative ops).
- Implementation (strictly gated on top-level `sum_part - 2 * maj` or `sum_part + (-2) * maj`):
  - Extract `(P, Q, R)` structurally from `maj`.
  - Fast O(1) filter: check `Rewrite.samples_agree sum_part (P + Q + R)`.
  - Candidate: `P ^ Q ^ R` (or smallest balanced XOR of `P, Q, R`).
  - Proof (**ZERO SMT!**):
    - `ring_equalities = [ sum_part, P + Q + R ]` (proves `AB + (A + B)*C = A*B + C*A + C*B` in <1ms via `ring_mod2w`!)
    - `linear_mba_equalities = [ (P + Q + R) - 2 * maj, P ^ Q ^ R ]` (3 opaque atoms `P, Q, R` — proves in <0.1ms via `linear_mba_mod2w`!).

### Component 107D — Paired-Complement Ring Bridge, Semilinear Bitmask Sum & AC-`And` Linear Reassociation (`src/greysynth/norm_poly.ml`, `src/greysynth/norm_linear.ml`)
1. **Paired `E` and `~E` substitution in `deep_opaque_ring_polynomial_candidate` (`correlated-divided-difference`, e.g., `9806e1b1` `55 -> 24`, plus 6.8k-node Horner cases `09d4a44d`, `65c0c8fc`, `9e34bcf4`):**
   - Scan the expression once to collect canonicalized subterms `E` that occur directly (outside `Not`). Whenever `~E` ALSO occurs in the same ring expression (even when `E` is `Xor`, `And`, `Or`, or `Var`), rewrite `~E -> (-E) - 1` with a `linear_mba_mod2w` bridge `(~E, (-E) - 1)`.
   - Also check `09d4a44d2379bcdd_w64` (`init=6878`): why did `early_borrow_and_poly` stop at `1985` nodes (a degree-8 Horner chain in `S = T1 + (T2 + T3)`)? If `deep_opaque_ring_polynomial_candidate` is blocked by `!borrow_changed` when `compound_borrow` fires deeper than depth 1 OR by `S` expanding into too many monomials (`S^8`), add repeated-subtree abstraction for any sum `S` appearing `>= 4` times inside `deep_opaque_ring_polynomial_candidate` (keep `S` opaque during polynomial expansion — `ring_mod2w` already has `strategy_a`/`strategy_b` repeated-subtree abstraction!) and allow `deep_opaque_ring_polynomial_candidate` to run on a depth-1 child of `Xor` when `size >= 512 && has_nonlinear_mul`!
2. **Semilinear masked-complement sum (`oses-skew-cube-product-differences` `762338894f215baa_w64` `25 -> 17 <= 20`):**
   - For ANY bitmask `m` (`~m + (m & a) - ((~m) & (a ^ b))`, any signed term order / commutative `&` / `^`):
   - Candidate: `~(a ^ (m | b))` (cost 5 vs 13!).
   - Proof (**ZERO SMT!**): `semilinear_mba_equalities = [ expression, candidate ]` (already supported by `semilinear_mba_mod2w` in `rewrite_proof.ml`!).
3. **AC-`And` reassociation bridge in linear MBA (`oses-skew-cube-product-differences` `ba32dc20` `107 -> 21`, `oses-dependent-feedback-inverse` `05b00029` `45 -> 25`):**
   - When an additive sum contains `c1 & (c2 & c3)` alongside `c1 & c3` (or `c2 & c3` or `c1 & c2`), AC-reassociating `c1 & (c2 & c3) -> (c1 & c3) & c2` (via a 0ms `linear_mba_mod2w` bridge) exposes the shared opaque atom `U = c1 & c3`, immediately letting `linear_mba_mod2w` collapse:
     - `2 * (U & B) + (B ^ U) -> U + B`
     - `U + B - (U & B) -> U | B`

### Component 107E — Commuted Arithmetic-Mux & Single-Tail Shannon/Davio Holdout (`src/greysynth/norm_linear.ml`)
- Carries over unfinished Component 106C targeting `cyclic-controlled-exchange` (`3/8 -> ~7-8/8`):
  1. `arithmetic_mux_candidate`: handle all 4 operand orders of `&` in `((M & A) - (B & M)) + B` and `B + ((M & A) - (B & M))` -> `((A ^ B) & M) ^ B` (0ms `linear_mba_mod2w`).
  2. `shannon_davio_linear_candidate`: when `cost <= 256` and the full sum doesn't simplify, try holding out ONE small additive term `t_i` (`cost t_i <= 4`, e.g., `+ x5`, `+ x2`) and simplifying the remaining sum via `shannon_davio_linear_candidate` + `ring_equalities` for regrouping!

## Required Verification Protocol
1. Add unit + width-polymorphic (`w8/w16/w32/w64`) replay tests in `test/round107_test.ml` covering ALL 5 components (`107A`–`107E`) and register in `test/dune` and `Makefile` (`test-fast`).
2. **Fast inner loop FIRST (`< 30s`):** Run `make test-fast`, `test/normalization_test.exe`, AND a targeted `"dev"`-only self-check on:
   - `02d62080d2b8c96a_w64`, `6cea2fa7389b3517_w64` (`crossed-radix-phase-products`)
   - `26beca3dc33cc058_w64`, `c3da9784e364a894_w64` (`oses-dyadic-quotient-products` — verify `< 1s`, NOT `21.35s`!)
   - `33c732207dc56d44_w64`, `05b000293a8dc67f_w64` (`oses-dependent-feedback-inverse`)
   - `8792c9b7eff7fa84_w64`, `2b8b68f7e34ef302_w64` (`threshold-xor-product-triangles`)
   - `9806e1b1b2a14efe_w64`, `09d4a44d2379bcdd_w64` (`correlated-divided-difference`)
   - `762338894f215baa_w64`, `ba32dc209dd16687_w64` (`oses-skew-cube-product-differences`)
   - `91b08d0e4595e982_w64`, `e572462a8af064ff_w64`, `86fb6b8253033231_w64` (`cyclic-controlled-exchange`)
   - Plus 4 sanity cases from `dyadic-norm-carry` and `oses-quadratic-transvection-readouts` to verify ZERO wall-time regression!
3. **Full audit (`--workers 8 --proof-first --ground-truth-costs-only`):** Run `r107-smoke` (`regression_smoke`) and `r107-v2-core64` (`core_64`). Confirm `660/660` proved (`0` ref / `0` U/E/T / `660` strict decrease), wall time `<= 345s`, and NO regressions on `regression_smoke` (`<= 0.7824x`).
4. Run full `DUNE_CONFIG__JOBS=1 make test`, update `docs/IMPLEMENTATION_RESULTS.md`, remove any temporary directories, and commit cleanly!
