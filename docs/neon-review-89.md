# Neon Review — Round 89 (Leeky v2 Core Wave 7: Cofactor Polynomial Factoring, AC-Tolerant Bilinear Nilpotence, Opposite-Factor Pullout & Selector Rewriting)

## Round 88 Verification Summary (Pushed @ `5a7c3cb`)
- **Zero `src/proof/rewrite_proof.ml` edits** in `5a7c3cb`.
- **`make test`:** warning-clean build and full test suite passing (`round88_test` green).
- **Authoritative `r88-v2-typed64` (`208/208` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - `typed/mba-typed-boundaries-v2`: **`120/200` (`60.0%`, `fam-eq=57.2%`, `189/200` strict) @ `1.4283x`** (up from R81 `113/200 = 56.5%, 1.4402x`; `typed-comparison-flag-consumers` jumped `12/24 -> 21/24 = 87.5% @ 1.039x`, `typed-biased-motion-windows` `8/8 = 100%`).
  - `typed/mba-regression-v2`: **`8/8` (`100.0%`, `1.0000x`)**.
  - **Uninspected `typed/val` (aggregate-only):** **`29/47` (`61.7%`, `44/47` strict) @ `1.3756x`** (up from R81 `26/47 = 55.3%, 1.3896x` — val exceeds dev!).

---

## Round 89 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All findings below come **strictly from `dev`-split cases** of `r87b2-v2-core64` (`core/val` remains strictly uninspected and aggregate-only). Every pass is a 100% general, width-polymorphic algebraic rewrite over $\mathbb{Z}/2^w\mathbb{Z}$ and bitvectors, gated by existing `Rewrite.accepts_compositional` / `Rewrite.accepts` proof replay.

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 89.**

### 1. Zero-SMT Linear-Variable Cofactor Polynomial Factoring (`src/greysynth/norm_nonlinear.ml`, `src/greysynth/normalization.ml`)
- **Gap (`dev` example: `correlated-divided-difference`, `1ef598042636cae4_w64` `67 -> 26` GT):**
  - Expanded degree-2/3 polynomials of linear MBA factors (e.g. `((x2 ^ x4) + 1) * ((x3 | ~x2) - (x0 & x1))`, possibly with `~(...)` around a product term) cannot be shrunk by `ring_polynomial_candidate` alone because expanding `P * Q` increases AST size rather than decreasing it, and `~P` blocks ring expansion unless bridged via `~X = -X - 1`.
- **General Algorithm (`cofactor_polynomial_factor_candidate`):**
  1. For `Plus`/`Minus` roots with `cost expression >= 12 && cost expression <= 1024` containing at least one `Mul`:
     - Bridge any top-level/factor `~X` nodes to `(-X) - 1` (collecting `( ~X, (-X) - 1 )` as `linear_mba_mod2w` equalities, reusing the `ring_not_bridge` pattern).
     - Expand the bridged expression into a sparse multivariate polynomial `F(a_1, ..., a_k)` over $\mathbb{Z}/2^w\mathbb{Z}$ (bounded: `max_atoms = 12`, `max_degree = 3`, `max_monomials = 256`, `max_operations = 32_000`).
  2. Find any atom `a_p` appearing to **degree 1** in `F`: write `F = a_p * G + H` where `G` and `H` do not contain `a_p`, and `G` has `>= 2` monomials (non-trivial factor).
  3. Divide `H` by `G` in $\mathbb{Z}/2^w\mathbb{Z}[a_1, \dots, a_k]$:
     - Select a pivot monomial `m_0` of `G` with an **odd** (invertible mod $2^w$) coefficient `c_0` (preferring highest-degree monomial of `G` with odd `c_0`, breaking ties deterministically). Compute `inv_c0 = c_0^{-1} mod 2^w` via `Z.invert`.
     - Iteratively eliminate monomials of `H` divisible by `m_0` (up to `32` division steps): subtract `(c / c_0) * (m / m_0) * G` from `H` and accumulate `(c / c_0) * (m / m_0)` into quotient `Q`, leaving remainder `R` with `H == Q * G + R` identically in $\mathbb{Z}/2^w\mathbb{Z}[a_1,\dots,a_k]$.
  4. Build `G_raw`, `Q_raw = a_p + Q`, `R_raw`, and simplify each linear polynomial `G_raw`, `Q_raw`, `R_raw` with `linear_candidates ~max_atoms:6` (recording `(raw, simp)` in `linear_mba_equalities` whenever simplified) plus `(-X) + Y -> Y - X` cleanup.
  5. Assemble `candidate = (G_simp * Q_simp) + R_simp` (dropping `+ 0` when `R = 0`).
  6. Accept strictly when `cost candidate < cost expression` via `Rewrite.accepts_compositional ~pass:"dag-cofactor-factor"` with:
     - `equalities:[]` (**ZERO SMT!**)
     - `linear_mba_equalities`: `not_bridges @ factor_linear_simplifications`
     - `ring_equalities`: `[ bridged_expr, raw_factored_expr ]` (verified in O(1) by `ring_mod2w`!).
  - Wire into `dag_bottom_up_simplify` (with a per-expression call budget, e.g. `<= 24`, inside `if not minimal && expression_cost <= 16_384`) and `local_candidates`.

### 2. AC-Tolerant Low-Zero Bilinear Nilpotent Cancellation (`low_zero_algebra_candidate` in `src/greysynth/norm_nonlinear.ml`)
- **Gap (`dev` example: `crossed-radix-phase-products`, `9bb55940444bda1b_w64` `113 -> 11` GT, `3aadd9e429f0bd8d_w64` `121 -> 12` GT):**
  - Expressions of the form:
    `((u ^ a) * (b ^ v)) - ((uext(w - k) (restrict(0, k - 1) b)) * (u' + (-2) * (u' & a)) + ((b ^ v') - b) * a)`
    where `low_zero_bits(u) >= k`, `low_zero_bits(v) >= w - k`, and `u'`, `v'` equal `u`, `v` up to commutative/associative reordering (`Plus`/`Mul`/`And`/`Or`/`Xor`).
- **General Fix (O(1) compositional proof, ZERO `rewrite_proof.ml` edits):**
  - Add a structural canonical AC comparator `ac_same x y` (sorting binary operands of `Plus | Mul | And | Or | Xor` recursively via memoized canonicalization), and when `ac_same x y` holds with `not (E.is_equal x y)`, emit a bridge equality `(x, y)` using `ring_mod2w` (when only `Plus`/`Minus`/`Mul` differ) or `linear_mba_mod2w` (via `recursive_bitwise_ac_candidate` / `canonical_ac` per subterm, never raw large SMT!).
  - In `low_zero_algebra_candidate`'s bilinear nilpotent matcher:
    1. Recognize `delta(u, a)` in ALL equivalent forms:
       - `(u ^ a) - a` or `(a ^ u) - a`,
       - `u + (-2) * (u & a)`, `u - (2 * (u & a))`, `(-2) * (u & a) + u` (all commutations of `u & a` and `-2 * ...`), emitting a 2-var `linear_mba_mod2w` bridge `(delta_raw, (u ^ a) - a)`!
       - Allow `u'` inside `delta` to match `u` via `ac_same`.
    2. Recognize the cofactor `b'` multiplying `delta(u, a)` as matching `b` EITHER directly (`ac_same b' b`) OR via low-bit truncation `b' = uext(w - k) (restrict(0, k - 1) b)` when `k + low_zero_bits(u) >= w` (and symmetrically for `a'` multiplying `delta(v, b)` when `k' + low_zero_bits(v) >= w`!).
       - Prove `(b' * masked_da, b * masked_da)` via an O(1) 2-variable SMT edge (abstracting `b` and `u` through `mask_u`), reusing the existing mask-bridge pattern so `mba_proof` replays in milliseconds!
    3. Emit `a * b` with the compositional proof: mask bridges (`u == u & mask_u`, `v == v & mask_v`) + AC/delta linear/ring bridges + O(1) abstracted SMT (`b' * da == b * da`, `a' * db == a * db`, `da * db == 0`) + `ring_mod2w`!

### 3. Opposite-Factor Ring Pullout & Unary Negation Cleanup (`src/greysynth/norm_nonlinear.ml`, `src/greysynth/norm_peepholes.ml`)
- **Gap (`dev` examples: `order-three-dual-readouts` `ce35ddef60db3044_w64` `24 -> 20`, `oses-skew-cube-product-differences` `762338894f215baa_w64` `22 -> 20` & `b3bc52c3aac284ba_w64` `29 -> 20`, `oses-dyadic-quotient-products` `9a74938185449e2f_w64` `23 -> 22`):**
  1. In `ring_factor_unit_candidate` (`norm_nonlinear.ml:805`): add `is_negated_factor f1 f2` (true when `f1 = -f2`, `f2 = -f1`, or `f1 = x - y && f2 = y - x`). Extend shared-factor pullout (`(f * l) ± (f' * r)`), unit pullout (`(f * l) ± f'`), and composite additive pullout (`(x - y) * r + y - x`) to match BOTH `E.is_equal f f'` (same sign) AND `is_negated_factor f f'` (flipped sign)!
     - Example: `((x0 - x2) * P) + ((x2 - x0) * Q) -> (x2 - x0) * (Q - P)` (zero-SMT `ring_mod2w`).
  2. Add lightweight zero-SMT unary negation cleanup in `norm_peepholes.ml` (and fast ring/linear acceptance in `dag_bottom_up_simplify` so it doesn't waste SMT budget!):
     - `(-A) + B -> B - A` and `B + (-A) -> B - A` (`ring_mod2w`, saves 1 node).
     - `-(1 + X) -> ~X` and `-(X + 1) -> ~X` (`linear_mba_mod2w`, saves 2 nodes).
     - `(-A) * (-B) -> A * B` (`ring_mod2w`, saves 2 nodes).

### 4. Bit-0 Mask Pushdown Over `Uext`/`Sext` (`src/greysynth/norm_peepholes.ml`, `src/greysynth/norm_nonlinear.ml`)
- **Gap (`dev` example: `dyadic-norm-carry`, `42b0b4b8d79c31a1_w64` & `470b59a2ae79429b_w64` `39 -> 31` GT):**
  - Expressions like `0x1<64> & (uext(61) ((restrict(0,2) A) + ((0x4<3> * B) + ...)))` and `0x1<64> & (sext(61) (... - (0x4<3> * C)))` retain width-3 arithmetic terms (`4 * B`, `2 * D`) whose bit 0 is identically `0`!
- **General Fix:**
  - In `lowk_restrict_pushdown` (at `k = 1`, i.e., `0x1<w> & x`):
    - Handle `Uext _ inner` and `Sext _ inner` directly: `restrict(0, 0) (uext(m) inner) == restrict(0, 0) inner` and `restrict(0, 0) (sext(m) inner) == restrict(0, 0) inner` (whenever `E.sizeof inner >= 1`), pushing `restrict(0, 0)` straight inside `inner` so all even multiples (`2*y`, `4*y`, ...) collapse to `0`!
  - In `norm_peepholes.ml`: also simplify `(0x1<w> & (uext(w - k) (restrict(0, k - 1) X))) -> 0x1<w> & X` (and `sext` when `k >= 1`), and `(mask & (uext(w - k) (restrict(0, k - 1) X))) -> mask & X` whenever all set bits of `mask` lie strictly within `0 .. k - 1`!

### 5. Cost-Improving Bitwise Selector Rewriting (`src/greysynth/norm_peepholes.ml`, `src/greysynth/normalization.ml`)
- **Gap (`dev` example: `displaced-nonlinear-selectors`, `3f1080cdfdff1246_w64` `31 -> 27`, `bd399c9162d8df94_w64` `28 -> 27`):**
  - `B ^ (m & (A ^ B))` duplicates `B` while `(m & A) | ((~m) & B)` duplicates `m`; whenever `cost B > cost m + 1`, the `|`-form has strictly lower cost!
  - Similarly, `K ^ (((~m) & (K ^ A)) ^ (m & B)) == ((~m) & A) | (m & (K ^ B))` eliminates a duplicate occurrence of `K`!
- **General Fix (ZERO SMT — pure 3/4-variable `linear_mba_mod2w`!):**
  - Add a `bitwise_selector_candidate cost expression` (in `norm_nonlinear.ml` or `norm_peepholes.ml`, accepted via `Rewrite.accepts_compositional ~pass:"dag-bitwise-selector" ~equalities:[] ~linear_mba_equalities:[ expression, candidate ]`):
    1. Match `B ^ (m & (A ^ B))` (all commutations of outer `^`, `&`, and inner `^`): offer `(m & A) | ((~m) & B)` strictly when `cost candidate < cost expression`.
    2. Match `K ^ (((~m) & (K ^ A)) ^ (m & B))` (all commutations, plus `m`/`~m` swapped): offer `((~m) & A) | (m & (K ^ B))` (or `(m & A) | ((~m) & (K ^ B))`) strictly when `cost candidate < cost expression`.

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Add focused unit + independent proof-replay tests in `test/round89_test.ml` (registered in `test/dune`) covering all 5 groups (cofactor polynomial factoring, AC-tolerant low-zero bilinear nilpotence with `uext`/`xor_delta`, opposite-factor pullout + unary negation cleanup, bit-0 pushdown over `uext`/`sext`, and cost-improving bitwise selector rewriting).
3. Run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, `tigress_lvl_8__target_1016` <= 13, `msimba disjoint masks` <= 5, all tests green).
4. Run `audit_dataset.py` on `datasets/hard_cases/regression_smoke` -> `/tmp/r89-smoke/out.jsonl` (`62/62` proved, `0` refutations, `0` unknowns).
5. Run `audit_dataset.py` (`--workers 8`) on `datasets/leeky_v2/adapted/core_64` -> `/tmp/r89-v2-core64/out.jsonl` + `scripts/score_leeky_v2.py` -> `/tmp/r89-v2-core64-score.txt`:
   - **`660/660` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts.**
   - Target: new records on `mba-core-capabilities-v2` (up from `275/448 = 61.4% @ 1.5374x`, pushing `crossed-radix-phase-products` and `dyadic-norm-carry` off `0%` and lifting `displaced-nonlinear-selectors` & `order-three-dual-readouts`), `mba-oses-inspired-v2` (up from `92/190 = 48.4% @ 2.0904x`, breaking `50%+`!), and uninspected `core/val` (up from `70/124 = 56.5% @ 1.6541x`).
   - Do **NOT** inspect individual `core/val` cases.
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit (do NOT push; I will verify and push).
