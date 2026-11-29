# Round 105 Spec — Polynomial Divided-Difference Cancellation, 2-Adic Conjugate Powers & High-Mask Complement Cleanup

## Goal
Land three general, width-polymorphic algebraic engines (with **ZERO `src/proof/rewrite_proof.ml` edits**):
1. **Compound-Borrow Complement Unification + Repeated-Subtree-Opaque Ring Polynomial Cancellation** (targets `correlated-divided-difference`, currently `0/8` @ `109.6x` geomean — the #1 remaining geomean drag in the benchmark!).
2. **2-Adic Conjugate-Pair Nilpotent Collapse + Narrow-Width Carmichael Power Reduction** (targets `dyadic-norm-carry`, currently `4/8` @ `3.73x`).
3. **Arithmetic-Complement Unification in `high_mask_ideal_cancel_candidate` + Distributive Ring Factoring** (targets the remaining `13/39` cases of `oses-dyadic-quotient-products`, currently `26/39` @ `1.78x`).

---

## Component 105A: Compound-Borrow Complement Unification & Repeated-Subtree-Opaque Ring Polynomial Normalizer

### Part 1: Generalizing `compound_borrow_candidate` (`norm_nonlinear.ml`)
Currently `compound_borrow_candidate` handles `(A ^ B) - 2 * (A & (~B)) -> B - A` (and `(A ^ B) + (-2) * (A & (~B))`) only when `A` and `B` match syntactically and `~B` is literally `E.Unary { f = E.Not; x = B }`.
Generalize it cleanly (100% zero-SMT via `linear_mba_mod2w` + `ring_mod2w`):
- **Complement-of-difference matching:** When `B` is `X - Y` (or `X + (-Y)`), recognize `(~X) + Y` (and `Y + (~X)`, and `(~X) - (-Y)`) as `~B`! Bridge via a 2-atom zero-SMT `linear_mba_mod2w` edge `((~X) + Y, ~(X - Y))`.
- **Also handle `X + Y - Z` / `((~X) + Z) - Y`:** If `B` is a multi-term ring sum `T_1 + ... + T_k` and `C` is a ring sum with `~T_1` plus the negated remaining terms (`B + C == -1` checked via `Rewrite.samples_agree (B + C) (-1)` + `linear_mba_mod2w`/`ring_mod2w` bridge `(C, ~B)`), treat `C` as `~B`!
- **Ring/AC/complement matching for `A` vs `A'` and `B` vs `B'`:** Allow `A` and `A'` (inside `A ^ B` vs `A' & ~B`) to differ by ring reassociation/commutation or `(~a) ^ b` vs `~(a ^ b)` (`Rewrite.samples_agree A A'` certified by `ring_mod2w` / `linear_mba_mod2w`), and raise any size cap on `compound_borrow_candidate` so `cost <= 8192` expressions are handled!

### Part 2: Repeated-Subtree-Opaque Ring Polynomial Normalizer (`opaque_ring_polynomial_candidate` in `norm_poly.ml` / `normalization.ml`)
When an additive/multiplicative expression (`E.Plus | E.Minus | E.Mul`, `cost 16..8192`, e.g. `B - A = (P(U + V) - P(U)) - Q * V`) exceeds `ring_polynomial_candidate`'s atom/monomial budget because large shared subexpressions (`U`, `V`, `C_1`, `C_2`, ...) are expanded all the way to leaves:
1. **Normalize shared sub-identities first:** Canonicalize `(~a) ^ b` vs `~(a ^ b)` (e.g. `(~x4) ^ x1` vs `~(x1 ^ x4)`) and AC-canonicalize repeated `And`/`Or`/`Xor` leaves so identical opaque atoms share one AST node (bridged via zero-SMT `linear_mba_mod2w`).
2. **Repeated-subtree opaque boundary (mirroring `ring_equal`'s `strategy_a` in `rewrite_proof.ml`!):**
   - Count occurrences of every non-leaf subterm inside the ring skeleton (`+`, `-`, unary `-`, `*`).
   - Treat any non-root subterm `S` with `cost S >= 3` and `count S >= 2` that is either non-ring (`&`, `|`, `^`, `~`, etc.) OR an additive subtree (`+`/`-`) whose descendants have no higher occurrence count (`max_descendant S <= count S`) as an **opaque polynomial variable** — UNLESS expanding `S` is needed because `S` itself is a linear combination of OTHER repeated atoms (specifically: if `S = U + V` where BOTH `U` and `V` appear independently elsewhere in the DAG, **expand `S` into `U + V`** while keeping `U` and `V` opaque!!).
   - **Why this rule is universal & exact:** In `P(U + V) - P(U) - Q(U, V) * V`, `U` appears independently (in `P(U)` and `Q`), `V` appears independently (as the outer multiplier `* V`), and `W = U + V` is a sum of two already-present opaque atoms `U` and `V` — so expanding `W -> U + V` and `2*U + V -> 2*U + V` while keeping `U`, `V`, and all bitwise coefficients `C_i` opaque yields a tiny polynomial in `{U, V, C_1, ...}` (`<= 64` monomials!) whose degree 2–5 terms cancel identically to `0`!
3. **Zero-SMT Proof Certificate:**
   - Emit the simplified polynomial (re-factored if it has a common factor `V * K`) and certify via `~equalities:[] ~linear_mba_equalities ~ring_equalities:[ normalized_source, candidate ]`! Note that `ring_equal` in `src/proof/rewrite_proof.ml` ALREADY supports up to `4096` monomials, `200_000` ops, AND `strategy_a`/`strategy_b` repeated-subtree abstraction — zero proof-kernel edits needed!

---

## Component 105B: 2-Adic Conjugate-Pair Nilpotent Collapse & Narrow-Width Carmichael Power Reduction
For `dyadic-norm-carry` (`04d84dbe13240940_w64` `171 -> <= 29`, `ad7df161777c97c0_w64` `617 -> <= 31`) and any narrow-width 2-adic power obfuscation:

1. **Raise `lowk_restrict_homomorphism_candidate` cost cap for narrow low-bit masks:**
   - In `normalization.ml`, when the root is `And (Cst low_mask, expr)` (or `And (expr, Cst low_mask)`) with `low_mask = (1 << k) - 1` and `1 <= k <= 8`, allow `cost !current <= 1024` (up from `256`) so `(... 8-factor product ...) & 0x1f` lowers cleanly to `uext(w - k) (restrict(0, k-1) ...)`!
2. **Conjugate-Pair Nilpotent Product Collapse (`conjugate_nilpotent_product_candidate` in `norm_nonlinear.ml`):**
   - On any `E.Mul` product (`cost >= 12`, `cost <= 2048`), flatten all multiplicative factors `F_1 * ... * F_m` (`m <= 16`).
   - Decompose each factor `F_i` into `(base_i, ideal_i)` where `F_i = base_i + ideal_i` (or `base_i - ideal_i`) and `2 * low_zero_bits ideal_i >= width` (e.g., at `w = 5`, `0x08<5> * N` and `0x18<5> * N = -(0x08<5> * N)` both have `low_zero_bits = 3`, `3 + 3 = 6 >= 5`!).
   - Pair up any two factors `F_i, F_j` with `ac_same base_i base_j` and `ideal_i + ideal_j == 0 mod 2^w` (checked via `ring_mod2w` / constant negation `c1 + c2 == 0 mod 2^w`!):
     `F_i * F_j = (S + I) * (S - I) == S * S`!
   - Replace each matched conjugate pair `(F_i, F_j)` by `S * S` and certify the whole product rewrite via **ONE zero-SMT `ring_mod2w` edge** (when `I = c * N` with `c^2 == 0 mod 2^w`, `ring_mod2w` proves `(S + c*N)*(S - c*N) = S*S` in `< 1 ms` with ZERO SMT!! For non-constant-scaled ideals `I`, use `low_zero_mask_proof` + `nilpotent` bridge + `ring_mod2w`).
3. **Narrow-Width Carmichael Power Reduction (`carmichael_parity_power_candidate` in `norm_peepholes.ml` / `norm_poly.ml`):**
   - For any narrow bitwidth `4 <= w <= 8`, Carmichael's theorem gives `λ(2^w) = 2^(w - 2) >= w`:
     - If `S` is even, `2^(w-2) >= w` implies `S^(2^(w-2)) ≡ 0 (mod 2^w)`.
     - If `S` is odd, `S^(2^(w-2)) ≡ 1 (mod 2^w)`.
     - Therefore **`S^(2^(w-2)) == uext(w - 1) (restrict(0, 0) S)`** (equivalently `S & 1`) for EVERY `w`-bit integer `S`!
   - More generally, if a `w`-bit `E.Mul` tree (`4 <= w <= 8`) flattens into `k` identical copies of `S` with `k >= w` and `k mod (2^(w-2)) = 0` (e.g., `S^8` at `w=5`, `S^4` at `w=4`, `S^16` at `w=6`), reduce `S^k -> uext(w - 1) (restrict(0, 0) S)` (or `S & 1`, whichever is smaller / matches surrounding `uext`).
   - Certify via ONE 1-variable abstract SMT edge (or `poly_mod2w` for `S^k -> S & 1` — note `abstract_pair` abstracts `S -> $0` and Bitwuzla proves `($0^8) == uext(4)(restrict(0,0) $0)` at 5-bit width in `< 1 ms`!).

---

## Component 105C: High-Mask Complement Unification & Distributive Ring Factoring (for Remaining `oses-dyadic-quotient-products`)
1. **Arithmetic-Complement Unification inside `high_mask_ideal_cancel_candidate` (`norm_nonlinear.ml`):**
   - Before comparing `lbase` and `rbase`, canonicalize `(~a) - b -> ~(a + b)` and `(~a) + b -> ~(a - b)` (just like `disjoint_mask_selector_candidate`!) and collect the zero-SMT `linear_mba_mod2w` bridges!
   - Immediately unifies `((~x4) - x6) | x4` with `(~(x4 + x6)) | x4` in `7b5c7fdb9a2b1175_w64` (`116 -> <= 28`) and all similar `oses-dyadic-quotient-products` cases!
2. **Distributive Ring Factoring (`common_factor_ring_cancel_candidate` / `ring_rectangle_factor_candidate`):**
   - In `296f1795f3169170_w64` (`28 -> 22`): `((x0 * x5) + (x0 * x3)) - ((x3 + x5) * Y)` -> factor `x0 * x5 + x0 * x3 -> x0 * (x3 + x5)`, then factor `(x3 + x5) * (x0 - Y)` (zero-SMT `ring_mod2w`, saves 6 nodes!).
   - In general, whenever `A * B + A * C` appears inside a larger sum/difference, factoring `A * (B + C)` exposes `(B + C)` for `common_factor_ring_cancel_candidate`!

---

## Mandatory Guardrails & Verification Plan
- **ZERO edits to `src/proof/rewrite_proof.ml`!**
- **100% general, width-polymorphic algebra** — no hardcoded constants, bitwidths, variable names, or benchmark patterns.
- **Fast dev loop (per `AGENTS.md`):**
  1. Add focused unit + width-polymorphic (`w5/w8/w16/w32/w64`) tests in `test/round105_test.ml` covering 105A (compound-borrow with `(~X)+Y`, repeated-subtree-opaque divided-difference polynomial cancellation), 105B (conjugate-pair nilpotent collapse + Carmichael parity power at `w=4,5,6` + negative test at `w=3` where `2^(3-2)=2 < 3` does NOT hold!), and 105C (complement-unified high-mask cancellation + distributive ring factoring).
  2. Run `make test-fast` (~11s) + targeted `"dev"`-only self-checks on these 8 dev cases:
     - `correlated-divided-difference`: `9806e1b1b2a14efe_w64` (`1203 -> <= 24`), `95974251e66846fb_w64` (`1243 -> <= 26`) + 2 other `"dev"` cases of `correlated-divided-difference`.
     - `dyadic-norm-carry`: `04d84dbe13240940_w64` (`171 -> <= 29`), `ad7df161777c97c0_w64` (`617 -> <= 31`).
     - `oses-dyadic-quotient-products`: `7b5c7fdb9a2b1175_w64` (`116 -> <= 28`), `296f1795f3169170_w64` (`28 -> <= 22`).
  3. Run full `DUNE_CONFIG__JOBS=1 make test` (warning-clean).
  4. Run proof-first audits (`--workers 8 --proof-first --ground-truth-costs-only`):
     - `regression_smoke` (`/tmp/r105-smoke/out.jsonl`, expect `62/62` proved, `0` ref/U/E/T, `<= 0.790x`)
     - `datasets/leeky_v2/adapted/core_64` (`/tmp/r105-v2-core64/out.jsonl`, expect `660/660` proved, `0` ref/U/E/T, big jumps in `correlated-divided-difference`, `dyadic-norm-carry`, `oses-dyadic-quotient-products`, OSES geomean, and aggregate `core/val` — **NEVER inspect individual `"val"` cases!**).
  5. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly (leave pushing to me after review).
