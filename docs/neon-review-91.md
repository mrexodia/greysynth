# Neon Review — Round 91 (Leeky v2 Core Wave 8: AC-Tolerant Bilinear Nilpotence, `Uext`/`Sext` Low-k Pushdown & Zero-SMT Cofactor Polynomial Factoring)

## Round 90 Verification Summary (Pushed @ `1b636a0`)
- **Zero `src/proof/rewrite_proof.ml` edits** in `1b636a0`.
- **`make test`:** warning-clean build and full test suite passing (`round90_test` green).
- **Authoritative `r90-v2-typed64` (`208/208` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - `typed/mba-typed-boundaries-v2`: **`127/200` (`63.5%`, `fam-eq=60.2%`, `189/200` strict) @ `1.3870x`** (all-time record; up from R88 `120/200 @ 1.4283x` and R76 baseline `36/200 = 18.0% @ 2.0394x`; `typed-mixed-sort-arithmetic-projection` jumped `9/18 -> 14/18 = 77.8% @ 1.083x`, `typed-staggered-field-packing` `10/24 -> 12/24`).
  - `typed/mba-regression-v2`: **`8/8` (`100.0%`, `1.0000x`)**.
  - **Uninspected `typed/val` (aggregate-only):** **`29/47` (`61.7%`, `44/47` strict) @ `1.3439x`** (new all-time validation geomean record!).

---

## Round 91 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
This round is laser-focused on **3 concrete, 100% general algebraic passes** targeting our 3 largest remaining `0%` core families (`crossed-radix-phase-products` `0/18 @ 22.66x`, `dyadic-norm-carry` `0/8 @ 5.47x`, and `correlated-divided-difference` `0/8 @ 61.41x`), using **strictly `dev`-split cases** (`core/val` remains uninspected and aggregate-only).

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 91.**

### 1. Extend `low_zero_algebra_candidate`'s `bilinear ()` (`src/greysynth/norm_peepholes.ml:172-249`) for `xor_delta`, AC-Equivalent High Terms & Left-Associated Subtraction
- **Exact Gap (`dev` examples: `crossed-radix-phase-products`, `9bb55940444bda1b_w64` `113 -> 11` GT, `3aadd9e429f0bd8d_w64` `121 -> 12` GT):**
  - `bilinear ()` at `norm_peepholes.ml:172-249` ALREADY implements `truncated_product`, `base_matches`, and the O(1) nilpotent proof `((u ^ a) * (b ^ v)) - (term_a + term_b) == a * b`!
  - It misses `9bb55940444bda1b_w64` and `3aadd9e429f0bd8d_w64` for ONLY **3 tiny reasons**:
    1. **`xor_delta` form in `correction` (`norm_peepholes.ml:184-194`):** `delta` can be EITHER `(prime - delta_base)` OR **`u' + (-2) * (u' & delta_base)`** (or `u' - (2 * (u' & delta_base))`, all commutations of `+`, `*`, `&`!), which equals `(u' ^ delta_base) - delta_base` via a single 2-variable `linear_mba_mod2w` equality!
    2. **AC-equivalent `u'` / `v'` / `factor` (`norm_peepholes.ml:187-190`):** In `9bb55940444bda1b_w64`, `u` has `(lo(x2&x3) + lo(x4|x5)) * ...` while `u'` inside `delta` has `(lo(x4|x5) + lo(x2&x3)) * ...` (merely commuted `Plus`/`Mul`/`And`/`Or`/`Xor` subterms!).
       - Add a small memoized `canonical_ac` helper (sorting operands of `Plus | Mul | And | Or | Xor` by `E.compare`) and compare `canonical_ac` equality (`ac_same x y`).
       - Whenever `ac_same u' u` holds with `not (E.is_equal u' u)`, emit per-node canonicalization bridges (using `ring_mod2w` for `Plus`/`Mul` swaps and `linear_mba_mod2w` for `And`/`Or`/`Xor` swaps — NEVER a raw large SMT edge!) to connect `u'` to `u` in the proof!
       - Note: return `linear_mba_equalities` alongside `(equalities, ring_equalities)` from `low_zero_algebra_candidate` (updating its call sites in `normalization.ml:485` and `norm_probes.ml` to pass `~linear_mba_equalities`!).
    3. **Left-associated subtraction (`norm_peepholes.ml:231-235`):** Also match `((top_product - first) - second)` in addition to `top_product - (first + second)`.
  - **Self-check (mandatory):** Test on the exact `dev` expression of `crossed-radix-phase-products/9bb55940444bda1b_w64` and `3aadd9e429f0bd8d_w64` — confirm both collapse to `<= 12` nodes AND replay cleanly under `mba_proof` with `0` unknowns!

### 2. Descend `lowk_restrict_pushdown` Through `Uext` and `Sext` (`src/greysynth/norm_peepholes.ml:2100-2170`)
- **Exact Gap (`dev` examples: `dyadic-norm-carry`, `42b0b4b8d79c31a1_w64` `39 -> 31` GT, `470b59a2ae79429b_w64` `39 -> 31` GT):**
  - `0x1<64> & (uext(61) ((restrict(0,2) X) + ((0x4<3> * Y) + ...)))` and `0x1<64> & (sext(61) (... - (0x4<3> * Z)))` enter `lowk_restrict_pushdown` with `hi = 0` (`width = 1`), hit `Uext 61 child` / `Sext 61 child`, and immediately stop because `low node` has no `Uext`/`Sext` case!
- **General Fix (5-10 lines in `low node` at `norm_peepholes.ml:2100`):**
  - Add a case in `low node`:
    ```ocaml
    | E.Unary { f = (E.Uext _ | E.Sext _); x = child; _ } when E.sizeof child >= width ->
        let reduced =
          if E.sizeof child = width then child else E.restrict ~lo:0 ~hi child
        in
        smt lhs reduced;
        if E.sizeof child = width then child else low child
    ```
  - Also ensure that when `width = 1` and `low child` simplifies `0x4<3> * Y` to `0<1>` (`annihilated := true`), the rebuilt `uext(63) (low_result)` is strictly smaller (and check if `0x1<w> & X` vs `uext(w-1) (restrict(0,0) X)` collapses cleanly via `peepholes` so cost drops from 39 to <= 31!).
  - **Self-check (mandatory):** Test on `dev` case `dyadic-norm-carry/42b0b4b8d79c31a1_w64` and `470b59a2ae79429b_w64` — confirm `0x4<3> * ...` is completely eliminated and both drop to `<= 31` nodes with `proved_compositional`!

### 3. Zero-SMT Linear-Variable Cofactor Polynomial Factoring (`src/greysynth/norm_nonlinear.ml`, `src/greysynth/normalization.ml`)
- **Exact Gap (`dev` example: `correlated-divided-difference`, `1ef598042636cae4_w64` `67 -> 26` GT):**
  - Inside `1ef598042636cae4_w64`, the subexpression before `& (x0 + x4)` is an expanded degree-2 polynomial in atoms `x2, x4, (x2&x4), (x2&x3), (x0&x1)` with a negated product `~ ((x2 - (~ x4)) * (x0 & x1))`, which factors identically over $\mathbb{Z}/2^{64}\mathbb{Z}$ as `((x2 ^ x4) + 1) * ((x3 | (~x2)) - (x0 & x1))`.
- **General Algorithm (`cofactor_polynomial_factor_candidate cost expression`):**
  1. For `Plus`/`Minus` roots with `cost expression >= 12 && cost expression <= 1024` containing at least one `Mul`:
     - Bridge any `~X` appearing as an additive term or product factor (recursing through `Plus`/`Minus`/`Unary Minus`/`Mul`) into `(-X) - 1`, recording `( ~X, (-X) - 1 )` in `not_bridges` (`linear_mba_mod2w`).
     - Expand the bridged expression into a sparse multivariate polynomial `F(a_1, ..., a_k)` over $\mathbb{Z}/2^w\mathbb{Z}$ (treating non-`Plus/Minus/Mul/Cst` nodes as opaque atoms; cap `max_atoms = 12`, `max_degree = 3`, `max_monomials = 256`, `max_operations = 32_000`).
  2. For each atom `a_p` that appears to **maximum degree 1** in `F`:
     - Split `F = a_p * G + H` where `G` and `H` do not contain `a_p` and `G` has `>= 2` monomials.
     - Find a pivot monomial `(m_0, c_0)` in `G` whose coefficient `c_0` is **odd** (preferring highest degree in `G`), and compute `inv_c0 = Z.invert c_0 modulus`.
     - Run bounded multivariate division of `H` by `G` (up to `32` steps): while `H` has a monomial `(m, c)` divisible by `m_0` (picking highest-degree `m` first), let `q_coeff = (c * inv_c0) mod 2^w`, `q_mono = m / m_0`, add `(q_mono, q_coeff)` to `Q`, and subtract `q_coeff * q_mono * G` from `H`.
     - Let `R` be the remaining polynomial; now `F == G * (a_p + Q) + R` identically in $\mathbb{Z}/2^w\mathbb{Z}[a_1, \dots, a_k]$!
  3. Build ASTs `g_raw`, `q_raw` (for `a_p + Q`), `r_raw` (for `R`).
     - Try simplifying each of `g_raw`, `q_raw`, `r_raw` via `linear_candidates ~max_atoms:6 cost` (and if `g_raw` simplifies to `-g'` and `q_raw` simplifies to `-q'`, cancel signs `(-g') * (-q') -> g' * q'`, recording `(raw, simp)` in `linear_mba_equalities`!).
     - Assemble `candidate = if R = 0 then g_simp * q_simp else (g_simp * q_simp) + r_simp` (and `raw_factored = if R = 0 then g_raw * q_raw else (g_raw * q_raw) + r_raw`).
  4. Pick the smallest candidate with `cost candidate < cost expression` and accept via `Rewrite.accepts_compositional ~pass:"dag-cofactor-factor" ~equalities:[] ~linear_mba_equalities:(not_bridges @ factor_linears) ~ring_equalities:[ bridged_expr, raw_factored ]` (**ZERO SMT!**).
  - Wire into `dag_bottom_up_simplify` inside `if not minimal && expression_cost <= 16_384` (with a per-expression call budget `cofactor_calls < 24`)!
  - **Self-check (mandatory):** Test on `dev` case `correlated-divided-difference/1ef598042636cae4_w64` — confirm it collapses from `67` straight to `<= 26` GT with `proved_compositional`!

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Add `test/round91_test.ml` (registered in `test/dune`) with unit + independent `Rewrite_proof.verify` replay tests for ALL 3 passes, including real-scale tests matching the 3 `dev` targets (`9bb55940444bda1b_w64`, `42b0b4b8d79c31a1_w64`, `1ef598042636cae4_w64`).
3. Run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, `tigress_lvl_8__target_1016` <= 13, `msimba disjoint masks` <= 5, all tests green).
4. Run `audit_dataset.py` on `datasets/hard_cases/regression_smoke` -> `/tmp/r91-smoke/out.jsonl` (`62/62` proved, `0` refutations, `0` unknowns).
5. Run `audit_dataset.py` (`--workers 8`) on `datasets/leeky_v2/adapted/core_64` -> `/tmp/r91-v2-core64/out.jsonl` + `scripts/score_leeky_v2.py` -> `/tmp/r91-v2-core64-score.txt`:
   - **`660/660` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts.**
   - Target: **`crossed-radix-phase-products` off `0/18` (`>= 10/18`)**, **`dyadic-norm-carry` off `0/8` (`>= 4/8`)**, **`correlated-divided-difference` off `0/8`**, **`mba-core-capabilities-v2` >= `295/448` (`65.8%+`)**, **`mba-oses-inspired-v2` >= `95/190` (`50%+`)**, and new record on uninspected `core/val` (`> 71/124`, `< 1.60x`)!
   - Do **NOT** inspect individual `core/val` cases.
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit (do NOT push; I will verify and push).
