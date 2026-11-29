# Neon Review 87 — Leeky v2 Core Wave 6 (Boolean Factoring, Ring `(a*b)+a -> a*(b+1)` Factoring, & AC-Ordered Crossed-Radix)

## Context & Round 86 Audit (`1b3b2e8`, pushed to `origin/proof-coverage`)
- **Audit:** Zero `src/proof/rewrite_proof.ml` edits; warning-clean `make test` + `test/round86_test.ml`; `r86-smoke`: `62/62` strict, `57/58` exact, `0.8032x`, `0` refutations.
- **Round 86 `core_64` records (`660/660` proved, `0` refutations):**
  - `projected_limb_products`: **`14/39 -> 25/39 (64.1%, 1.143x)`** (`+11` exacts!).
  - `core/mba-core-capabilities-v2`: broke 60% (**`271/448 = 60.5%, 53.9% fam-eq, 1.5548x`**).
  - Uninspected `core/val`: new all-time record **`68/124 (54.8%, 1.8440x)`** (`124/124` strict).

## Objective (Round 87 — Leeky v2 Core Wave 6, ZERO `src/proof/rewrite_proof.ml` edits!)
Read-only `dev`-split forensics on `/tmp/r86-v2-core64/out.jsonl` found **three 100% general algebraic improvements** directly targeting **96 core cases** (`displaced-nonlinear-selectors` 39 cases, `threshold-xor-product-triangles` 39 cases, `crossed-radix-phase-products` 18 cases, plus `cyclic-controlled-exchange` 8 cases):

**Strict anti-overfitting rule:** NEVER inspect any `"val"` case in `datasets/leeky_v2/adapted/` or any case in v1 `heldout_balanced64/`. Report `"val"` in aggregate only via `scripts/score_leeky_v2.py`.

---

## Scope & Implementation Spec

### 1. Universal Boolean Distributivity / Common-Mask Factoring Peephole
**File:** `src/greysynth/norm_peepholes.ml`
**Targets:** `displaced-nonlinear-selectors` (`5/39 @ 5.20x`), `cyclic-controlled-exchange` (`0/8 @ 2.38x`)

In `peepholes` (`E.Binary { f; x; y; _ }`), add `boolean_factoring ()`:
- **Factor `&` out of `^` or `|`:**
  When `f = E.Xor || f = E.Or` and `x = E.Binary { f = E.And; x = a1; y = a2; _ }` and `y = E.Binary { f = E.And; x = b1; y = b2; _ }`:
  - Check all 4 pairings `(a1, b1)`, `(a1, b2)`, `(a2, b1)`, `(a2, b2)` with `same m1 m2` -> emit `[ E.binary E.And m1 (E.binary f other_a other_b) ]`!
  - (Also check associated 3-term `z ^ ((a & m) ^ (b & m))` automatically via bottom-up simplification!)
- **Factor `|` out of `&`:**
  When `f = E.And` and `x = E.Binary { f = E.Or; x = a1; y = a2; _ }` and `y = E.Binary { f = E.Or; x = b1; y = b2; _ }`:
  - Check all 4 pairings with `same m1 m2` -> emit `[ E.binary E.Or m1 (E.binary E.And other_a other_b) ]`!
- Strictly reduces cost whenever `cost m >= 1` (by `cost m + 1` nodes!), proved universally by `abstract_pair` in `0.2 ms`!
  Example (`displaced-nonlinear-selectors`): `B ^ ((A & M) ^ (M & B))` -> `B ^ (M & (A ^ B))` (saves `cost M + 1 = 10` nodes -> beats GT!).

### 2. Ring Common-Factor Pullout (`a * b ± a -> a * (b ± 1)` & `x + ((a * b) + y) -> a * (b + 1)`)
**Files:** `src/greysynth/norm_peepholes.ml` (or `norm_poly.ml`), `src/greysynth/normalization.ml`
**Targets:** `threshold-xor-product-triangles` (`9/39 @ 1.56x`, e.g., `1 + (((1 + p) * q) + p) -> (1 + p) * (1 + q)`)

Add a fast, zero-SMT `ring_factor_unit_candidate cost expression` (verified by `ring_equal` in `0.01 ms`, ZERO SMT!) wired into `dag_bottom_up_simplify` (on `E.Binary { f = (E.Plus | E.Minus); _ }` with `cost <= 512`) and `local_candidates` (`ring "ring-factor-unit"`):
- Flatten up to 8 signed additive terms of `expression`:
  1. **Direct `(a * b) ± a`:** If one term is `+(a * b)` (or `-(a * b)`) and another term is `+a` or `-a` (or `+b` / `-b`) with `cost a >= 3`:
     Replace the pair with `a * (b + 1)` / `a * (b - 1)` / `-(a * (b + 1))` / `-(a * (b - 1))` (checking `cost candidate < cost expression`)!
  2. **2-term sum factor `(x + y) * b + x + y`:**
     If one term is `+(a * b)` where `a = E.Binary { f = E.Plus; x = a1; y = a2; _ }` (or `E.Minus`) and the remaining additive terms contain BOTH `+a1` and `+a2` (or `+a1` and `-a2` for `E.Minus`, or negated signs for `-a`!):
     Replace the 3 terms `{a * b, a1, a2}` with `a * (b + 1)` (or `a * (b - 1)`)!
     Example (`threshold-xor-product-triangles`): `1 + (((1 + p) * q) + p)` has terms `[+1; +((1 + p) * q); +p]` -> `a = 1 + p` matches `+1` and `+p` -> **`(1 + p) * (q + 1)`** (cost `21 -> 15`, exact GT `51`, proved by `ring_equal` in `0.01 ms`!)!
  3. **2-factor product `(a * b) ± (a * c) -> a * (b ± c)`:**
     If two additive terms are `±(a * b)` and `±(a * c)` sharing a factor `a` with `cost a >= 3`:
     Replace the pair with `a * (b ± c)` (when `cost candidate < cost expression`, proved by `ring_equal` in `0.01 ms`!).

### 3. Fix Crossed-Radix AC Ordering & Commuted Factor Matching (`crossed-radix-phase-products` `0/18 @ 25.9x`)
**Files:** `src/greysynth/norm_peepholes.ml`, `src/greysynth/normalization.ml`

In Round 86, `dag-low-zero-algebra` ALREADY fired 6x on `9bb55940444bda1b_w64` and simplified the second correction term `lo32(A) * ((B ^ V) - B) -> A * ((B ^ V) - B)`. It missed the first term and final bilinear cancellation for two simple reasons:
1. In `normalization.ml` (`dag_bottom_up_simplify`), `dag-bitwise-ac` ran **AFTER** `dag-peephole-pre-ring` and `dag-low-zero-algebra` — so `U` appeared as `H1 * 2^32` in `top_product` and `2^32 * H1` in the correction term (and `lo32(x2&x3) + lo32(x4|x5)` vs `lo32(x4|x5) + lo32(x2&x3)`), preventing `E.is_equal` from matching `ap` and `ap2`!
   - **Fix:** Run `dag-bitwise-ac` (or canonical AC sorting on `Plus`/`Mul`/`And`/`Or`/`Xor` when `cost <= 512`) **BEFORE** `dag-peephole-pre-ring` and `dag-low-zero-algebra` (and keep `dag-peephole-pre-ring` + `dag-low-zero-algebra` right after it)!
2. In `low_zero_algebra_candidate` (`norm_peepholes.ml`):
   - In `xor_delta` / `truncated_product` / `bilinear`:
     - Recognize `u + (-2) * (u & a)` and `u - 2 * (u & a)` directly as a delta equivalent to `(u ^ a) - a` (bridging with the 1-line `abstract_pair` SMT edge `(delta_raw, (u ^ a) - a)` so `truncated_product` and `bilinear` fire even if `xor_delta` didn't run on the child yet!).
     - In `bilinear ()`, when comparing `ap` (`u ^ a`) with `ap2` (`u2 ^ a2`) (or `bp` with `bp2`), allow `u` and `u2` to be **ring-equivalent** (e.g. `H1 * 2^32` vs `2^32 * H1` with commuted `+`/`*`) by checking `E.is_equal u u2 || Option.is_some (ring_polynomial_diff_zero u u2)` — or simply checking `same_ac u u2` (modulo `Plus`/`Mul`/`And`/`Or`/`Xor` commutativity) and emitting a `ring_equalities` edge `(u, u2)` (or SMT edge if bitwise-commuted) when `not (E.is_equal u u2)`!
   - Test on the **actual** `9bb55940444bda1b_w64`-style expression where `H1` has commuted `lo32(x2&x3) + lo32(x4|x5)` vs `lo32(x4|x5) + lo32(x2&x3)` and `H1 * 2^32` vs `2^32 * H1`!

---

## Verification & Acceptance Gates
1. **ZERO changes to `src/proof/rewrite_proof.ml`!**
2. Add `test/round87_test.ml` testing all 3 items end-to-end with independent `P.verify` certificate replay:
   - `boolean_factoring` on `B ^ ((A & M) ^ (M & B)) -> B ^ (M & (A ^ B))`,
   - `ring_factor_unit_candidate` on `1 + (((1 + p) * q) + p) -> (1 + p) * (1 + q)` (ZERO SMT!),
   - Commuted crossed-radix `9bb55940444bda1b_w64`-style expression (`H1 * 2^32` vs `2^32 * H1`, commuted `+` inside `H1`, and `U + (-2)*(U & A)`) collapsing to `(x2 & x3) ^ ((x4 | x5) * (x0 * x1))` (`cost <= 11`)!
3. Full warning-clean `make test` MUST pass 100%.
4. **Smoke Regression Gate (`--workers 8`):**
   - Audit `datasets/hard_cases/regression_smoke` -> `/tmp/r87-smoke/out.jsonl`.
   - Must hold: `62/62` proved, `0` refutations, `0` timeouts, `62/62` strict, `>= 57/58` exact, `<= 0.805x`.
5. **Leeky v2 `core_64` Benchmark (`--workers 8`):**
   - Audit `datasets/leeky_v2/adapted/core_64` (`660` cases) -> `/tmp/r87-v2-core64/out.jsonl`.
   - Score with `python3 scripts/score_leeky_v2.py /tmp/r87-v2-core64/out.jsonl` -> `/tmp/r87-v2-core64-score.txt`.
   - Verify `660/660` proved, **`0` refutations**, big gains across `displaced-nonlinear-selectors`, `threshold-xor-product-triangles`, `crossed-radix-phase-products`, `mba-core-capabilities-v2`, and aggregate-only `core/val`!
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage`.
