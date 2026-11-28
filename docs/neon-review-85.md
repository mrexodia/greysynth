# Neon Review 85 — Leeky v2 Core Wave 5 (Fix Mask-Bridge Edge & Commuted Bilinear Crossed-Radix + General Additive Boolean-Pair Combiner)

## Context & Round 84 Audit
- **Round 84 (audited & pushed to `origin/proof-coverage`):** ZERO `src/proof/rewrite_proof.ml` edits; warning-clean `make test` + `test/round84_test.ml`; `r84-smoke`: `62/62` proved, `0` refutations, `62/62` strict, `57/58` exact, `0.8032x`.
- **Round 84 `core_64` win (`660/660` proved, `0` refutations):**
  - `order-three-dual-readouts`: **`0/18 (37.2x) -> 6/18 (33.3%) at 7.027x`** (`>5x` geomean compression!).
  - `core/mba-core-capabilities-v2`: new record **`266/448 (59.4%, 53.4% fam-eq)` at `1.5636x`** (vs R76 `251/448 @ 1.7104x`).
  - `core/mba-oses-inspired-v2`: `79/190 (41.6%, 38.0% fam-eq)` at `2.7083x` (`oses-skew-cube-product-differences` `8/18 = 44.4%`).
  - Uninspected `core/val`: new best geomean **`65/124 (52.4%)` at `1.8702x`** (vs R76 `2.5245x`).

## Objective (Round 85 — Leeky v2 Core Wave 5, ZERO `src/proof/rewrite_proof.ml` edits!)
Audit of Round 84's diff + `dev`-only forensics on `/tmp/r84-v2-core64/out.jsonl` revealed **two surgical, high-yield fixes**:

1. **Two 2-line bugs in `low_zero_mask_proof` & `bilinear ()` (`src/greysynth/norm_peepholes.ml`) that kept `crossed-radix-phase-products` at `0/18 @ 24.2x`:**
   - **Bug A (`low_zero_mask_proof` XOR-delta branch):**
     Round 84 emitted `[ value, commuted; commuted, masked node ]` where `commuted = (y ^ (mask & u)) - y` (masked `u`) while `masked node = mask & ((u ^ y) - y)` (UNMASKED `u`!). `abstract_pair` then abstracted `u -> $v0`, making the SMT edge `($v1 ^ (mask & $v0)) - $v1 == mask & (($v0 ^ $v1) - $v1)` **FALSE (SAT)**!
     **Fix:** Emit `[ value, commuted; commuted, masked commuted ]` (or simply `[ value, masked value ]` directly matching `node`'s exact `Xor` operand order: if `x = E.Binary { f = E.Xor; x = first; y = second; _ }` where `first = u` then `value = (masked u ^ y) - y`, else if `second = u` then `value = (y ^ masked u) - y`, and emit `edges @ [ value, masked value ]`!). Because `edges` already proves `u == masked u`, congruence closure derives `node == value == masked value == masked node` — and EVERY SMT edge proves in `< 0.5 ms`!
   - **Bug B (`bilinear ()` in `low_zero_algebra_candidate`):**
     Round 84 only matched the single uncommuted order `(u ^ a) * (v ^ b) - (a * ((v ^ b) - b) + b * ((u ^ a) - a))`, whereas real expressions have commuted `Xor` (`b ^ v` instead of `v ^ b`), commuted `+` (`b * ((u ^ a) - a) + a * ((b ^ v) - b)`), and commuted `*` (`((v ^ b) - b) * a`)!
     **Fix:** Match all commutations of `Xor`, `*`, and `+` in `bilinear ()` (reusing the exact `xor_parts` / `correction` pattern, checking `same` on `a, b, a_prime, b_prime`!), AND also allow `lo_k(a)` / `lo_k(b)` if `truncated_product` didn't fire yet (though fixing Bug A makes `truncated_product` fire first!).

2. **General Additive Boolean-Pair Combiner (`boolean_pair_sum_candidate`) for Arbitrary Nonlinear Operands (`order-three-dual-readouts` `6/18 -> ~18/18`):**
   - **Root cause:** The remaining `order-three-dual-readouts` dev misses contain `((x0 * x1) & (x2 ^ x3)) + (Z + ((x0 * x1) | (x2 ^ x3)))` and `((x4 * x5) & (x6 | x7)) + ((x4 * x5) | (x6 | x7))`. Because `a = x0 * x1` is **nonlinear**, `linear_candidates` / `partial_linear_sum_candidate` cannot touch `(a & b)` or `(a | b)`, and `associated_boolean_sum` only looked 1 level deep in `+`!
   - **Fix (100% general, ZERO SMT, pure `ring_equalities` + `linear_mba_equalities`!):**
     Add `boolean_pair_sum_candidate cost expression` (in `src/greysynth/norm_nonlinear.ml` or `norm_peepholes.ml`, wired into `dag_bottom_up_simplify` right before `ring_not_bridge_candidate` on `E.Binary { f = (E.Plus | E.Minus); _ }` with `cost <= 1024`):
     - Flatten the additive spine (`Plus`, `Minus`, unary `Minus`) up to `32` signed terms `(sign, term)` (where `sign = true` for `+term`, `false` for `-term`).
     - Index bitwise binary terms `(E.And | E.Or | E.Xor)` by canonical unordered operand pair `(min_ab, max_ab)` using `E.compare`.
     - If any canonical pair `(a, b)` has two terms in the additive spine matching any of the fundamental 2-operand Boolean-arithmetic identities (for ARBITRARY `a, b`, even nonlinear!):
       1. `+(a & b)` and `+(a | b)` -> replace pair with `+(a + b)` (`ring` group edge + `linear_mba` edge `((a & b) + (a | b), a + b)`!)
       2. `-(a & b)` and `-(a | b)` -> replace pair with `-(a + b)` (`linear_mba` edge `((-(a & b)) + (-(a | b)), -(a + b))`!)
       3. `+(a | b)` and `-(a & b)` -> replace pair with `+(a ^ b)` (`linear_mba` edge `((a | b) - (a & b), a ^ b)`!)
       4. `-(a | b)` and `+(a & b)` -> replace pair with `-(a ^ b)`
       5. `+(a & b)` and `+(a ^ b)` -> replace pair with `+(a | b)`
       6. `-(a & b)` and `-(a ^ b)` -> replace pair with `-(a | b)`
       7. `+(a | b)` and `-(a ^ b)` -> replace pair with `+(a & b)`
       8. `-(a | b)` and `+(a ^ b)` -> replace pair with `-(a & b)`
     - Repeat greedily across disjoint matched pairs in one pass, rebuild the sum `candidate`, and emit:
       - `ring_equalities = [ expression, grouped_sum ]` (proving flattening/reassociation of the additive spine in `ring_equal`, O(1)!)
       - `linear_mba_equalities = [ pair_lhs_i, pair_rhs_i; ... ]` (each a 2-atom linear MBA where `a, b` are treated as opaque variables in `linear_mba_mod2w` — 4 truth-table rows = **0.01 ms**, ZERO SMT!)
     - Accept when `cost candidate < cost expression` (verified by `Rewrite.accepts_compositional ~pass:"dag-boolean-pair-sum"`!).
     - Also check `Rewrite_proof.linear_mba_equal` on opaque nonlinear `a = x4 * x5, b = x6 | x7`: since `linear_mba_mod2w` treats any non-linear/non-bitwise/Mul subterm (`x4 * x5`) as an opaque atom, `((x4*x5) & (x6|x7)) + ((x4*x5) | (x6|x7)) == (x4*x5) + (x6|x7)` is proved in **4 truth-table rows** with ZERO SMT!!

**Strict anti-overfitting rule:** NEVER inspect any `"val"` case in `datasets/leeky_v2/adapted/` or any case in v1 `heldout_balanced64/`. Report `"val"` in aggregate only via `scripts/score_leeky_v2.py`.

---

## Verification & Acceptance Gates
1. **ZERO changes to `src/proof/rewrite_proof.ml`!**
2. Add `test/round85_test.ml` testing:
   - `low_zero_algebra_candidate` on commuted `((2^32 * H1) ^ A) * (B ^ (2^32 * H2)) - (lo32(B)*((2^32*H1 ^ A)-A) + lo32(A)*((B ^ 2^32*H2)-B))` where `H1, H2` contain 64-bit multiplications (must collapse to `A * B` with independent certificate replay!),
   - `boolean_pair_sum_candidate` on deep additive sums containing `((x0*x1) & (x2^x3)) + (Z + (1 + ((x0*x1) | (x2^x3))))` (must collapse `(a & b) + (a | b) -> a + b` with ZERO SMT and independent certificate replay!).
3. Full warning-clean `make test` MUST pass 100%.
4. **Smoke Regression Gate (`--workers 8`):**
   - Audit `datasets/hard_cases/regression_smoke` -> `/tmp/r85-smoke/out.jsonl`.
   - Must hold: `62/62` proved, `0` refutations, `0` timeouts, `62/62` strict, `>= 57/58` exact, `<= 0.805x`.
5. **Leeky v2 `core_64` Benchmark (`--workers 8`):**
   - Audit `datasets/leeky_v2/adapted/core_64` (`660` cases) -> `/tmp/r85-v2-core64/out.jsonl`.
   - Score with `python3 scripts/score_leeky_v2.py /tmp/r85-v2-core64/out.jsonl` -> `/tmp/r85-v2-core64-score.txt`.
   - Verify `660/660` proved, **`0` refutations**, massive jumps on `crossed-radix-phase-products` (`0/18 -> ~18/18`!), `order-three-dual-readouts` (`6/18 -> ~18/18`!), `mba-core-capabilities-v2`, and aggregate-only `core/val`!
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage`.
