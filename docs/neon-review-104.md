# Round 104 Spec — Engine 2: General 2-Adic / Square-Zero Ideal & Dual-Number Ring Engine over Z/(2^w)

## Goal
Build **Engine 2**, a general, width-polymorphic 2-adic / dual-number nilpotent ring normalizer over `Z / 2^w Z` exploiting square-zero ideals `I_k = (2^k)` (`2k >= w`, so `I_k * I_k = 0 mod 2^w`) and no-carry high-mask distribution — certified cleanly via existing `low_zero_mask_proof`, `ring_mod2w`, `linear_mba_mod2w`, and tiny 1-to-2-variable abstract SMT bridges (**ZERO `src/proof/rewrite_proof.ml` edits**).

Target structural failure modes (from `"dev"`-only forensics of `r103-v2-core64`):
- `oses-dyadic-quotient-products` (`15/39` exact, `3.04x` geomean — 19 remaining `"dev"` cases)
- `crossed-radix-phase-products` (`7/18` exact, `9.86x` geomean — 9 remaining `"dev"` cases)
- `dyadic-norm-carry` (`4/8` exact, `3.68x` geomean — 2 remaining `"dev"` cases)
- Any general 2-adic / Hensel-lifted / OSES modular-perturbation MBA at any bitwidth (`2/8/16/32/64/128`).

---

## Component 2A: Universal No-Carry High-Mask Distribution (`high_mask_ideal_cancel_candidate`)
For any width `w`, any `1 <= k < w`, `hi_mask = top_mask w k` (top `w - k` bits = 1, low `k` bits = 0), and any ideal element `I` with `low_zero_bits I >= k`:
Because `I` has zero low `k` bits, adding or subtracting `I` produces **zero carry/borrow** out of bit `k - 1`. Therefore:
- `hi_mask & (X + I) == (hi_mask & X) + I`
- `hi_mask & (I + X) == (hi_mask & X) + I`
- `hi_mask & (X - I) == (hi_mask & X) - I`

Immediate structural consequences:
1. **Masked-Sum Difference Annihilation (any additive expression):**
   - `(hi_mask & X) - (hi_mask & (X + I)) -> -I`
   - `(hi_mask & (X + I)) - (hi_mask & X) -> I`
   - `(hi_mask & X) - (hi_mask & (X - I)) -> I`
   - `(hi_mask & (X - I)) - (hi_mask & X) -> -I`
   - Match `X` up to AC/ring equivalence (e.g., `X + I` vs `I + X`, or nested `((A + B) + I)` vs `(A + B)`).
2. **Proof Certificate (ZERO proof-kernel edits):**
   - `low_zero_mask_proof I k` proves `I = hi_mask & I`.
   - One 2-variable abstract SMT edge `(hi_mask & (X + (hi_mask & I)), (hi_mask & X) + (hi_mask & I))` (where `abstract_pair` abstracts `X -> $0`, `I -> $1`, proved by Bitwuzla in `< 1 ms`!).
   - `ring_mod2w` finishes `(hi_mask & X) - ((hi_mask & X) + I) = -I`.
3. **Why this unlocks `oses-dyadic-quotient-products`:**
   In `060906593e7a5a18_w64`, `0af396bf7dec0fc1_w64`, `28d26be71fc40e8c_w64`, `dcc59f7ce86910ba_w64`, `e276a4aa23ec6288_w64`, `7b5c7fdb9a2b1175_w64`, `5365bfe63fc72893_w64`, `d053c396c56419c5_w64`, eliminating `(hi_mask & X) - (hi_mask & (X + 2^(w/2)*H*B*C))` to `-(2^(w/2)*H*B*C)` immediately lets `ring_mod2w` cancel the high-half perturbation in `((A + 2^(w/2)*H) * B * C)`, collapsing `100–263` nodes directly to `A * B * C` (`21–31` nodes)!

---

## Component 2B: General Dual-Number Product Linearization & Additive Complement Cancellation over `I_k`
In `Z / 2^w Z`, any pair of elements `I_1 ∈ I_{k1}`, `I_2 ∈ I_{k2}` with `k1 + k2 >= w` satisfies `I_1 * I_2 = 0 mod 2^w`.

1. **Dual-Number Product Decomposition (`dual_number_product_cancel_candidate`):**
   - Decompose any additive factor `F_j` into `(base_j, ideal_j)` where `F_j = base_j + ideal_j` (with `low_zero_bits ideal_j >= k_j`, `k_j >= (w + 1) / 2`, so every `ideal_i * ideal_j = 0 mod 2^w`).
   - For any product `P = F_1 * ... * F_m` (`2 <= m <= 4`) where at least 2 factors have non-zero `ideal_j`:
     $$\prod_{j=1}^m (B_j + I_j) \equiv \left(\prod_{j=1}^m B_j\right) + \sum_{r=1}^m I_r \prod_{j \neq r} B_j \pmod{2^w}$$
   - **Anti-bloat rule:** Emit the linearized form ONLY when:
     - Inside an enclosing additive expression `P + rest` (or `P - rest`), one or more linearized ideal terms `I_r * prod_{j!=r} B_j` cancel against `rest` via `ring_mod2w` (giving strictly smaller cost — e.g. `26beca3dc33cc058_w64`: `263 -> <= 30`!), OR
     - All ideal cross-terms vanish leaving strictly smaller cost (e.g., inside `04d84dbe13240940_w64` 5-bit `uext(59)(...)` where `0x18<5> ∈ I_3`, `3 + 3 >= 5`!).
   - **Proof Certificate:** `low_zero_mask_proof` on each `I_j` + `nilpotent` zero bridges `(hi_mask & I_a) * (hi_mask & I_b) = 0 * (I_a + I_b)` (abstracted to 2 vars, `< 1 ms`) + `ring_mod2w`!

2. **Additive Linear-MBA Complement Cancellation on Ideal-Scaled / Shared-Factor Terms:**
   - In an additive expression containing `(P + I) * A + I' * B` (or `I * A + I * B`, with `I = 2^k * H` or any shared factor `H` where `A` and `B` are linear-MBA complements `A + B == 0`, e.g., `A = 1 + ((2 | x3) ^ x5)` and `B = ((~2) & (~x3)) ^ x5 = ~((2 | x3) ^ x5) = -A`!):
   - Recognize shared product factors `H` across additive terms, check `A + B == 0` via **zero-SMT `linear_mba_mod2w`** (or `semilinear_mba_mod2w` for constant-mask complements like `~(2 | x3) = (~2) & (~x3)`!), and cancel `H * A + H * B -> 0` (leaving `P * A`!).
   - **Proof Certificate:** `semilinear_mba_mod2w` / `linear_mba_mod2w` edge `(A + B, 0)` (or `(B, -A)`) + `ring_mod2w` — **100% ZERO-SMT!**
   - Immediately solves `e3deb9de8cd37044_w64` (`78 -> <= 31`) and any OSES complement-cancellation variant!

---

## Component 2C: Memoized & Generalized `low_zero_algebra_candidate` (for `crossed-radix-phase-products`)
Upgrade `low_zero_bits`, `low_zero_mask_proof`, and `low_zero_algebra_candidate` in `src/greysynth/norm_peepholes.ml`:

1. **Memoize `ac_canonical` and `low_zero_bits` (`Nodes.t` per invocation) + raise depth cap `6 -> 12`:**
   - Currently `ac_canonical` in `bilinear ()` is unmemoized and causes exponential DAG traversal on repeated `Q1`/`Q2` subtrees in `02d62080d2b8c96a_w64`, `54a2f25a62cb0fff_w64`, `3dac67fe5d6113be_w64`, `1a9ee7990d5f56ad_w64`!
   - Memoizing `ac_canonical` + `low_zero_bits` makes it `O(|DAG|)` (`< 1 ms`) so `bilinear ()` fires cleanly well inside the 5s budget!
   - Also check why `02d62080d2b8c96a_w64` (`((Q1 ^ A) * (B ^ Q2)) - (((B ^ Q2) - B) * A + ((Q1 ^ A) - A) * B)`) didn't match or timed out in `dag_bottom_up_simplify` (check `cost !result <= 4096` and `bilinear ()` matching all 4 `Xor` argument orders and `Minus`/`Plus` orientations!).
2. **Low-Slice Subtraction in `low_zero_bits` & `low_zero_mask_proof`:**
   - If `u` has `low_zero_bits u >= k` and `lo_k(base)` is `uext(w-k)(restrict(0,k-1) base)` or `low_mask(k) & base`:
     - Both `(u ^ base) - lo_k(base)` and `lo_k(base) - (u ^ base)` have `low_zero_bits >= k`!
     - Prove via `low_zero_mask_proof u k` + 2-variable abstract SMT edge `(((hi_mask & u) ^ base) - lo_k(base) = hi_mask & (((hi_mask & u) ^ base) - lo_k(base)))` (`< 1 ms`).
     - Immediately makes `nilpotent` collapse `aead05b7af95db63_w64` (`65 -> <= 13`) in ONE step!
3. **Masked-Complement Delta Form in `normalize_delta`:**
   - Recognize `((~B) & u) - (B & u)` (and commuted/De Morgan forms like `((~x4 | x5) & u) - ((~x5) & (u & x4))` when `B = (~x5) & x4`, verified via 0-ms `linear_mba_mod2w` edge `((~B & u) - (B & u), (u ^ B) - B)`!) as equivalent to `delta = (u ^ B) - B`!
   - Immediately solves `1ac43fb67df11881_w64` (`384 -> <= 12`) and `6ef4972720760b2d_w64` (`415 -> <= 13`)!

---

## Mandatory Guardrails & Verification Plan
- **ZERO edits to `src/proof/rewrite_proof.ml`!**
- **100% general, width-polymorphic algebra** — no hardcoded constants, bitwidths, variable names, or benchmark patterns.
- **Fast dev loop (per `AGENTS.md`):**
  1. Add focused unit + width-polymorphic (`w8/w16/w32/w64`) tests in `test/round104_test.ml` covering Component 2A (no-carry high-mask distribution + masked-sum difference annihilation), Component 2B (dual-number product linearization + linear-MBA/semilinear complement cancellation on ideal-scaled factors), Component 2C (memoized `bilinear`, low-slice subtraction nilpotence, masked-complement delta), plus negative soundness tests (e.g., `hi_mask & (I - X)` borrow case, `k1 + k2 < w` non-nilpotent case).
  2. Run `make test-fast` (~11s) + targeted `"dev"`-only self-checks on these 12 dev cases:
     - `oses-dyadic-quotient-products`: `e3deb9de8cd37044_w64` (`78 -> <= 31`), `060906593e7a5a18_w64` (`102 -> <= 25`), `e276a4aa23ec6288_w64` (`122 -> <= 22`), `0af396bf7dec0fc1_w64` (`134 -> <= 31`), `dcc59f7ce86910ba_w64` (`145 -> <= 30`), `26beca3dc33cc058_w64` (`263 -> <= 30`).
     - `crossed-radix-phase-products`: `02d62080d2b8c96a_w64` (`293 -> <= 11`), `54a2f25a62cb0fff_w64` (`295 -> <= 11`), `1ac43fb67df11881_w64` (`384 -> <= 12`), `6ef4972720760b2d_w64` (`415 -> <= 13`), `3dac67fe5d6113be_w64` (`541 -> <= 11`), `1a9ee7990d5f56ad_w64` (`605 -> <= 11`).
  3. Run full `DUNE_CONFIG__JOBS=1 make test` (warning-clean).
  4. Run proof-first audits (`--workers 8 --proof-first --ground-truth-costs-only`):
     - `regression_smoke` (`/tmp/r104-smoke/out.jsonl`, expect `62/62` proved, `0` ref/U/E/T, `<= 0.790x`)
     - `datasets/leeky_v2/adapted/core_64` (`/tmp/r104-v2-core64/out.jsonl`, expect `660/660` proved, `0` ref/U/E/T, big jump in `oses-dyadic-quotient-products`, `crossed-radix-phase-products`, `mba-oses-inspired-v2`, `mba-core-capabilities-v2`, and aggregate `core/val` — **NEVER inspect individual `"val"` cases!**).
  5. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly (leave pushing to me after review).
