# Round 103 Spec — Engine 1: Mask-Conditioned Cofactoring & Disjoint-Mask Selector Algebra

## Goal
Build **Engine 1**, a general, width-polymorphic, zero-SMT bitwise selector & Boolean cofactoring engine (certified entirely via the existing `linear_mba_mod2w` + `ring_mod2w` proof checkers — **ZERO `src/proof/rewrite_proof.ml` edits**).

Target structural failure modes (from `"dev"`-only forensics of `m102-v2-core64`):
- `displaced-nonlinear-selectors` (`8/39` exact, `4.80x` geomean — 25 remaining `"dev"` cases)
- `cyclic-controlled-exchange` (`1/8` exact, `2.09x` geomean — 5 remaining `"dev"` cases)
- Any general muxed / branchless-selector / controlled-exchange MBA at any bitwidth (`2/8/16/32/64/128`).

---

## Component 1A: Disjoint-Mask Selector Partitioning & XOR Cancellation
Implement `disjoint_mask_selector_candidate` (in `src/greysynth/norm_nonlinear.ml`, wired into `dag_bottom_up_simplify` alongside `bitwise_selector_candidate` and in `norm_probes.ml`):

1. **Scope:** Bitwise `Xor` or `Or` expressions (`cost 8..4096`) built from conjunctions `M & body`.
2. **Complement-Aware Mask Cube Extraction:**
   - Flatten top-level `Xor` into additive-in-GF(2) terms.
   - For any `Or` subtree `a_1 | ... | a_m` (`2 <= m <= 8`) either at root or as a top-level `Xor` leaf, extract each arm's **mask cube** (set of conjunct literals `(atom, polarity)` from nested `&`, normalizing `~X` to `(X, false)`).
   - **Mask complement unification:** When two mask atoms `U` and `V` are arithmetic complements (`U + V = -1`), e.g. `(~A) - B` vs `A + B` or `(~A) + B` vs `A - B` (recognized syntactically and bridged via a zero-SMT `linear_mba_mod2w` edge `((~A) - B, ~(A + B))`), unify them under the same canonical mask atom with opposite polarity.
3. **Disjoint OR-to-XOR Conversion:**
   - Whenever every pair of arms `(a_i, a_j)` (`i < j`) in an `Or` contains at least one complementary literal `(M, true)` vs `(M, false)` (or has `M_i & M_j = 0`), rewrite `a_1 | ... | a_m` into `a_1 ^ ... ^ a_m` so all masked arms flatten into the outer `Xor`.
4. **Canonical Mask-Cube Grouping & XOR Noise Cancellation:**
   - Represent each flattened `Xor` term as `(canonical_cube, payload)`.
   - If a payload is `~(X ^ Y)` and pushing `~` into one side (`(~X) ^ Y` or `X ^ (~Y)`) lets the other side cancel a term under the same cube, apply that pushdown.
   - Group all terms with the same canonical mask cube `C`:
     `(C & P_1) ^ (C & P_2) ^ ... -> C & cancel_xor(P_1, P_2, ...)`
     where `cancel_xor` flattens `Xor` leaves and cancels duplicate pairs (`N ^ N -> 0`, `X ^ (~X) -> -1`).
5. **Complementary-Cube Merging & Final Selection Form:**
   - Fixed-point merge any two remaining buckets whose cubes differ in exactly one literal `(K, true)` vs `(K, false)` and whose reduced payloads are equal:
     `((C & K) & P) ^ ((C & ~K) & P) -> C & P`.
   - For two remaining complementary arms `(M & P_1) ^ (~M & P_2)`, emit the lower-cost form between `|` and `^`.
6. **Zero-SMT Proof Certificate:**
   - Certify via `Rewrite.accepts_compositional ~equalities:[] ~ring_equalities ~linear_mba_equalities`!
   - Remember: `linear_mba_mod2w` in `src/proof/rewrite_proof.ml` already supports up to **32 opaque atoms** via `SparseMultilinear`! So a single `linear_mba_mod2w` edge (plus any mask-complement bridges `((~A) - B, ~(A + B))`) proves the entire reduction in `< 1 ms` with ZERO SMT.

---

## Component 1B: Shannon / Davio & Partition-of-Unity Boolean Decomposition for Multi-Atom Linear MBAs
Implement `shannon_davio_linear_candidate` (in `src/greysynth/norm_linear.ml`, wired into `normalization.ml` / `dag_bottom_up_simplify` for linear-MBA nodes with `4 <= n <= 8` opaque atoms and `cost 16..2048`):

1. **Atom Extraction & Exact Truth Table:**
   - Extract `4 <= n <= 8` opaque atoms `{A_0, ..., A_{n-1}}` (reusing `linear_candidates_with_rings`'s opaque-atom & AC-ring-bridge extraction so repeated complex subexpressions like `x0 + x1` or `(1 & x6) + ((1 | x6) ^ x5)` stay atomic!).
   - Evaluate the exact linear-MBA truth table `T[0 .. (1 lsl n) - 1]` over `Z / 2^w Z` (at most 256 entries, `< 0.1 ms`).
2. **Pure-Boolean (and Additive-Tail) Detection:**
   - Peel any purely additive linear term `c * A_i` whose finite difference `T[v lor (1 lsl i)] - T[v]` is constant `c` across all `v` (handling `B(...) + x5` etc. cleanly).
   - Check whether the remaining table `B[v]` is **pure bitwise** (`B[v] ∈ {0, 1}` for all `v`, or `B[v] + 1 ∈ {0, 1}` via `~`!).
   - **Soundness note:** Bitwise Shannon/Davio muxing is valid **only** on pure-bitwise tables `B` (never on arbitrary carry-bearing sums), and the final candidate is always gated by `linear_mba_mod2w`.
3. **Synthesis Strategies (pick minimum cost):**
   - **Strategy 1 — Memoized Shannon / Davio Recursive Synthesis (`k <= 8` active vars):**
     - Base case `k <= 3`: emit exact minimum-cost Boolean expression (3-var Boolean lookup / minimal gate synthesis).
     - Strip dead variables (`B_0 = B_1`) and linear-XOR variables (`B_0 ^ B_1 = all_ones` -> `v ^ synth(B_0)`).
     - Rank candidate pivot variables `v` by minimum `support(B_0) + support(B_1)` and minimum `support(B_0 ^ B_1)`; expand the top 4 pivots with:
       - Shannon mux: `(v & synth(B_1)) | ((~v) & synth(B_0))`
       - Positive Davio: `synth(B_0) ^ (v & synth(B_0 ^ B_1))`
       - Negative Davio: `synth(B_1) ^ ((~v) & synth(B_0 ^ B_1))`
     - Memoize by `(active_mask, truth_table)` with a tight node budget so every call stays `< 2 ms`.
   - **Strategy 2 — GF(2)-Linear Payload / Partition-of-Unity Controlled-Exchange Synthesis:**
     - Identify all "payload" atoms `P_i` whose Boolean partial derivative `D_i = B[P_i=1] ^ B[P_i=0]` depends **only** on the remaining non-payload "selector" atoms (zero interaction between any pair of payload atoms).
     - Also check if any constant/literal offset `L_0 = B(P_1=0, ..., P_r=0)` is affine-separable into `(selector_mask & const_1)` or `(~P_i)` polarity flips (e.g. `~x4` when flipping `P_i` simplifies `L_0`!).
     - Whenever `{D_1, ..., D_r}` are pairwise disjoint (`D_i & D_j = 0`) or form a partition of unity (`D_1 ^ ... ^ D_r = 1`), try folding out each `P_base` as the default channel:
       `P_base ^ xor_{i != base} ((P_base ^ P_i) & synth(D_i))`
       and also the direct sum `synth(L_0) ^ xor_i (P_i & synth(D_i))` (with optimal polarity `P_i` vs `~P_i`).
     - Keep the minimum-cost expression across Strategy 1 and Strategy 2!
4. **Zero-SMT Proof Certificate:**
   - ONE SINGLE `linear_mba_mod2w` edge `(rewritten_source, candidate)` plus optional `ring_equalities` from AC-atom canonicalization! ZERO SMT calls!

---

## Mandatory Guardrails & Verification Plan
- **ZERO edits to `src/proof/rewrite_proof.ml`!**
- **100% general, width-polymorphic algebra** — no hardcoded constants, bitwidths, variable names, or benchmark patterns.
- **Fast dev loop (per `AGENTS.md`):**
  1. Add focused unit + width-polymorphic (`w8/w16/w32/w64`) tests in `test/round103_test.ml` covering Component 1A (disjoint-mask OR-to-XOR, complement mask unification, XOR noise cancellation, complementary-cube merging) and Component 1B (5–7 atom Shannon mux, Davio decomposition, partition-of-unity controlled exchange, plus a negative test ensuring non-bitwise sums are NOT mis-muxed).
  2. Run `make test-fast` (~11s) + targeted dev self-checks on these `"dev"`-only cases:
     - `displaced-nonlinear-selectors`: `0626f4162ee19882_w64` (`207 -> <= 30`), `299c0df9ec262330_w64` (`216 -> <= 27`), `0bbfae3f1f052889_w64` (`244 -> <= 37`), `4477f59b8a98f104_w64` (`111 -> <= 28`), `a47d8c946904deba_w64` (`84 -> <= 35`), `17a5e9e17bf1e6e6_w64` (`360 -> <= 34`), `41bb2e9dad4bc2c8_w64` (`365 -> <= 37`).
     - `cyclic-controlled-exchange`: `c201883287600449_w64` (`63 -> <= 31`), `91b08d0e4595e982_w64` (`123 -> <= 35`), `54e976a7e2f48292_w64` (`116 -> <= 77`), `ec4346ee8a6eadd5_w64` (`118 -> <= 85`), `e572462a8af064ff_w64` (`218 -> <= 85`).
  3. Run full `DUNE_CONFIG__JOBS=1 make test` (warning-clean).
  4. Run proof-first audits (`--workers 8 --proof-first --ground-truth-costs-only`):
     - `regression_smoke` (`/tmp/r103-smoke/out.jsonl`, expect `62/62` proved, `0` ref/U/E/T, `<= 0.795x`)
     - `datasets/leeky_v2/adapted/core_64` (`/tmp/r103-v2-core64/out.jsonl`, expect `660/660` proved, `0` ref/U/E/T, big jump in `displaced-nonlinear-selectors`, `cyclic-controlled-exchange`, `mba-core-capabilities-v2`, and aggregate `core/val` — **NEVER inspect individual `"val"` cases!**).
  5. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly (leave pushing to me after review).
