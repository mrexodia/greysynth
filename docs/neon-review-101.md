# Neon Review — Round 101 (Leeky v2 Core Wave 13: Complement-Offset Folding `1 + A + B -> A - (~B)`, Direct `And` Mask-Conjunction Association, Negated-Sum Factor Pullout & `threshold-xor` / `interacting-product` Cleanup)

## Milestone-100 Cross-Width & Strictly Held-Out v1 Verification Summary (Pushed @ `90e2180`, ZERO Code Edits!)
**2,126 / 2,126 independently proof-verified cases — `0` refutations, `0` unknowns, `0` errors, `0` timeouts, ZERO `src/proof/rewrite_proof.ml` edits since Round 79!**

| Suite / Panel | Cases | Proved | Ref / U / E / T | Exact (`<= GT`) | Geomean |
|---|---:|---:|---:|---:|---:|
| `core_64 / mba-core-capabilities-v2` | 448 | 448 | `0/0/0/0` | **`348/448` (`77.7%`, `fam-eq 73.0%`)** | **`1.3066x`** |
| `core_64 / mba-oses-inspired-v2` | 190 | 190 | `0/0/0/0` | **`117/190` (`61.6%`, `fam-eq 53.8%`)** | **`1.8866x`** |
| `core_64 / val` (uninspected, agg-only) | 124 | 124 | `0/0/0/0` | **`85/124` (`68.5%`)** | **`1.5010x`** |
| Unseen `core/w32 / mba-core-capabilities-v2` | 448 | 448 | `0/0/0/0` | **`346/448` (`77.2%`, `fam-eq 73.1%`)** | **`1.2992x`** |
| Unseen `core/w32 / mba-oses-inspired-v2` | 190 | 190 | `0/0/0/0` | **`141/190` (`74.2%`, `fam-eq 66.3%`)** | **`1.5534x`** |
| Unseen `core/w32 / val` (agg-only) | 125 | 125 | `0/0/0/0` | **`100/125` (`80.0%`)** | **`1.2498x`** |
| `typed_64 / mba-typed-boundaries-v2` | 200 | 200 | `0/0/0/0` | **`175/200` (`87.5%`, `fam-eq 80.7%`)** | **`1.0859x`** |
| `typed_64 / val` (uninspected, agg-only) | 47 | 47 | `0/0/0/0` | **`41/47` (`87.2%`)** | **`1.1022x`** |
| Unseen `typed/w32 / mba-typed-boundaries-v2` | 200 | 200 | `0/0/0/0` | **`176/200` (`88.0%`, `fam-eq 81.0%`)** | **`1.0651x`** |
| Unseen `typed/w16 / mba-typed-boundaries-v2` | 200 | 200 | `0/0/0/0` | **`176/200` (`88.0%`, `fam-eq 81.0%`)** | **`1.0691x`** |
| Strictly held-out v1 `mba-balanced-v1` (agg-only) | 120 | 120 | `0/0/0/0` | **`67/112` (`59.8%`, `8/8` ctrls, `+14` vs M82!)** | **`1.5447x`** |
| Classic `regression_smoke` | 62 | 62 | `0/0/0/0` | `62/62` strict | **`0.7931x`** |

---

## Round 101 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All 4 general, width-polymorphic, **ZERO-SMT (`linear_mba_mod2w` + `ring_mod2w`)** passes below come **strictly from `"dev"`-split misses** of `/tmp/r99-v2-core64/out.jsonl` (`core/val` remains strictly uninspected and aggregate-only), aiming to push **`mba-core-capabilities-v2` past `360/448` (`80%+`)**, **`mba-oses-inspired-v2` past `125/190` (`65%+`)**, **uninspected `core/val` past `70%`**, and restore **ZERO `0%` core families**!

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 101.**

### 1. Complement-Offset Unit Folding (`1 + (A + B) -> A - (~B)` & `(-1) + (A - B) -> A + (~B)`) (`linear_overlap_accounting`, `oses-quadratic-transvection-readouts`, `oses-correlated-factor-lattices`, `interacting-product-convolutions`)
- **Exact Gaps (`dev` examples — ALL 1–2 nodes above exact GT!):**
  1. `linear_overlap_accounting/bd66baf6df9a8c4e_w64` (`13 -> 12` GT):
     `0xffffffffffffffff<64> + ((x0 + (x4 + x5)) - (x1 + (x2 + x3)))` == `(x0 + (x4 + x5)) - (x1 + x2) + (~ x3)` (`(-1) - x == ~x` saves 1 node!).
  2. `linear_overlap_accounting/5e2516b66b342a85_w64` (`15 -> 14` GT):
     `(x0 + (x1 + x5)) - ((1 + (x3 | x4)) + (x2 + x6))` == `(x0 + (x1 + x5)) + (~ (x3 | x4)) - (x2 + x6)` (`-(1 + X) == ~X` saves 1 node!).
  3. `oses-quadratic-transvection-readouts/6d98a22ff7134df8_w64` (`26 -> 25` GT), `ed55a5fe62d8382a_w64` (`26 -> 25` GT), `c9d664f53e97f477_w64` (`33 -> 32` GT), `oses-correlated-factor-lattices/9b8ad62c19d45242_w64` (`22 -> 21` GT), `interacting-product-convolutions/ba470e73369304b1_w64` (`36 -> 35` GT):
     All contain `0x1 + (A + B)` (cost `cost(A) + cost(B) + 3`: `+`, `1`, `+`)! Rewriting `0x1 + (A + B)` -> `A - (~ B)` (or `B - (~ A)`) has cost `cost(A) + cost(B) + 2` (`-`, `~`), **strictly saving 1 node** with ZERO SMT (`linear_mba_mod2w`)!
- **General Fix (`src/greysynth/norm_nonlinear.ml` + `norm_probes.ml` + `normalization.ml` — ZERO SMT!):**
  - Add `complement_offset_candidate cost expression` (wired into `dag_bottom_up_simplify` and `local_candidates`, verified via `ring_mod2w` + 1-var `linear_mba_mod2w`, strictly when `cost candidate < cost expression`!):
    - On flattened signed additive sums `terms` containing constant `+1` and at least 2 other terms (at least one positive `A` and another positive `B`, OR negative `-B` when constant is `-1`):
      - `+1` + `+B` + rest -> replace `(+1, +B)` with `-(~ B)` (since `1 + B == - (~ B)`! Saves 1 node whenever there is another positive term `A` to absorb `-` as `A - (~ B)`!).
      - `-1` + `-B` + rest -> replace `(-1, -B)` with `+(~ B)` (since `-1 - B == ~ B`! Saves 1 node!).
    - **Guard:** Only emit when `cost candidate < cost expression` AND do NOT fold `+1` inside `(1 + K) * ...` if `1 + K` is a single unit factor (we only absorb `+1` when there are `>= 2` non-constant terms in the sum, so `1 + K` stays untouched for ring factoring!).
- **Mandatory dev self-checks:** `bd66baf6df9a8c4e_w64 <= 12`, `5e2516b66b342a85_w64 <= 14`, `6d98a22ff7134df8_w64 <= 25`, `c9d664f53e97f477_w64 <= 32`, `9b8ad62c19d45242_w64 <= 21`, `ba470e73369304b1_w64 <= 35`!

### 2. Direct `And` Mask-Conjunction Association & `norm_linear` Cost Guard (`cyclic-controlled-exchange`: `0/8 -> ~3–6/8` — Restoring ZERO `0%` Core Families!, `displaced-nonlinear-selectors`)
- **Exact Gaps (`dev` examples):**
  1. `cyclic-controlled-exchange/86fb6b8253033231_w64` (`45 -> 35` GT — regressed `31 -> 45` in R99!):
     Look at the subexpression in `r99-v2-core64`:
     `(~ ((x1 | x4) - (x3 & x4))) & (((x1 | x3) - (x1 & x4)) & P)`!
     Two tiny issues:
     (a) In `norm_linear.ml`, the 3-var 2-term decomposer shouldn't replace a pure Boolean `(x1 | x4) ^ (x3 & x4)` with an equal-cost arithmetic `(x1 | x4) - (x3 & x4)` (require strictly lower cost `cost candidate < cost expression`!).
     (b) Even MORE generally: on ANY `E.Binary { f = E.And; x = a; y = b; _ }` where one side is itself `E.Binary { f = E.And; x = c; y = d; _ }`, try associating `(a & c) & d` and `(a & d) & c` and running `linear_candidates ~max_atoms:5 cost (a & c)` — if `a & c` strictly shrinks to `m'` (verified via `linear_mba_mod2w`!), emit `m' & d`!
     That directly collapses `(~ M2) & (M1 & P) -> ((~ M2) & M1) & P -> (x3 & (~ x1)) & P` inside BOTH `^` AND `|`!
- **Mandatory dev self-checks:** `86fb6b8253033231_w64 <= 35` (restoring **ZERO `0%` core families!**), and check `ec4346ee8a6eadd5_w64` improves!

### 3. Negated-Sum Factor Pullout (`(-a - b) * x - (a + b) * y -> -(a + b) * (x + y)`) (`oses-correlated-factor-lattices`: `31/39 -> ~36+/39`)
- **Exact Gap (`dev` example):**
  - `oses-correlated-factor-lattices/e2e616d7ed466eca_w64` (`24 -> 13` GT):
    `((((- x5) - x3) * x0) - ((x3 + x5) * (x1 & x6))) + (((x1 & x6) + x0) * (x2 + x4))` == `((x1 & x6) + x0) * ((x2 + x4) - (x3 + x5))`!
  - Notice `(-x5 - x3) == -(x3 + x5)` (a negated additive sum!). Extending `is_negated_factor` in `norm_nonlinear.ml` to recognize `(-a - b)` vs `(a + b)` (and general flattened additive negation `flatten_neg a = flatten b` via `ring_mod2w`!) immediately factors `-(x3 + x5) * (x0 + (x1 & x6))` and combines with `+ ((x1 & x6) + x0) * (x2 + x4)` -> **`((x1 & x6) + x0) * ((x2 + x4) - (x3 + x5))`** (`24 -> 13` EXACT GT!)!
- **Mandatory dev self-checks:** `e2e616d7ed466eca_w64 <= 13`!

### 4. Generalized `factored_xor_delta` (`fd5aa9345c8e1436_w64`, `2b8b68f7e34ef302_w64`, `cd57a8ff50ac9e58_w64`) (`threshold-xor-product-triangles`: `29/39 -> ~36+/39`)
- **Exact Gaps (`dev` examples):**
  1. `cd57a8ff50ac9e58_w64` (`67` in `r99-v2-core64` vs `41` in `r99-self` — why did `r99-self` get `41` while `r99-v2-core64` got `67`?! Check whether `cd57a8ff50ac9e58` in `r99-v2-core64` hit a timeout/budget or different pass order!).
  2. `fd5aa9345c8e1436_w64` (`106 -> 47` GT) & `2b8b68f7e34ef302_w64` (`101 -> 39` GT):
     Both have `(Rest + (S * M)) - (2 * ((A * M) & (B * M)))` where `S == A + B` via a 2-var `linear_mba_mod2w` equality (like `fd5aa934` where `S` has `x2 - (x3 ^ x4) + ((~x4) & x3)` vs `A = (x3 & x4) + x2 - x4`), OR `2b8b68f7` where `S = (x3 & x4) + B + x2` and `A = (x3 & x4) + x2` (so `S` only differs by AC reassociation of `+`!).
     Make sure flattened `factored_xor_delta_candidate` handles BOTH `ring_mod2w` (`S == A + B` up to AC) AND `linear_mba_mod2w` (`S == A + B` up to 2-var linear MBA) inside flattened sums!
- **Mandatory dev self-checks:** `cd57a8ff50ac9e58_w64 <= 47`, `fd5aa9345c8e1436_w64 <= 47`, `2b8b68f7e34ef302_w64 <= 39`!

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Verify ALL 11 mandatory `dev` self-checks BEFORE the full 660-case benchmark (`bd66baf6df9a8c4e <= 12`, `5e2516b66b342a85 <= 14`, `6d98a22ff7134df8 <= 25`, `c9d664f53e97f477 <= 32`, `9b8ad62c19d45242 <= 21`, `ba470e73369304b1 <= 35`, `86fb6b8253033231 <= 35`, `e2e616d7ed466eca <= 13`, `cd57a8ff50ac9e58 <= 47`, `fd5aa9345c8e1436 <= 47`, `2b8b68f7e34ef302 <= 39`).
3. Add `test/round101_test.ml` (registered in `test/dune`) with independent `Rewrite_proof.verify` replay for all 4 passes, and run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, `permutation64` zero-SMT green).
4. Run `r101-smoke` (`62/62`, `0` refutations) and `r101-v2-core64` (`--workers 8`, `660/660` proved, **`0` refutations, `0` unknowns, `0` errors, `0` timeouts**; score -> `/tmp/r101-v2-core64-score.txt` — confirming **ZERO `0%` core families**, `mba-core-capabilities-v2 >= 360/448 (80%+)`, `mba-oses-inspired-v2 >= 124/190 (65%+)`, and new record on uninspected `core/val`! Do NOT inspect individual `core/val` cases).
5. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage` (do NOT push; I will verify and push).
