# Neon Review — Milestone 100 (Comprehensive Cross-Width & Strictly Held-Out v1 Verification — ZERO Code Edits)

## Round 99 Verification Summary (Our Single Largest Core Leap!)
- **Zero `src/proof/rewrite_proof.ml` edits** (4 `src/greysynth/` files, `+261 / -28`, `round99_test` green, `permutation64` zero-SMT green).
- **`r99-smoke`:** `62/62` proved (`0` refutations, `0` unknowns, `0.7931x`).
- **Authoritative `r99-v2-core64` (`660/660` proved, `660/660` = `100.0%` strict decrease, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - **`core/mba-core-capabilities-v2`:** **`348/448` (`77.7%`, `fam-eq=73.0%`) @ `1.3066x`** (**`+26` exact in one wave!!** `+97` exact over R76 baseline `251/448`!).
  - **`core/mba-oses-inspired-v2`:** **`117/190` (`61.6%`, `fam-eq=53.8%`) @ `1.8866x`** (**`+13` exact in one wave!!** First time `> 60%`, `+55` exact and `-65.9%` geomean over R76 baseline `62/190 @ 5.5343x`!).
  - **`core/mba-regression-v2`:** **`22/22` (`100.0%`, `1.0000x`)**.
  - **Uninspected `core/val` (aggregate-only):** **`85/124` (`68.5%`) @ `1.5010x`** (**`+7` exact on 100% uninspected `core/val` in one wave!!** Up from `49.2% @ 2.5245x` at R76!).
  - **Massive family jumps in Round 99:**
    - `projected_limb_products`: **`26/39 -> 38/39` (`97.4%`, `0.944x`, `+12` exact)**
    - `oses-dependent-feedback-inverse`: **`23/39 -> 32/39` (`82.1%`, `1.126x`, `+9` exact)**
    - `interacting-product-convolutions`: **`17/39 -> 23/39` (`59.0%`, `1.292x`, `+6` exact)**
    - `order-three-dual-readouts`: **`10/18 -> 15/18` (`83.3%`, `1.886x`, `+5` exact)**
    - `threshold-xor-product-triangles`: **`25/39 -> 29/39` (`74.4%`, `1.212x`, `+4` exact)**
    - `oses-correlated-factor-lattices`: **`27/39 -> 31/39` (`79.5%`, `1.165x`, `+4` exact)**
    - `signed_wrapping_borrow`: **`13/21 -> 15/21` (`71.4%`, `1.167x`, `+2` exact)**
    - `oses-dyadic-quotient-products`: **`12/39 -> 14/39` (`35.9%`, `+2` exact)**

---

## Milestone-100 Comprehensive Cross-Width & Held-Out Verification Scope (ZERO Code Edits!)
**Do NOT modify ANY files in `src/` or `test/` in Milestone 100.** Use the exact unchanged Round 99 binary to run a clean, sequential (`--workers 8`, RAM safely `< 30 GB`) full cross-width & held-out verification across **2,126 cases** (reusing `r99-smoke` and `r99-v2-core64` from the exact same commit or re-running cleanly if needed, plus all 5 unseen / typed / held-out suites):

1. **Unseen `core/w32` (660 cases):**
   - Run `audit_dataset.py` on `datasets/leeky_v2/adapted/core/w32` (`--workers 8`, output `/tmp/m100-v2-core32`, certs `/tmp/m100-v2-core32-certs`), score via `scripts/score_leeky_v2.py` -> `/tmp/m100-v2-core32-score.txt`.
   - Confirm **`660/660` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts** and clean width-polymorphic generalization vs `core_64`!
2. **`typed_64` (208 cases):**
   - Run on `datasets/leeky_v2/adapted/typed_64` (`--workers 8`, output `/tmp/m100-v2-typed64`, certs `/tmp/m100-v2-typed64-certs`), score -> `/tmp/m100-v2-typed64-score.txt`.
   - Confirm **`208/208` proved, `0` refutations, `0` unknowns** and zero regression from Core Wave 11 & 12 (`>= 175/200`).
3. **Unseen `typed/w32` (208 cases) & Unseen `typed/w16` (208 cases):**
   - Run sequentially on `datasets/leeky_v2/adapted/typed/w32` (`/tmp/m100-v2-typed32`) and `datasets/leeky_v2/adapted/typed/w16` (`/tmp/m100-v2-typed16`), score -> `/tmp/m100-v2-typed32-score.txt` and `/tmp/m100-v2-typed16-score.txt`.
   - Confirm **`416/416` proved, `0` refutations, `0` unknowns** and clean 64b/32b/16b parity!
4. **Strictly Held-Out v1 `mba-balanced-v1` (`datasets/leeky/adapted/heldout_balanced64/`, 120 cases — AGGREGATE-ONLY!!):**
   - Run on `datasets/leeky/adapted/heldout_balanced64` (`--workers 8`, output `/tmp/m100-v1-heldout`, certs `/tmp/m100-v1-heldout-certs`).
   - **STRICT ANTI-OVERFITTING RULE:** Report **ONLY aggregate numbers** (total proved/refuted/unknown/error/timeout, controls `8/8`, exact `<= GT` out of 112 non-controls, geomean quality) -> `/tmp/m100-v1-heldout-score.txt`. **NEVER inspect or print individual v1 held-out cases or expressions!**
   - Compare against M82 (`53/112` exact, `1.7315x`) and M92 (`63/112` exact, `1.6276x`).
5. **Update `docs/IMPLEMENTATION_RESULTS.md`** with the complete Milestone-100 cross-width & held-out verification table (ZERO code edits!) and commit cleanly on `proof-coverage` (do NOT push; I will verify and push).
