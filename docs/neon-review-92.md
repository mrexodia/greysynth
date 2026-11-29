# Neon Review — Milestone 92 (Comprehensive Cross-Width Portability & Held-Out Verification on `864850f`)

## Cumulative Overnight Progress Through Round 91B (`864850f`)
Zero `src/proof/rewrite_proof.ml` edits since Round 79 (`4de168b`). Every single case independently proof-replayed by `mba_proof` with **`0` refutations, `0` unknowns, `0` errors, `0` timeouts**:

| Panel / Split (`64-bit`) | R76 Baseline (`5260bf8`) | Milestone 82 (`4da3f48`) | Current (`864850f` / `1b636a0`) | Delta vs R76 |
|---|---:|---:|---:|---:|
| `core/mba-core-capabilities-v2` (448) | `251/448` (`56.0%`, `1.7104x`) | `251/448` (`56.0%`, `1.7104x`) | **`283/448` (`63.2%`, `1.5059x`)** | **`+32` exact, `-12.0%` gm** |
| `core/mba-oses-inspired-v2` (190) | `62/190` (`32.6%`, `5.5343x`) | `78/190` (`41.1%`, `2.6381x`) | **`94/190` (`49.5%`, `2.0424x`)** | **`+32` exact, `-63.1%` gm** |
| `core/mba-regression-v2` (22) | `22/22` (`100%`, `1.0000x`) | `22/22` (`100%`, `1.0000x`) | **`22/22` (`100%`, `1.0000x`)** | `100%` held |
| Uninspected `core/val` (124, agg-only) | `61/124` (`49.2%`, `2.5245x`) | `65/124` (`52.4%`, `1.9078x`) | **`71/124` (`57.3%`, `1.6462x`)** | **`+10` exact, `-34.8%` gm** |
| `typed/mba-typed-boundaries-v2` (200) | `36/200` (`18.0%`, `2.0394x`) | `113/200` (`56.5%`, `1.4402x`) | **`127/200` (`63.5%`, `1.3870x`)** | **`+91` exact (3.5x!), `-32.0%` gm** |
| `typed/mba-regression-v2` (8) | `8/8` (`100%`, `1.0000x`) | `8/8` (`100%`, `1.0000x`) | **`8/8` (`100%`, `1.0000x`)** | `100%` held |
| Uninspected `typed/val` (47, agg-only) | `10/47` (`21.3%`, `1.8531x`) | `26/47` (`55.3%`, `1.3896x`) | **`29/47` (`61.7%`, `1.3439x`)** | **`+19` exact (2.9x!), `-27.5%` gm** |

---

## Milestone-92 Verification Scope (ZERO Code Changes on `864850f`)
Run a clean, read-only cross-width portability and held-out generalization audit on unchanged commit `864850f` (`--workers 8`, full independent `mba_equiv` + `mba_proof` replay, keeping container RAM comfortably under 30 GB):

1. **`typed_64` regression check (`208` cases):**
   - `datasets/leeky_v2/adapted/typed_64` -> `/tmp/m92-v2-typed64/out.jsonl` + `scripts/score_leeky_v2.py` -> `/tmp/m92-v2-typed64-score.txt`.
   - Confirm Round 91/91B caused zero typed regressions (`>= 127/200`, `208/208` proved, `0` refutations, `0` unknowns).
2. **Unseen 32-bit `cross_width/typed/w32` (`208` cases):**
   - `datasets/leeky_v2/adapted/cross_width/typed/w32` -> `/tmp/m92-v2-typed32/out.jsonl` + `scripts/score_leeky_v2.py` -> `/tmp/m92-v2-typed32-score.txt`.
   - Compare against Milestone-82 (`113/200 = 56.5%, 1.4299x`); verify strong parity with 64-bit `typed_64` (`~127/200`) and `0` refutations / `0` unknowns.
3. **Unseen 16-bit `cross_width/typed/w16` (`208` cases):**
   - `datasets/leeky_v2/adapted/cross_width/typed/w16` -> `/tmp/m92-v2-typed16/out.jsonl` + `scripts/score_leeky_v2.py` -> `/tmp/m92-v2-typed16-score.txt`.
   - Verify width-polymorphic typed portability down to 16-bit with `0` refutations / `0` unknowns.
4. **Unseen 32-bit `cross_width/core/w32` (`660` cases):**
   - `datasets/leeky_v2/adapted/cross_width/core/w32` -> `/tmp/m92-v2-core32/out.jsonl` + `scripts/score_leeky_v2.py` -> `/tmp/m92-v2-core32-score.txt`.
   - Verify width-polymorphic core algebraic generalization on unseen 32-bit width (`660/660` proved, `0` refutations, `0` unknowns).
5. **Strictly Held-Out v1 `datasets/leeky/adapted/heldout_balanced64` (`mba-balanced-v1`, `120` cases — AGGREGATE-ONLY!):**
   - `datasets/leeky/adapted/heldout_balanced64` -> `/tmp/m92-v1-heldout/out.jsonl`.
   - **STRICT RULE:** Compute and report **ONLY aggregate counts** (proved, refuted, unknown/error/timeout, controls preserved, strict decreases, exact `<= GT`, and legacy geomean) — **NEVER print or inspect any individual held-out case or expression!**
   - Compare against Milestone-82 (`120/120` proved, `0` refutations, `8/8` controls, `112/112` strict, `53/112` exact, `1.7315x`).

---

## Acceptance Criteria
- **ZERO source/test/config edits** (pure verification commit updating `docs/IMPLEMENTATION_RESULTS.md` only).
- **Zero refutations** across all 1,404 newly verified cases (+ 660 `core_64` + 62 `smoke` = **2,126 total cases on `864850f`**).
- Report any `unknown`/timeout honestly (target: `0` unknowns across all suites!).
- Update `docs/IMPLEMENTATION_RESULTS.md` with the complete Milestone-92 cross-width & held-out verification tables and commit (do NOT push; I will verify and push).
