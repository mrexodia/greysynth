# Neon Review — Round 102 (Speed & Profiling Round + Milestone-102 Cross-Width & Strictly Held-Out v1 Verification)

## Profiling Diagnosis (from `r101b-v2-core64`, 660 cases = `4,566s` case-time / ~9.5 min @ 8w)
Following the new repo rule in `AGENTS.md` (*"Slowness is a bug. Never mistake patience for progress."*), we measured every stage of `r101b-v2-core64`:

| Stage | Case-seconds | Share | Finding |
|---|---:|---:|---|
| Redundant `against_input` direct `mba_equiv` SMT | `1,257s` | **27.5%** | **Fixed in `scripts/audit_dataset.py` (`--proof-first`)**: runs fast sample + `mba_proof` replay (`0.21s`/case) first; falls back to direct `mba_equiv -smt` only when replay is inconclusive. Zero soundness loss! |
| Redundant `against_ground_truth` SMT | `756s` | **16.6%** | **Fixed in `scripts/audit_dataset.py` (`--ground-truth-costs-only`)**: fast `0.03s` sample check computes `costs.ground_truth` without redundant `candidate == gt` SMT. |
| `scripts/score_leeky_v2.py` `rglob` of 5,000 JSONs | `~12–15s`/call | — | **Fixed**: reads only `r["source"]` files referenced in `out.jsonl` (`~0.07s` user CPU). |
| **`CHS` (random Xyntia synthesis)** | `1,546s` | **33.9%** (`65.3%` of `greysynth_cli`!) | Horizons 5–12 ran `208` times (`35.4s`) with **0 improvements (0.0% ROI)**; horizon 4 ran `304` times (`106.7s`) with **1 improvement (0.3% ROI)**; `1,217s` (`79.9%` of CHS!) spent on zero-improvement cases. |
| **Normalization/OES 5s timeout overruns (`12–17s` on 158–212 node inputs!)** | `~820s` | **18.0%** | Small expressions overran the `5.0s` `total_timeout` by `2–3.4x`: `e674ebcbd23b976c_w64` (`212->53`: **`17.15s`**), `3d10f6f0db822827_w64` (`166->26`: **`13.54s`**), `679d977c6259b4c1_w64` (`158->22`: **`12.70s`**), `ec4346ee8a6eadd5_w64` (`196->118`: **`11.57s`**), `02d62080d2b8c96a_w64` (`523->295`: **`10.55s`**). |

---

## Round 102 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 102.**

### 1. Diagnose & Fix the 12–17s Timeout-Overrun Bug in `greysynth_cli`
- Profile the 5 runaway `dev` cases (`e674ebcbd23b976c_w64`, `3d10f6f0db822827_w64`, `679d977c6259b4c1_w64`, `ec4346ee8a6eadd5_w64`, `02d62080d2b8c96a_w64`) with `total_timeout = 5` to identify the exact pass/solver call/loop overrunning `5.0s` to `10–17s`!
- Fix the root cause cleanly:
  - Clamp every internal SMT / Bitwuzla solver call timeout (`Rewrite.accepts`, `norm_probes`, `egraph`, `normalization`, `OES`) to `min local_timeout (remaining_total_timeout ())`, skipping SMT calls when remaining budget `< 0.05s`!
  - Check `check_timeout ()` inside any expensive inner loop (e.g., `dag_bottom_up_simplify`, `linear_candidates`, `egraph` extraction, `norm_nonlinear` / `norm_probes`) and eliminate any genuinely redundant O(n^2) or unmemoized repeated work found during profiling!
- **Target:** Every one of those 5 cases completes in **`<= 5.5s`** (down from `10.5s–17.2s`) with **zero quality regression** (and likely BETTER quality when budget isn't burned on one stalled pass!).

### 2. Profile & Tighten `CHS` Zero-ROI Horizon Spin (Without Hurting Exact Hits!)
- Inspect `src/greysynth/chs.ml` (and `greysynth.ml`):
  - Clamp per-subtree `xyntia` timeout and `Rewrite.accepts` timeout to the remaining `g_total_timeout` budget so `CHS` never overruns `5s`.
  - Stop expanding `CHS` to deeper horizons (`h >= 4` / `h >= 5`) once `horizon 3` makes zero improvement AND `size <= 64` (or cap fruitless consecutive horizons cleanly — test directly against BOTH `r102-smoke` AND `r102-v2-core64` to guarantee **zero exact-hit loss** on `core_64`, `typed_64`, and `regression_smoke` while cutting wasted `CHS` wall time significantly!).
  - Skip invoking external `xyntia` when the expression is already tiny or when `remaining_budget < 0.25s`.

### 3. Fast Inner-Loop Test Target & `audit_dataset.py` Proof-First Unit Test
- Add a `test-fast` target to `Makefile` (running the fast OCaml unit/proof-kernel tests + `test/audit_test.py` + `scripts/test_adapt_dataset.py` in `< 15s`, while keeping `make test` running the full suite unchanged).
- Add unit tests in `test/audit_test.py` covering `--proof-first` (proves via replay without running direct SMT; still surfaces sample refutations and invalid certificates as errors; falls back to direct SMT when replay is inconclusive) and `--ground-truth-costs-only`.

### 4. Milestone-102 Comprehensive Cross-Width & Strictly Held-Out v1 Verification (Using `--proof-first --ground-truth-costs-only`!)
Run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, all tests green), then run the complete **2,126-case** Milestone-102 verification sequentially at `--workers 8` using the new fast flags (`--proof-first --ground-truth-costs-only` on v2/v1 suites; keep `--check-ground-truth` on `regression_smoke` for exact apples-to-apples comparison):
1. `r102-smoke` (`regression_smoke`, 62 cases) -> verify `62/62` proved, `0` refutations, `0` unknowns, `<= 0.795x` geomean, and report wall time vs R101B.
2. `m102-v2-core64` (`core_64`, 660 cases) -> verify **`660/660` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts**, exact% >= `349/448` cap / `130/190` OSES / `90/124` `core/val`, AND report exact **wall-time speedup** vs `r101b-v2-core64` (`571s` @ 8w / `4,566s` case-time; target **< 220s wall time @ 8w**, **> 2.5x faster!**) -> `/tmp/m102-v2-core64-score.txt`.
3. Unseen `m102-v2-core32` (`core/w32`, 660 cases) -> `/tmp/m102-v2-core32-score.txt`.
4. `m102-v2-typed64` (`typed_64`, 208 cases), unseen `m102-v2-typed32` (`typed/w32`, 208 cases), unseen `m102-v2-typed16` (`typed/w16`, 208 cases) -> `/tmp/m102-v2-typed*-score.txt`.
5. **Strictly held-out v1 `mba-balanced-v1` (`datasets/leeky/adapted/heldout_balanced64`, 120 cases — AGGREGATE-ONLY!! NEVER inspect individual cases!)** -> `/tmp/m102-v1-heldout-score.txt`.
6. Update `docs/IMPLEMENTATION_RESULTS.md` with BOTH the speed/profiling before-vs-after table AND the complete Milestone-102 cross-width & held-out verification table, and commit cleanly on `proof-coverage` (do NOT push; I will verify and push).
