# GreySynth Round-74 Spec: Full Corpus Prune Sweep #6 (All `1,022` Remaining `all_non_exact` Rows) + Milestone-74 Strictly Held-Out Check

**Binary Under Test:** Unchanged Round-73B HEAD (stacking **FIVE** clean, 100% general, zero-`rewrite_proof.ml` commits since Round 70B's Prune Sweep #5:
- **R71 (`95d226a`):** Maximal-additive-root gating + call cap for `mask_bucket_linear_sum_candidate`
- **R72 (`5dc6430`) & R72B (`d967b45`):** Exact 2-variable 2-term linear MBA solver (subset pairs + common-scalar factoring `k*(B1 ± B2)`) + 3-variable factored Boolean synthesis
- **R73 (`a1ea336`):** Two's-complement peepholes `~((-1)+x) -> -x`, `~(x-1) -> -x`, `(c*x)-1 -> ~((-c)*x)` + signed-additive `E.Minus` canonicalization in `canonical_ac_atom`
- **R73B:** Zero-allocation precomputed `factored3` bitmasks — restoring `regression_smoke` to `62/62` proved & strict, `57/58` exact, `0.8032x`, and setting a **NEW ALL-TIME Leeky `dev_64` EXACT RECORD (`589/880` = `66.93%`)**, with **0 refutations**!).

**STRICT RULES FOR ROUND 74:**
1. **NO source or test edits!** Audit the unchanged Round-73B binary only.
2. **RAM < 30 GB:** Always use `--workers 8`, exact R18 config (`/tmp/greysynth-bench/full-audit-after-config.json`), independent `mba_equiv` + `mba_proof` replay (`--timeout 30 --samples 256 --smt-timeout 2 --proof-timeout 5 --proof-process-timeout 90 --check-ground-truth`).
3. **STRICT HELD-OUT DISCIPLINE:** For `datasets/leeky/adapted/heldout_balanced64/` (`mba-balanced-v1`, 120 cases), report **ONLY aggregate statistics** (established, refutations, timeouts, controls untouched, transformed strict reductions, transformed reference hits, transformed geometric quality). **NEVER print, log, or inspect ANY individual expression, ID, or certificate from `heldout_balanced64/`!**

---

## Step 1: Full Corpus Prune Sweep #6 (All `1,022` Remaining `all_non_exact` Rows)

Run all `1,022` remaining rows in 5 batches:
1. `datasets/hard_cases/all_non_exact/tigress_l5` (`153` rows) -> `/tmp/r74-l5/out.jsonl` (certs `/tmp/r74-l5-certs`)
2. `datasets/hard_cases/all_non_exact/tigress_l6` (`155` rows) -> `/tmp/r74-l6/out.jsonl` (certs `/tmp/r74-l6-certs`)
3. `datasets/hard_cases/all_non_exact/tigress_l7` (`189` rows) -> `/tmp/r74-l7/out.jsonl` (certs `/tmp/r74-l7-certs`)
4. `datasets/hard_cases/all_non_exact/tigress_l8` (`226` rows) -> `/tmp/r74-l8/out.jsonl` (certs `/tmp/r74-l8-certs`)
5. All 11 remaining non-Tigress suites (`299` rows — stage symlinks of the 11 non-empty non-Tigress subdirs of `datasets/hard_cases/all_non_exact/` in `/tmp/r74-other-input`) -> `/tmp/r74-other/out.jsonl` (certs `/tmp/r74-other-certs`)
   *(If any single case hits a parallel contention timeout, re-run that case in 1-worker isolation and include its isolated JSONL as an additional overlay — matching R70B.)*

---

## Step 2: Milestone-74 Strictly Held-Out Evaluation (`mba-balanced-v1`, Aggregate-Only!)

- Audit `datasets/leeky/adapted/heldout_balanced64/` (`120` cases: `112` transformed + `8` controls) -> `/tmp/r74-heldout-balanced64/out.jsonl` (certs `/tmp/r74-heldout-balanced64-certs`).
- Compare aggregate-only metrics against previous honest milestones:
  - **R44 Zero-Tuning Baseline:** `120/120` proved, `0` refutations, `8/8` controls, `111/112` strict, `50/112` (`44.6%`) exact, `2.2599x` geomean
  - **Milestone-53:** `120/120` proved, `0` refutations, `8/8` controls, `111/112` strict, `52/112` (`46.4%`) exact, `1.7091x` geomean
  - **Milestone-60:** `120/120` proved, `0` refutations, `8/8` controls, `111/112` strict, `51/112` (`45.5%`) exact, `1.7683x` geomean
  - **Milestone-70:** `120/120` proved, `0` refutations, `8/8` controls, `112/112` (`100%`) strict, `53/112` (`47.3%`) exact, `1.6919x` geomean
  - **Milestone-74 (NEW!):** Report exact aggregate-only numbers!

---

## Step 3: Rebuild `datasets/hard_cases/` & Record Authoritative Corpus-Wide Scoreboard

- Verify **ZERO refutations** across ALL runs (`r74-l5`, `r74-l6`, `r74-l7`, `r74-l8`, `r74-other`, `r74-heldout-balanced64`).
- Run `scripts/build_hard_dataset.py` with ALL 29 previous overlays (from `datasets/hard_cases/manifest.json`) PLUS the 5 new Round-74 overlays (`/tmp/r74-l5/out.jsonl`, `/tmp/r74-l6/out.jsonl`, `/tmp/r74-l7/out.jsonl`, `/tmp/r74-l8/out.jsonl`, `/tmp/r74-other/out.jsonl`, plus any isolated contention rerun) = **34+ cumulative overlays**!
- Verify rebuilt `datasets/hard_cases/manifest.json` (`neureduce: 0`, **18/32 suites at 100.0% exact**, `all_non_exact < 950`, `exact_gt_pct >= 98.20%`!) and append a crisp **Round-74 Prune Sweep #6 & Milestone-74 Held-Out** section to `docs/IMPLEMENTATION_RESULTS.md`, then commit cleanly (ONLY `docs/IMPLEMENTATION_RESULTS.md` — keep `datasets/` gitignored, do NOT edit `src/`, `test/`, or `docs/neon-review*.md`!).
