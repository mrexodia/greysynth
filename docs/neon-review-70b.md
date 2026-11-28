# GreySynth Round-70B Spec: Big Post-Sprint Measurement Sweep (`dev_64` + Full Corpus Prune Sweep #5 over All `1,206` Remaining `all_non_exact` Rows + Milestone-70 Strictly Held-Out Check)

**Binary Under Test:** Unchanged Round-70 HEAD (stacking **TEN** clean, 100% general rounds since Round 60B's Prune Sweep #4 — R61–R66: cost-minimizing `demorgan_not` with `Xor` pushdown, subtraction-form absorbed `offer_linear_sum`, lazy opaque-atom AC canonicalization in `gf2_masked_xor`, 3-var Shannon XOR/OR-MUX, O(1) 4-var 2+2 separable Boolean decomposition, top-level `(~a)-((~b)+c) -> (b-a)-c`; AND our 4-commit fast sprint R67–R70: zero-SMT additive `mask_bucket_linear_sum_candidate`, wrapped child-root `gf2_masked_xor` with nested AC fix & giant-root guard, bounded 80ms post-CHS zero-SMT algebraic polish, and full DAG `uext`/`sext` constant-cast & identity-`restrict` folding — **ZERO `rewrite_proof.ml` changes since R56!**).

**STRICT RULES FOR ROUND 70B:**
1. **NO source or test edits!** Audit the unchanged Round-70 binary only.
2. **RAM < 30 GB:** Always use `--workers 8`, exact R18 config (`/tmp/greysynth-bench/full-audit-after-config.json`), independent `mba_equiv` + `mba_proof` replay (`--timeout 30 --samples 256 --smt-timeout 2 --proof-timeout 5 --proof-process-timeout 90 --check-ground-truth`).
3. **STRICT HELD-OUT DISCIPLINE:** For `datasets/leeky/adapted/heldout_balanced64/` (`mba-balanced-v1`, 120 cases), report **ONLY aggregate statistics** (established, refutations, timeouts, controls untouched, transformed strict reductions, transformed reference hits, transformed geometric quality). **NEVER print, log, or inspect ANY individual expression, ID, or certificate from `heldout_balanced64/`!**

---

## Step 1: Full Leeky `dev_64` Audit (`884` Cases)

- Audit `datasets/leeky/adapted/dev_64/` (`884` cases: `880` transformed + `4` controls) -> `/tmp/r70b-leeky-dev64/out.jsonl` (certs `/tmp/r70b-leeky-dev64-certs`).
- Measure the full combined impact of R67 (`mask_bucket_linear_sum_candidate` on `mba-frontier64-v1` & `mba-stress64-v1`) + R68 (wrapped child-root `gf2_masked_xor` on `mba-capabilities-v1`) + R69 + R70!

---

## Step 2: Full Corpus Prune Sweep #5 (All `1,206` Remaining `all_non_exact` Rows)

Run all `1,206` remaining rows in 5 batches:
1. `datasets/hard_cases/all_non_exact/tigress_l5` (`165` rows) -> `/tmp/r70b-l5/out.jsonl` (certs `/tmp/r70b-l5-certs`)
2. `datasets/hard_cases/all_non_exact/tigress_l6` (`166` rows) -> `/tmp/r70b-l6/out.jsonl` (certs `/tmp/r70b-l6-certs`)
3. `datasets/hard_cases/all_non_exact/tigress_l7` (`199` rows) -> `/tmp/r70b-l7/out.jsonl` (certs `/tmp/r70b-l7-certs`)
4. `datasets/hard_cases/all_non_exact/tigress_l8` (`235` rows) -> `/tmp/r70b-l8/out.jsonl` (certs `/tmp/r70b-l8-certs`)
5. All 12 remaining non-Tigress suites (`441` rows — stage symlinks of the 12 non-Tigress subdirs of `datasets/hard_cases/all_non_exact/` in `/tmp/r70b-other-input`) -> `/tmp/r70b-other/out.jsonl` (certs `/tmp/r70b-other-certs`)

---

## Step 3: Milestone-70 Strictly Held-Out Evaluation (`mba-balanced-v1`, Aggregate-Only!)

- Audit `datasets/leeky/adapted/heldout_balanced64/` (`120` cases: `112` transformed + `8` controls) -> `/tmp/r70b-heldout-balanced64/out.jsonl` (certs `/tmp/r70b-heldout-balanced64-certs`).
- Compare aggregate-only metrics against previous honest milestones:
  - **R44 Zero-Tuning Baseline:** `120/120` proved, `0` refutations, `8/8` controls, `111/112` strict, `50/112` (`44.6%`) exact, `2.2599x` geomean
  - **Milestone-53:** `120/120` proved, `0` refutations, `8/8` controls, `111/112` strict, `52/112` (`46.4%`) exact, `1.7091x` geomean
  - **Milestone-60:** `120/120` proved, `0` refutations, `8/8` controls, `111/112` strict, `51/112` (`45.5%`) exact, `1.7683x` geomean
  - **Milestone-70 (NEW!):** Report exact aggregate-only numbers!

---

## Step 4: Rebuild `datasets/hard_cases/` & Record Authoritative Corpus-Wide Scoreboard

- Verify **ZERO refutations** across ALL runs (`r70b-leeky-dev64`, `r70b-l5`, `r70b-l6`, `r70b-l7`, `r70b-l8`, `r70b-other`, `r70b-heldout-balanced64`).
- Run `scripts/build_hard_dataset.py` with ALL 24 previous overlays (from `datasets/hard_cases/manifest.json`) PLUS the 5 new Round-70B overlays (`/tmp/r70b-l5/out.jsonl`, `/tmp/r70b-l6/out.jsonl`, `/tmp/r70b-l7/out.jsonl`, `/tmp/r70b-l8/out.jsonl`, `/tmp/r70b-other/out.jsonl`) = **29 cumulative overlays**!
- Verify rebuilt `datasets/hard_cases/manifest.json` and append a crisp **Round-70B Post-Sprint Prune Sweep #5 & Milestone-70 Held-Out** section to `docs/IMPLEMENTATION_RESULTS.md`, then commit cleanly (ONLY `docs/IMPLEMENTATION_RESULTS.md` — keep `datasets/` gitignored, do NOT edit `src/`, `test/`, or `docs/neon-review*.md`!).
