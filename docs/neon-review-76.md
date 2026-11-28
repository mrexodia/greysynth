# GreySynth Round-76 Spec: Zero-Tuning Baseline Audit on Leeky v2 (`core_64`: `660` Cases + `typed_64`: `208` Cases)

**Context:** Leeky's v2 benchmark (`datasets/leeky_v2/`, **5,000 cases total**, **0 overlaps** across all `47,537` existing dataset files!) has been prepared into `datasets/leeky_v2/adapted/` via `scripts/prepare_leeky_v2.py` (including full Schema-2 JSON AST -> `String_to_sexpr` conversion for `typed.jsonl`!).

Before making ANY v2-driven code changes, we establish a **100% honest, zero-tuning baseline** on the unchanged Round-73B binary (`a79118d7` + Round-75 test housekeeping):
- **Track 1 (`core_64`, `660` uniform 64-bit cases):**
  - `mba-core-capabilities-v2`: `448` cases (16 families)
  - `mba-oses-inspired-v2`: `190` cases (7 families)
  - `mba-regression-v2`: `22` cases (2 families)
- **Track 2 (`typed_64`, `208` mixed-width typed 64-bit cases):**
  - `mba-typed-boundaries-v2`: `200` cases (12 families — mixed widths, `extract`/`concat`/`zext`/`sext`, shifts/rotations, comparisons `eq`/`ult`/`slt`, `ite`, `udiv`/`urem`/`sdiv`/`srem`)
  - `mba-regression-v2`: `8` cases (1 family)

**STRICT RULES FOR ROUND 76:**
1. **NO `src/` or `test/` edits!** Audit the unchanged Round-75 HEAD binary only.
2. **RAM < 30 GB:** Always use `--workers 8`, exact R18 config (`/tmp/greysynth-bench/full-audit-after-config.json`), independent `mba_equiv` + `mba_proof` replay (`--timeout 30 --samples 256 --smt-timeout 2 --proof-timeout 5 --proof-process-timeout 90 --check-ground-truth`).
3. **STRICT ANTI-OVERFITTING DISCIPLINE:** Every v2 case has a deterministic `"split"` tag (`"dev"` 80% vs `"val"` 20%, plus `"regression"`). Report `"val"` split results in **AGGREGATE ONLY** — NEVER inspect individual `"val"` cases or tune on them! (And continue keeping v1's `datasets/leeky/adapted/heldout_balanced64/` untouched!)

---

## Step 1: Audit `datasets/leeky_v2/adapted/core_64/` (`660` Cases)
- Run `scripts/audit_dataset.py` on `datasets/leeky_v2/adapted/core_64/` -> `/tmp/r76-v2-core64/out.jsonl` (certs `/tmp/r76-v2-core64-certs`).

## Step 2: Audit `datasets/leeky_v2/adapted/typed_64/` (`208` Cases)
- Run `scripts/audit_dataset.py` on `datasets/leeky_v2/adapted/typed_64/` -> `/tmp/r76-v2-typed64/out.jsonl` (certs `/tmp/r76-v2-typed64-certs`).
- Verify whether all `208` Schema-2 converted cases parse cleanly and establish with **0 refutations** (and report any parser/verifier/unsupported edge cases explicitly!).

## Step 3: Score & Record Zero-Tuning Baseline
- Run `python3 scripts/score_leeky_v2.py /tmp/r76-v2-core64/out.jsonl /tmp/r76-v2-typed64/out.jsonl` to produce the full per-panel, family-equal-weighted, `dev`/`val`/`regression`, and per-family scoreboard.
- Verify **0 refutations** across all `868` cases!
- Record the complete **Round-76 Zero-Tuning Leeky-v2 Baseline** table in `docs/IMPLEMENTATION_RESULTS.md` and commit ONLY `docs/IMPLEMENTATION_RESULTS.md`.
