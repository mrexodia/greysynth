# GreySynth Round-75 Spec: `test/dune` Housekeeping — Eliminate Stale `all_non_exact/` Dependencies & Restore 100% Green `make test`

**Context:** Prune Sweeps #5 and #6 (`R70B` and `R74`) solved and pruned 11 benchmark cases out of `datasets/hard_cases/all_non_exact/` (pushing corpus-wide exact to `98.245%` and `19/32` suites to `100.0%` exact!). Because `test/dune` referenced those 11 now-solved paths inside `all_non_exact/`, `dune runtest` currently fails with `No rule found for ...`.

**Missing paths in `test/dune` (all 11 were solved to exact GT & pruned):**
- `round52_test`: `mba_flatten__line_0001870.json`, `tigress_lvl_5__target_6350.json`
- `round53_test`: `tigress_lvl_5__target_1514.json`, `tigress_lvl_5__target_2923.json`
- `round54_test`: `mba_flatten__line_0000046.json`, `mba_obfuscator__target_1565.json`
- `round72_test`: `mba_flatten__line_0000744.json`, `mba_flatten__line_0001059.json`, `neureduce__line_0000542.json`, `pldi_nonpoly__line_0000169.json`, `pldi_nonpoly__line_0000713.json`

**STRICT RULES FOR ROUND 75:**
1. **NO `src/` changes!** Only touch `test/dune`, `test/round52_test.ml`, `test/round53_test.ml`, `test/round54_test.ml`, `test/round72_test.ml`, and `docs/IMPLEMENTATION_RESULTS.md`.
2. **NO dataset files committed!** Keep `datasets/` gitignored.

---

## Exact Cleanup

1. **`test/round72_test.ml` & `test/dune`:**
   - Make `round72_test` completely self-contained (zero `../datasets/` file deps in `test/dune`!), constructing the 5 algebraic expressions inline via `Libterm.Sexpr.Expr` (just like `round71_test.ml` and `round73_test.ml`) and asserting BOTH size reduction (`<= 12`, `<= 8`, `<= 10`, `<= 9`, `<= 10`) AND `Rewrite.accepts_compositional` proof acceptance:
     - `-7 - 8*v0 - 15*v1 + 23*(v0 & v1)` -> `<= 12`
     - `2*(~b) - 4*((~b) & x)` -> `<= 8`
     - `2*((~x) | b) - 4*((~x) & b)` -> `<= 10`
     - `11 * (((x ^ y) & z) ^ ((~y) & x))` -> `<= 9`
     - `6 * (((~(x ^ z)) & b) ^ (x & z))` -> `<= 10`
2. **`test/round52_test.ml`, `test/round53_test.ml`, `test/round54_test.ml` & `test/dune`:**
   - Remove the 6 pruned `all_non_exact/` paths from `test/dune` and update the corresponding `Sys.argv` length checks & `maximum` lists in `round52_test.ml`, `round53_test.ml`, and `round54_test.ml` to run cleanly on their remaining existing fixture paths (keeping `round52_test` on `pldi_poly/682` + `c_mba/483`, `round53_test` on `tigress_l5/1776`, and `round54_test` on the three `dev_64` fixtures `aa47d91d`, `7507b896`, `7a3c5b52`).
   - Verify EVERY `../datasets/...` dependency remaining in `test/dune` exists on disk.
3. **Full Verification Gate:**
   - Run the complete `make test` (`GREYSYNTH_REQUIRE_SOLVER=1 dune runtest && python3 test/audit_test.py && python3 -m unittest scripts/test_adapt_dataset.py`) inside Docker and confirm **100% pass with 0 warnings and 0 errors**!
   - Append a brief Round-75 housekeeping note to `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly.
