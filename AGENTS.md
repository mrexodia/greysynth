# GreySynth Repository Engineering Rules

## Performance & Feedback Loops
> **Slowness is a bug. Never mistake patience for progress. When a workflow drags, stop waiting it out; diagnose the bottleneck, fix it before you run it again, and record reusable findings in your project notes.**

Concrete standards for this repo:
- **Always profile before repeating a slow benchmark or test loop.** If a 660-case audit or test suite drags, inspect per-stage wall times (normalization, OES, CHS, `mba_equiv`, `mba_proof`, scoring scripts) and fix the dominant waste before running it again.
- **Proof-first auditing:** When `--proof-checker` (`mba_proof`) is enabled, pass `--proof-first --ground-truth-costs-only` to `scripts/audit_dataset.py` during development loops so independent compositional certificate replay (`~0.2s/case`) runs *before* redundant 2-second whole-expression SMT queries, without sacrificing any proof soundness.
- **Respect `total_timeout` strictly:** Every pass, solver call, and synthesis sub-invocation in `greysynth_cli` must clamp its local timeout to the remaining global budget and check `check_timeout ()` inside inner loops. A 5s budget must not overrun to 12–17s.
- **Fast inner loop vs. full pre-commit gate:** Run targeted dev self-checks and fast unit/proof-kernel tests during iteration; run full `DUNE_CONFIG__JOBS=1 make test` and full `--workers 8` audits before committing.

## Proof Soundness & Anti-Overfitting Guardrails
- **Untrusted candidate generators, strict proof-gated acceptance:** Every simplification must pass `Rewrite.accepts` / `Rewrite.accepts_compositional` and independently replay via `mba_proof`. Maintain **0 refuted outputs** and **0 unknowns**; never count `unknown`, timeout, or finite-sample agreement as proof.
- **Proof kernel discipline (`src/proof/rewrite_proof.ml`):** Avoid editing the proof kernel unless strictly required. Any change to `src/proof/rewrite_proof.ml` requires line-by-line review plus positive and negative Bitwuzla cross-tests in `test/proof_test.ml`.
- **General, width-polymorphic algebra only:** Never hardcode constants, variable names, bitwidths, or benchmark patterns.
- **Strict holdout isolation:** Never inspect individual cases of `datasets/leeky_v2/adapted/` `"val"` splits or `datasets/leeky/adapted/heldout_balanced64/` (`mba-balanced-v1`) — report aggregate metrics only.
- **Resource ceiling:** Keep Docker container RAM safely under ~30 GB (`--workers 8`, run multi-suite audits sequentially).
