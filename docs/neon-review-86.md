# Neon Review 86 — Leeky v2 Core Wave 5B (Unshadow `low_zero_algebra_candidate` & O(1) Abstract-Pair Proofs for `boolean_pair_sum_candidate`)

## Forensic Diagnosis of Round 85 (`a0fac71`, held unpushed pending this fix)
Round 85 passed `make test` and matched our `r85-smoke` record (`0.8005x`, `0` refutations), but `r85-v2-core64` showed `crossed-radix-phase-products` still at `0/18` and `mba-oses-inspired-v2` regressing `78 -> 73` (`oses-skew-cube-product-differences` `8/18 -> 5/18`).

Read-only diagnostics on `dev` cases immediately exposed **two crystal-clear bugs**:
1. **Un-decomposed `low_zero_product ()` & `bilinear_nilpotent ()` in `peepholes` SHADOWED AND KILLED `low_zero_algebra_candidate`!**
   - In `local_candidates` (`src/greysynth/norm_probes.ml` lines 86, 120, 305–313), `peepholes` runs BEFORE `low_zero_algebra_candidate` and emits the **exact same `candidate.expr`** with a single un-decomposed SMT edge (which times out in Bitwuzla). Then `List.rev !candidates |> List.filter (Nodes.mem seen)` **deduplicates and discards `low_zero_algebra_candidate`'s fast O(1) mask-bridge proof**!
   - Likewise, in `dag_bottom_up_simplify` (`src/greysynth/normalization.ml` line 462), `dag-peephole-pre-ring` tries `low_zero_product` first, burning `0.15s` of `smt_budget` per node before `dag-low-zero-algebra` can even run!
   - Proof: in `9bb55940444bda1b_w64`, `cert passes` had **ZERO** `dag-low-zero-algebra` or `low-zero-algebra` edges!
2. **`boolean_pair_sum_candidate` passed huge multi-variable bitwise pairs to `linear_mba_equal`, causing 6+ second truth-table timeouts!**
   - On `92da1c56052db567_w64` (`oses-skew-cube-product-differences`, regressed `24 -> 157`), `r85` spent `6.42s` and timed out (`has_timed_out: True`, vs `< 1s` in R84) because `linear_mba_equal` recursed inside 8–10-variable bitwise operands of `(a & b) + (a | b)` and built $2^{10}$ truth tables!
   - Meanwhile, passing `(left, right)` as an **SMT edge** (`~equalities:pair_equalities`) lets `Rewrite_proof.abstract_pair` abstract `a -> $v0, b -> $v1` into **2 variables**, so Bitwuzla proves `($v0 & $v1) + ($v0 | $v1) == $v0 + $v1` in **0.3 ms** regardless of how many variables are inside `a` and `b`!

**Strict anti-overfitting rule:** NEVER inspect any `"val"` case in `datasets/leeky_v2/adapted/` or any case in v1 `heldout_balanced64/`. Report `"val"` in aggregate only via `scripts/score_leeky_v2.py`.

---

## Scope & Implementation Spec (**ZERO `src/proof/rewrite_proof.ml` edits!**)

### 1. Remove Duplicate Un-Decomposed `low_zero_product ()` and `bilinear_nilpotent ()` from `peepholes`
**Files:** `src/greysynth/norm_peepholes.ml`, `src/greysynth/normalization.ml`
- In `peepholes` (`src/greysynth/norm_peepholes.ml`), **remove** `low_zero_product ()` and `bilinear_nilpotent ()` from the returned candidate list (keep `xor_delta ()` and `parity_xor ()`!).
  - `low_zero_algebra_candidate` ALREADY handles all three cases (`truncated_product`, `nilpotent`, `bilinear`) with O(1) compositional mask-bridge proofs — removing the duplicate un-decomposed versions eliminates both `local_candidates` deduplication shadowing AND `dag-peephole-pre-ring` SMT budget burn!
- Also verify in `low_zero_algebra_candidate` (`src/greysynth/norm_peepholes.ml`) that `bilinear ()` handles `xor_delta` forms OR that `xor_delta ()` runs inside `dag-peephole-pre-ring` right before `dag-low-zero-algebra` AND inside `local_candidates`:
  - Check why `dag-peephole-pre-ring` ran at `cost <= 512` before `dag-low-zero-algebra`: when `dag-peephole-pre-ring` turns `U + (-2)*(U & A)` into `(U ^ A) - A` on the child, then `dag-low-zero-algebra` visits the parent `lo32(B) * ((U ^ A) - A)` -> `B * ((U ^ A) - A)` -> and then visits the grandparent `((U ^ A) * (B ^ V)) - (...)` -> **`A * B`** in ONE single bottom-up pass!
  - Also check `dag-low-zero-algebra` in `normalization.ml` line 473: ensure `try_smt` doesn't skip it because of `zero_smt = true` in post-`egraph` cleanup, or ensure `local_candidates` (`norm_probes.ml` line 120) ALSO runs `low_zero_algebra_candidate` cleanly (now unshadowed!) with `allow_equal_cost = false` (since `truncated_product`, `nilpotent`, and `bilinear` ALL strictly decrease cost!).

### 2. Switch `boolean_pair_sum_candidate` from `linear_mba_equalities` to O(1) `abstract_pair` SMT Edges + Bounded Call Cap
**Files:** `src/greysynth/norm_nonlinear.ml`, `src/greysynth/normalization.ml`
- In `boolean_pair_sum_candidate` (`src/greysynth/norm_nonlinear.ml`):
  - Return `(candidate, pair_smt_equalities, ring_equalities)` (where `pair_smt_equalities` are the 2-operand identities `((a & b) + (a | b), a + b)`, etc. — proved in `0.3 ms` by `abstract_pair` -> 2-variable Bitwuzla, NEVER blowing up $2^n$ truth tables in `linear_mba_equal`!).
  - Restrict to the strictly simplifying / canonicalizing pairs (or all 6 pairs) AND guard in `dag_bottom_up_simplify` (`normalization.ml`):
    - Add a counter `boolean_pair_calls = ref 0` (cap `32`),
    - Only run when `cost !result <= 512 && !boolean_pair_calls < 32`,
    - Verify via `try_smt (fun () -> Rewrite.accepts_compositional ~timeout:0.15 ~pass:"dag-boolean-pair-sum" ~equalities:pair_smt_equalities ~ring_equalities !result candidate)`.
  - Also check why `24949dcef27c42a2_w64` (`order-three-dual-readouts`, `cost = 1620`) STILL kept `(((x0*x1) & (x2^x3)) + ((x0*x1) | (x2^x3)))` in R85:
    - Wait: in `24949dcef27c42a2_w64`, `(((x0*x1) & (x2^x3)) + ((x0*x1) | (x2^x3)))` has `cost = 15 <= 512`, so once `boolean_pair_sum_candidate` uses `abstract_pair` SMT (`0.3 ms`) and doesn't time out, check in `test/round86_test.ml` that `((x0*x1) & (x2^x3)) + ((x0*x1) | (x2^x3))` collapses to `(x0*x1) + (x2^x3)` in `< 2 ms` AND that a nested `order-three-dual-readouts` expression with `((x0*x1) & (x2^x3)) + (Z + (1 + ((x0*x1) | (x2^x3))))` collapses completely!

---

## Verification & Acceptance Gates
1. **ZERO changes to `src/proof/rewrite_proof.ml`!**
2. Add `test/round86_test.ml` testing **end-to-end through `G.run_preprocessing_portfolio` (or `Normalization.normalize`) + `P.verify`**:
   - Full `crossed-radix-phase-products`-style expression wrapped in outer `(x2 & x3) ^ (((2^32 * H1) ^ (x4|x5)) * ((x0*x1) ^ (2^32 * H2)) - (lo32(x0*x1)*(2^32*H1 + (-2)*((2^32*H1) & (x4|x5))) + lo32(x4|x5)*(((x0*x1) ^ (2^32*H2)) - (x0*x1))))` -> **MUST collapse to cost `<= 11` (`(x2 & x3) ^ ((x4 | x5) * (x0 * x1))`) in `< 1s` with independent `P.verify` replay!**
   - Deep `boolean_pair_sum_candidate` with 10-variable nonlinear `a, b` -> **MUST collapse in `< 20 ms` (no $2^{10}$ `linear_mba_equal` blowup!) with independent `P.verify` replay!**
3. Full warning-clean `make test` MUST pass 100%.
4. **Smoke Regression Gate (`--workers 8`):**
   - Audit `datasets/hard_cases/regression_smoke` -> `/tmp/r86-smoke/out.jsonl`.
   - Must hold: `62/62` proved, `0` refutations, `0` timeouts, `62/62` strict, `>= 57/58` exact, `<= 0.805x`.
5. **Leeky v2 `core_64` Benchmark (`--workers 8`):**
   - Audit `datasets/leeky_v2/adapted/core_64` (`660` cases) -> `/tmp/r86-v2-core64/out.jsonl`.
   - Score with `python3 scripts/score_leeky_v2.py /tmp/r86-v2-core64/out.jsonl` -> `/tmp/r86-v2-core64-score.txt`.
   - Verify `660/660` proved, **`0` refutations**, **ZERO regression on `oses-skew-cube-product-differences` / `mba-oses-inspired-v2`**, and huge breakthrough on `crossed-radix-phase-products` (`0/18 -> ~18/18`!) + `order-three-dual-readouts` (`6/18 -> ~15+/18`!) + `core/val`!
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage`.
