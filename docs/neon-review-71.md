# GreySynth Round-71 Spec: Maximal-Additive-Root Gating for `mask_bucket_linear_sum_candidate`

**Context:** Round 70B shattered **`98.061%`** exact corpus-wide (`51,626 / 52,647`, `+184` new exacts, `0` refutations) and set all-time records on strictly held-out `mba-balanced-v1` (`1.6919x`, `112/112` strict, `53/112` exact) and Leeky `dev_64` (`582/880` exact). However, forensic diffing of `r66-leeky-dev64` vs `r70b-leeky-dev64` exposed **91 budget regressions** (e.g., `c731a7cf74ac2d9b_w64: 39 -> 3,580` at `4.93s`, `b5f9fe24f9575413_w64: 120 -> 500`, `bce6f5a378777d5f_w64: 439 -> 869`, and `mba-frontier64-v1` drifting `16.48x -> 18.96x`).

**Root Cause:** In `src/greysynth/normalization.ml:283-289`, `mask_bucket_linear_sum_candidate` currently runs inside `visit` on **every internal `Plus`/`Minus` prefix node** of a left-skewed additive spine (calling `linear_candidates_with_rings` 100+ times per expression on incomplete half-buckets and exhausting the 5s preprocessing budget before `gf2_masked_xor` / `dag-linear-mba` finish).

**STRICT RULES FOR ROUND 71:**
1. **NO `src/proof/rewrite_proof.ml` changes!** Zero-SMT compositional proofs only.
2. **NO held-out inspection or tuning!** Do NOT touch `datasets/leeky/adapted/heldout_balanced64/`.
3. **Single focused change:** Only touch `src/greysynth/normalization.ml`, `src/greysynth/norm_nonlinear.ml`, `test/round71_test.ml`, `test/dune`, and `docs/IMPLEMENTATION_RESULTS.md`.

---

## Implementation (2 Surgical Edits)

### 1. Run `mask_bucket_linear_sum_candidate` ONLY at Maximal Additive Roots (`src/greysynth/normalization.ml`)
- Remove the unconditional `mask_bucket_linear_sum_candidate` block from inside `visit` (`normalization.ml:283-289`).
- Instead, define a bounded helper inside `dag_bottom_up_simplify`:
  ```ocaml
  let mask_bucket_calls = ref 0 in
  let try_mask_bucket node =
    match node with
    | E.Binary { f = (E.Plus | E.Minus); _ }
      when not (should_stop ()) && !mask_bucket_calls < 12
           && cost node >= 24 && cost node <= 16_384 ->
        incr mask_bucket_calls;
        (match mask_bucket_linear_sum_candidate cost node with
        | Some (candidate, ring_equalities, linear_mba_equalities)
          when Rewrite.accepts_compositional ~pass:"dag-mask-bucket-linear"
                 ~equalities:[] ~ring_equalities ~linear_mba_equalities
                 node candidate -> candidate
        | _ -> node)
    | _ -> node
  in
  ```
- Invoke `try_mask_bucket` **ONLY at maximal additive roots** (so `memo` stays a single table with zero duplicate traversals and zero calls on internal `Plus`/`Minus` prefix nodes!):
  - In `rebuilt` (`normalization.ml:171-180`):
    - For `E.Binary { f = (E.Plus | E.Minus); x; y; _ }` and `E.Unary { f = E.Minus; x; _ }`: keep plain `visit x` / `visit y` (do NOT call `try_mask_bucket` on additive children!).
    - For ALL other operators (`Not`, `And`, `Or`, `Xor`, `Mul`, `Ite`, other unary/binary): wrap visited children with `try_mask_bucket (visit child)` (before `semantic_child` on bitwise ops, and directly on `Mul`/`Ite`/etc.).
  - At the root of `dag_bottom_up_simplify`: apply `try_mask_bucket` to the result of `visit expression`!

### 2. Tighten Cost Cap & Avoid Giant Ring Expansion Inside Buckets (`src/greysynth/norm_nonlinear.ml`)
- In `mask_bucket_linear_sum_candidate` (`norm_nonlinear.ml:720-790`):
  - Lower the entry guard from `cost expression > 32_768` to `cost expression > 16_384`.
  - Call `check_timeout ()` at the start of each bucket inside `List.map`.
  - For each bucket `original`: use `linear_candidates_with_rings ~max_atoms:6 cost original` only when `cost original <= 512`; for `cost original > 512`, call `linear_candidates ~max_atoms:6 cost original |> List.map (fun c -> c, [], original)` directly (avoiding expensive ring expansion on giant sums).

---

## Verification & Benchmarks

1. Add `test/round71_test.ml` (wired into `test/dune`):
   - Verify a masked additive sum wrapped inside `Mul`/`Xor` still collapses cleanly via `dag_bottom_up_simplify ~zero_smt:true` and replays with `mba_proof` / `Rewrite.accepts_compositional`.
   - Verify `make test` passes cleanly with zero warnings.
2. Run 3 benchmark gates (`--workers 8`, R18 config `/tmp/greysynth-bench/full-audit-after-config.json`, independent `mba_equiv` + `mba_proof` replay, `0` refutations):
   - `datasets/hard_cases/regression_smoke/` (`62` rows) -> `/tmp/r71-smoke/out.jsonl` (target: `62/62` proved & strict, `>= 57/58` exact, `<= 0.805x`).
   - `datasets/leeky/adapted/dev_64/` (`884` rows) -> `/tmp/r71-leeky-dev64/out.jsonl` (target: recover `c731a7cf74ac2d9b_w64 -> <= 39`, recover `mba-frontier64-v1` below `16.5x`, beat R70B's `582/880` exact & `1.8158x` geomean!).
   - Refreshed `datasets/hard_cases/core_hard/` (`254` rows) -> `/tmp/r71-core/out.jsonl` (establish clean 254-row baseline, `0` refutations, `254/254` strict).
3. Record results in `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly (only code/test/doc files, keep `datasets/` gitignored).
