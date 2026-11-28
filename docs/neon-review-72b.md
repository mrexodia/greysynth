# GreySynth Round-72B Spec: Fix Round-72 Performance Regression (`target_1016`) & Complete Exact 2-Term Linear MBA + Common-Scalar Factoring

**Context:** Round 72 already exploded the newly pruned 254-row `core_hard` from `0` to `24+` brand-new exacts with `0` refutations — **even before** fixing two clear issues caught by code review of `src/greysynth/norm_linear.ml`:
1. **Smoke Regression (`tigress_lvl_8__target_1016`: `9 -> 9,310`, `pldi_poly/992`: `8 -> 14`):**
   In the 3-variable `factored3` loop (`norm_linear.ml:513-533`), `let left = synth2 ...` and `let right = synth2 ...` were constructed **unconditionally** for all `3 * 14 * 14 = 588` iterations (PLUS an inner 8-iteration assignment loop per pair!) BEFORE checking `if !gm land !hm = !target_mask`! On giant DAGs, that allocated thousands of wasted `E.binary` / `demorgan_not` AST nodes per call.
2. **Incomplete 2-Variable 2-Term Synthesis (`norm_linear.ml:850-871`):**
   - The `for b1 = 1 to 14` loop skipped subset pairs (`b1 ⊂ b2`), did NOT distinguish `truth(0,0) = true` (`(~B1)(0) = -1`) from `truth(0,0) = false` (`B1(0) = 0`), did NOT implement Case 2 (`c1 * (~B1) + c2 * B2`), Case 3 (`c1 * (~B1) + c2 * (~B2)`), OR common-scalar factoring `k * (B1 ± B2)`, and ran without a `cost expression <= 128` guard!

**STRICT RULES FOR ROUND 72B:**
1. **NO `src/proof/rewrite_proof.ml` changes!** Zero-SMT `linear_mba_mod2w` proofs only.
2. **NO held-out inspection or tuning!**
3. **Single focused file:** Only touch `src/greysynth/norm_linear.ml`, `test/round72_test.ml`, and `docs/IMPLEMENTATION_RESULTS.md`.

---

## Exact Fixes in `src/greysynth/norm_linear.ml`

### 1. Make 3-Variable `factored3` 100x Faster (Zero Wasted AST Allocations!)
Replace the `factored3` loop inside `boolean_candidates` (`count = 3 && cost expression <= 128`) AND also call the exact same fast helper in the `active_count = 3 && cost expression <= 128` two-value path:
- Precompute `gmask.(gbits)` and `hmask.(hbits)` ONCE per `(s, p, q)` (`14` entries each, outside the `gbits * hbits` nested loop!).
- Check `let gm = gmask.(gbits) and hm = hmask.(hbits)` FIRST with pure integer ops (`land`/`lor`/`lxor` against `target_mask`).
- **ONLY** when `(gm land hm = target_mask) || (gm lor hm = target_mask) || (gm lxor hm = target_mask)` construct `let left = synth2 ...` and `let right = synth2 ...`!
- Zero AST allocations on non-matching pairs (`< 5 microseconds` total per call!).

### 2. Complete Exact 2-Variable 2-Term Linear MBA Synthesis (Guarded by `cost expression <= 128`)
Replace the `for b1 = 1 to 14` block inside `if count = 2 && cost expression <= 128` with the exact 50-case solver:
- Define `offer_two_terms c1 e1 c2 e2`:
  - `let c1 = normalize c1 and c2 = normalize c2 in`
  - `offer_linear_sum Z.zero [ c1, e1; c2, e2 ];`
  - If `Z.equal c1 c2 && not (Z.equal c1 Z.zero)`: `offer (scale c1 (E.binary E.Plus e1 e2))`
  - If `Z.equal (normalize (Z.add c1 c2)) Z.zero && not (Z.equal c1 Z.zero)`:
    `offer (scale c1 (E.binary E.Minus e1 e2)); offer (scale c2 (E.binary E.Minus e2 e1))`
- Let `nonzeros = [| 2; 4; 6; 8; 10; 12; 14 |]` (the 7 nonzero 2-var Boolean functions with `truth(0,0) = false`).
- Helper `solve_pair b1 b2` for `c1 * bit(b1, i) + c2 * bit(b2, i) = shifted.(i)` (`i = 1..3`), handling BOTH disjoint AND subset pairs (`b1 ⊂ b2` or `b2 ⊂ b1`!):
  - Scan `i = 1..3`: if `p && not q` -> `c1 := Some shifted.(i)`; if `q && not p` -> `c2 := Some shifted.(i)`.
  - If `c1` is `Some v1` and `c2` is `None`: find `i ∈ 1..3` with `p && q` -> `c2 := Some (normalize (Z.sub shifted.(i) v1))`.
  - Symmetrically if `c2` is `Some v2` and `c1` is `None`: find `i ∈ 1..3` with `p && q` -> `c1 := Some (normalize (Z.sub shifted.(i) v2))`.
  - Verify all 3 rows `i = 1..3`; return `Some (c1, c2)` or `None`.
- Run all 3 exact cases (`50` trivial integer checks, `< 0.05 ms`):
  1. **Zero-offset (`Z.equal offset Z.zero`):** all `21` pairs `b1 < b2` in `nonzeros` -> `offer_two_terms c1 (synth2 b1) c2 (synth2 b2)`.
  2. **One complemented (`not (Z.equal offset Z.zero)`):** `let c1 = normalize (Z.neg offset) in` for each `b1` in `nonzeros`:
     - Compute `rem.(i) = normalize (Z.add shifted.(i) (if b1 land (1 lsl i) <> 0 then c1 else Z.zero))` for `i = 1..3`.
     - If all nonzero `rem.(i)` equal a single `c2`, let `b2` be the bitmask of `i ∈ 1..3` with `not (Z.equal rem.(i) Z.zero)`; if `b2 > 0`, call `offer_two_terms c1 (synth2 (15 lxor b1)) c2 (synth2 b2)`.
  3. **Two complemented (`not (Z.equal offset Z.zero)`):** all `21` pairs `b1 < b2` in `nonzeros`, if `solve_pair b1 b2 = Some (d1, d2)`:
     `let c1 = normalize (Z.neg d1) and c2 = normalize (Z.neg d2) in`
     if `Z.equal (normalize (Z.add c1 c2)) (normalize (Z.neg offset))` then
       `offer_two_terms c1 (synth2 (15 lxor b1)) c2 (synth2 (15 lxor b2))`.

---

## Verification & Fast-Sprint Gate

1. Strengthen `test/round72_test.ml` to assert ALL 5 strict size targets (`neureduce/542 <= 12`, `mba_flatten/1059 <= 8`, `pldi_nonpoly/169 <= 10`, `mba_flatten/744 <= 9`, `pldi_nonpoly/713 <= 10`) AND pass warning-clean `make test`.
2. Run benchmark gates (`--workers 8`, R18 config, independent `mba_equiv` + `mba_proof` replay, `0` refutations):
   - `datasets/hard_cases/regression_smoke/` (`62` rows) -> `/tmp/r72b-smoke/out.jsonl` (**MUST restore `62/62` proved & strict, `>= 57/58` exact, `<= 0.805x`, `target_1016 <= 13`!**).
   - Staged 122-row `mba_flatten` + `pldi_poly` + `pldi_nonpoly` + `neureduce` (`/tmp/r72-mpn-input`) -> `/tmp/r72b-mpn/out.jsonl` (verify `neureduce` hits `0` remaining = **100.0% exact** and measure total new exacts across all 4 suites!).
   - Refreshed 254-row `core_hard` -> `/tmp/r72b-core/out.jsonl`.
3. Record results in `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly.
