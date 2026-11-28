# GreySynth Round-72 Spec: Exact 2-Variable 2-Term Linear MBA Synthesis & O(1) 3-Variable Factored Boolean Synthesis

**Context:** Forensic analysis of the remaining non-Tigress frontier (`mba_flatten`: 72 rem, `pldi_poly`: 36 rem, `pldi_nonpoly`: 13 rem, `neureduce`: 1 rem) revealed that **101 of 121 remaining cases** are within **1–3 AST nodes** of exact ground truth due to two missing zero-SMT algebraic normal forms in `src/greysynth/norm_linear.ml`:
1. **2-variable 2-term linear MBAs** (`c1 * B1 + c2 * B2` with common-scalar factoring `k * (B1 ± B2)`):
   - e.g. `neureduce__line_0000542` (`15 -> 12 <= GT 13`, closing the VERY LAST remaining expression in all of `neureduce` to **100.0% exact!**):
     `-7 - 8*v0 - 15*v1 + 23*(v0 & v1) == 7*(v0 | ~v1) - 8*(v0 ^ v1)`
   - e.g. `mba_flatten__line_0001059` (`11 -> 8 <= GT 10`):
     `2*(~b) - 4*((~b) & x) == 2*((~x) - (x ^ b))`
   - e.g. `pldi_nonpoly__line_0000169` (`13 -> 10 <= GT 12`):
     `2*((~x) | b) - 4*((~x) & b) == 2*((x | ~b) - (x ^ b))`
2. **3-variable factored Boolean functions** (`synth2(a, b) op synth2(a, c)` for `op ∈ {And, Or, Xor}`):
   - e.g. `mba_flatten__line_0000744` & `pldi_nonpoly__line_0000745` (`12 -> 9 == GT 9`):
     `11 * (((x ^ y) & z) ^ ((~y) & x)) == 11 * ((x ^ y) & ~(y ^ z))`
   - e.g. `pldi_nonpoly__line_0000713` (`12 -> 10 == GT 10`):
     `6 * (((~(x ^ z)) & b) ^ (x & z)) == 6 * (~(x ^ z) & (b ^ x))`

**STRICT RULES FOR ROUND 72:**
1. **NO `src/proof/rewrite_proof.ml` changes!** Everything is proved with ZERO SMT via existing `linear_mba_mod2w`.
2. **NO held-out inspection or tuning!** Do NOT touch `datasets/leeky/adapted/heldout_balanced64/`.
3. **Single focused change:** Only touch `src/greysynth/norm_linear.ml`, `test/round72_test.ml`, `test/dune`, and `docs/IMPLEMENTATION_RESULTS.md`.

---

## Implementation (Inside `src/greysynth/norm_linear.ml` Only!)

### 1. Exact 2-Variable 2-Term Optimal Linear MBA Synthesis (`active_count = 2`)
Right after the existing `if count = 2 then ...` block (around `norm_linear.ml:799-811`), add a fast O(1) exact 2-term synthesizer whenever `not !saw_nonlinear && List.length active = 2` (projecting `target` onto its 4 active truth-table values `t0, t1, t2, t3` for atoms `u = atoms.(active.(0))`, `v = atoms.(active.(1))`, and `shifted = [| 0; t1 - t0; t2 - t0; t3 - t0 |]`):
- Reuse `synth2 u v bits` (for `bits ∈ 0..15`, where bit `0` is `(0,0)`, bit `1` is `(1,0)`, bit `2` is `(0,1)`, bit `3` is `(1,1)` — matching the existing `synth2` encoding in `norm_linear.ml:456-473`: `10 -> u`, `12 -> v`, `5 -> ~u`, `3 -> ~v`, `8 -> u&v`, `14 -> u|v`, `6 -> u^v`, `9 -> ~(u^v)`, `2 -> u&~v`, `4 -> ~u&v`, `11 -> u|~v`, `13 -> ~u|v`, `7 -> ~(u&v)`, `1 -> ~(u|v)`!).
- Define `offer_two_terms c1 e1 c2 e2`:
  - Normalize `c1`, `c2`. Call `offer_linear_sum Z.zero [ c1, e1; c2, e2 ]`.
  - **Common-scalar factoring:**
    - If `Z.equal c1 c2 && not (Z.equal c1 Z.zero)`: `offer (scale c1 (E.binary E.Plus e1 e2))`
    - If `Z.equal (normalize (Z.add c1 c2)) Z.zero && not (Z.equal c1 Z.zero)`:
      `offer (scale c1 (E.binary E.Minus e1 e2))`; `offer (scale c2 (E.binary E.Minus e2 e1))`
- Let `nonzeros = [ 2; 4; 6; 8; 10; 12; 14 ]` (the 7 nonzero 2-var Boolean functions with `truth(0,0) = false`).
- Helper `solve_pair b1 b2` for the 3-row system `c1 * bit(b1, i) + c2 * bit(b2, i) = shifted.(i)` (`i = 1, 2, 3`):
  - Check `i ∈ {1,2,3}` where `b1_i=1, b2_i=0` -> fixes `c1 = shifted.(i)`; where `b1_i=0, b2_i=1` -> fixes `c2 = shifted.(i)`.
  - If only one of `c1`/`c2` is fixed (subset pair), use any `i` with `b1_i=1, b2_i=1` to compute the other by subtraction.
  - Verify all 3 rows `i = 1, 2, 3`: `Z.equal (normalize (Z.add (if b1_i then c1 else 0) (if b2_i then c2 else 0))) shifted.(i)`. Return `Some (c1, c2)` or `None`.
- Evaluate all 3 exact 2-term cases (`50` trivial integer checks total, `< 0.05 ms`):
  1. **Zero-offset (`Z.equal t0 Z.zero`):** for all `21` pairs `b1 < b2` in `nonzeros`, if `solve_pair b1 b2 = Some (c1, c2)`, call `offer_two_terms c1 (synth2 u v b1) c2 (synth2 u v b2)`.
  2. **One complemented (`not (Z.equal t0 Z.zero)`):** `c1 = normalize (Z.neg t0)` is unique! For each `b1` in `nonzeros` (`7` choices):
     - Compute `rem.(i) = normalize (Z.add shifted.(i) (if bit b1 i then c1 else Z.zero))` for `i = 1, 2, 3`.
     - If all nonzero entries of `rem` are equal to a single `c2`, let `b2` be the bitmask of `i ∈ {1,2,3}` where `rem.(i) <> 0`; if `b2 > 0`, call `offer_two_terms c1 (synth2 u v (15 lxor b1)) c2 (synth2 u v b2)`.
  3. **Two complemented (`not (Z.equal t0 Z.zero)`):** for all `21` pairs `b1 < b2` in `nonzeros`, if `solve_pair b1 b2 = Some (d1, d2)`, set `c1 = normalize (Z.neg d1)` and `c2 = normalize (Z.neg d2)`; if `Z.equal (normalize (Z.add c1 c2)) (normalize (Z.neg t0))`, call `offer_two_terms c1 (synth2 u v (15 lxor b1)) c2 (synth2 u v (15 lxor b2))`.

### 2. O(1) Bitmask 3-Variable Factored Boolean Synthesis (`synth2(a, b) op synth2(a, c)`)
Factor out a single shared helper `synth2 width mask u v bits` (eliminating the 3 duplicated `synth2` definitions in `norm_linear.ml`!) and add a tiny bitmask helper `factored3_candidates a0 a1 a2 truth` called from **BOTH** `boolean_candidates` (`count = 3 && cost expression <= 128`, around line 474) **AND** the `active_count = 3` two-value path (around line 633):
- Pack the 8-element `truth` array into a single 8-bit integer `target_mask`.
- For each of the 3 choices of shared variable `(s, p, q) ∈ [ (0,1,2); (1,0,2); (2,0,1) ]`:
  - Precompute the 16-element array `gmask.(gbits)` = 8-bit truth mask of `g(atoms.(s), atoms.(p))`, and `hmask.(hbits)` = 8-bit truth mask of `h(atoms.(s), atoms.(q))`.
  - For `gbits = 1..14`, `hbits = 1..14` (skipping trivial constants `0`/`15` and single-var cases already handled by Shannon):
    - Check `(gm land hm) = target_mask` -> emit `E.binary E.And (synth2 s p gbits) (synth2 s q hbits)`
    - Check `(gm lor hm) = target_mask` -> emit `E.binary E.Or ...`
    - Check `(gm lxor hm) = target_mask` -> emit `E.binary E.Xor ...`
  - Only `3 * 14 * 14 = 588` integer bitmask checks (`< 5 microseconds`, ZERO inner assignment loop!).

---

## Verification & Fast-Sprint Gate

1. Add `test/round72_test.ml` (wired into `test/dune`) proving via `Rewrite.accepts_compositional` (ZERO SMT) that:
   - `neureduce__line_0000542` (`-7 - 8*v0 - 15*v1 + 23*(v0 & v1)`) simplifies to `<= 12` (beats GT 13!)
   - `mba_flatten__line_0001059` (`2*(~b) - 4*((~b) & x)`) simplifies to `<= 8` (beats GT 10!)
   - `pldi_nonpoly__line_0000169` (`2*((~x) | b) - 4*((~x) & b)`) simplifies to `<= 10` (beats GT 12!)
   - `mba_flatten__line_0000744` (`11 * (((x ^ y) & z) ^ ((~y) & x))`) simplifies to `<= 9` (exact GT 9!)
   - `pldi_nonpoly__line_0000713` (`6 * (((~(x ^ z)) & b) ^ (x & z))`) simplifies to `<= 10` (exact GT 10!)
2. Pass full warning-clean `make test`.
3. Run fast-sprint benchmark gates (`--workers 8`, R18 config, independent `mba_equiv` + `mba_proof` replay, `0` refutations):
   - `datasets/hard_cases/regression_smoke/` (`62` rows) -> `/tmp/r72-smoke/out.jsonl` (require `62/62` proved & strict, `>= 57/58` exact, `<= 0.805x`).
   - Refreshed `datasets/hard_cases/core_hard/` (`254` rows) -> `/tmp/r72-core/out.jsonl` (measure brand-new exacts & geomean jump vs R71's `r71-core`!).
   - All `122` remaining rows of `mba_flatten` (`72`) + `pldi_poly` (`36`) + `pldi_nonpoly` (`13`) + `neureduce` (`1`) staged in `/tmp/r72-mpn-input` -> `/tmp/r72-mpn/out.jsonl` (verify `neureduce` hits **0 remaining = 100.0% exact** and measure exact drops across `mba_flatten`, `pldi_poly`, `pldi_nonpoly`!).
4. Record results in `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly.
