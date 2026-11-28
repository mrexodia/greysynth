# GreySynth Round-73B Spec: Precompute 3-Variable `factored3` Bitmasks & Eliminate Unconditional AST Allocations

**Context:** Rounds 72–73 delivered **+66+ brand-new exacts** (`+57` on `mba_flatten`/`pldi_poly`/`pldi_nonpoly`/`neureduce` bringing `neureduce` to **100.0% exact**, `+6` on `Tigress L5`, `+3+` on `qsynth_ea`, `+37` on refreshed `core_hard`) with **0 refutations**. However, `regression_smoke` is still at `55/58` (`0.9141x`) instead of `57/58` (`0.8005x`) solely because `pldi_poly__line_0000992` (`8 -> 14`, `2.85s -> 4.61s`) and `tigress_lvl_8__target_1016` (`9 -> 9,309`, `11.37s -> 18.69s`) are slowed down by the unoptimized `factored3` loop introduced in Round 72 (`src/greysynth/norm_linear.ml:510-545`), where `let left = synth2 ...` and `let right = synth2 ...` are constructed **unconditionally** for all `588` iterations (PLUS an inner 8-iteration loop per pair) BEFORE checking whether the bitmasks match `target_mask`!

**STRICT RULES FOR ROUND 73B:**
1. **NO `src/proof/rewrite_proof.ml` changes!**
2. **NO held-out inspection or tuning!**
3. **ONE single surgical change:** Only touch the `factored3` loop in `src/greysynth/norm_linear.ml` (and `docs/IMPLEMENTATION_RESULTS.md`).

---

## Exact Fix (`src/greysynth/norm_linear.ml:510-545`)

Replace the `List.iter (fun (s, p, q) -> ...)` loop inside `boolean_candidates` (`count = 3 && cost expression <= 128`) with a zero-allocation precomputed bitmask loop:
```ocaml
        let target_mask = ref 0 in
        Array.iteri (fun index value ->
            if value then target_mask := !target_mask lor (1 lsl index)) truth;
        let target_mask = !target_mask in
        let mask_of bits a b =
          let m = ref 0 in
          for assignment = 0 to 7 do
            let idx =
              (if assignment land (1 lsl a) <> 0 then 1 else 0)
              lor (if assignment land (1 lsl b) <> 0 then 2 else 0)
            in
            if bits land (1 lsl idx) <> 0 then m := !m lor (1 lsl assignment)
          done;
          !m
        in
        List.iter (fun (s, p, q) ->
          let gmask = Array.init 15 (fun bits -> mask_of bits s p)
          and hmask = Array.init 15 (fun bits -> mask_of bits s q) in
          for gbits = 1 to 14 do
            let gm = gmask.(gbits) in
            for hbits = 1 to 14 do
              let hm = hmask.(hbits) in
              let m_and = (gm land hm) = target_mask
              and m_or = (gm lor hm) = target_mask
              and m_xor = (gm lxor hm) = target_mask in
              if m_and || m_or || m_xor then (
                let left = synth2 atoms.(s) atoms.(p) gbits
                and right = synth2 atoms.(s) atoms.(q) hbits in
                if m_and then shannon := E.binary E.And left right :: !shannon;
                if m_or then shannon := E.binary E.Or left right :: !shannon;
                if m_xor then shannon := E.binary E.Xor left right :: !shannon)
            done
          done) [ 0,1,2; 1,0,2; 2,0,1 ]);
```
Also cap the total `factored3` matches emitted per call if desired (or keep all — typically 0–4 matches!), and verify `pldi_poly__line_0000992` and `tigress_lvl_8__target_1016` recover completely!

---

## Fast Verification Gate

1. Pass warning-clean `make test` (all existing tests including `round72_test` & `round73_test`).
2. Run `regression_smoke` (`62` rows, `--workers 8`, R18 config, independent `mba_equiv` + `mba_proof` replay, `0` refutations) -> `/tmp/r73b-smoke/out.jsonl`.
   - **Target:** **`62/62` proved & strict, `57/58` exact, `<= 0.805x`, `pldi_poly__line_0000992 <= 10`, `tigress_lvl_8__target_1016 <= 13`!**
3. If `r73b-smoke` hits `57/58` & `<= 0.805x`, ALSO run a quick `dev_64` check (`/tmp/r73b-leeky-dev64/out.jsonl`) to measure the combined Round 71 + 72 + 72B + 73 + 73B impact on Leeky `dev_64`!
4. Record results in `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly.
