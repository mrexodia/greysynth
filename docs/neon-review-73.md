# GreySynth Round-73 Spec: Two's-Complement `~(x - 1) == -x` / `(c*x) - 1 == ~((-c)*x)` & Signed-Additive `canonical_ac_atom` (`Tigress L5–L8` + `c_mba_obfuscator` + `qsynth_ea`)

**Context:** Round 72B just closed **`+57+ / 122`** brand-new exacts on `mba_flatten` / `pldi_poly` / `pldi_nonpoly` / `neureduce` (`neureduce` reached **100.0% exact — suite #18/32!**; `core_hard` jumped to **`37/254` brand-new exacts** with `0` refutations!). Forensic analysis of the remaining `Tigress L5` (`153` rem), `c_mba_obfuscator` (`30` rem), and `qsynth_ea` (`59` rem) frontier revealed three missing, 100% general two's-complement & additive-canonicalization identities:
1. **`(c * body) - 1 == ~((-c) * body)`** (`norm_peepholes.ml:75-87` already handles `(-1) + (c * body)` but missed `Minus(Mul(c, body), 1)`!):
   - `tigress_l5/target_1514` (`17 -> 5` exact GT): `(0x4c * x1) + ((((-0x4c * x1) - 1) & x0) + ((0x4c * x1) & x0))`
   - `tigress_l5/target_4671` (`11 -> 7` exact GT): `(0x40 * x1) + (A & ((0xc0 * x1) - 1))` (8-bit `-0xc0 = 0x40`)
2. **`~((-1) + x) == -x` and `~(x - 1) == -x`** (`norm_peepholes.ml:30-32` handled `~(x - 1)` but missed `~((-1) + x)` & `~(x + (-1))`; `demorgan_not` in `norm_linear.ml` missed both!):
   - `c_mba_obfuscator/target_2008` (`9 -> 7` exact GT): `(x0 + x1) - ((-1 + x1) & x0) == x1 + (x0 & (-x1))`
   - `c_mba_obfuscator/target_456` (`11 -> 6 <= GT 8`): `x1 - (((-1 + x0) & (x1 - x2)) + x2) == (x1 - x2) & (-x0)`
3. **Signed-additive `E.Minus` canonicalization in `canonical_ac_atom`** (`norm_linear.ml:143-159` only flattens `E.Plus` & `E.Mul`, missing `E.Minus`!):
   - `tigress_l5/target_2719` (`18 -> 7` exact GT): `(-2 * ((~((x2 - x3) - x1)) & x0)) + ((x2 - (x1 + x3)) ^ x0) == (x2 - x1 - x3) - x0`
4. **Cleanup from Round 72:** Move `let left = synth2 ...` and `let right = synth2 ...` in `factored3` (`norm_linear.ml:513-533`) inside the matching `if` (with precomputed 14-entry `gmask`/`hmask`) so zero AST nodes are allocated on non-matches, restoring `regression_smoke` to `57/58` exact & `0.8005x`!

**STRICT RULES FOR ROUND 73:**
1. **NO `src/proof/rewrite_proof.ml` changes!** Zero-SMT `ring_mod2w` + `linear_mba_mod2w` proofs only.
2. **NO held-out inspection or tuning!** Do NOT touch `datasets/leeky/adapted/heldout_balanced64/`.
3. **Focused edits:** Only touch `src/greysynth/norm_peepholes.ml`, `src/greysynth/norm_linear.ml`, `test/round73_test.ml`, `test/dune`, and `docs/IMPLEMENTATION_RESULTS.md`.

---

## Implementation

### 1. Missing Two's-Complement Peepholes (`src/greysynth/norm_peepholes.ml`)
- Right after `| E.Unary { f = E.Not; x = E.Binary { f = E.Minus; x = base; y = one; _ }; _ } when is_number Z.one one -> [ E.unary E.Minus base ]` (lines 30–32), add:
  ```ocaml
  | E.Unary { f = E.Not; x = E.Binary { f = E.Plus; x = E.Cst fill; y = base; _ }; _ }
  | E.Unary { f = E.Not; x = E.Binary { f = E.Plus; x = base; y = E.Cst fill; _ }; _ }
    when Bitvector.is_fill fill -> [ E.unary E.Minus base ]
  ```
- Right after the `Plus(fill, Mul(...))` block (lines 75–87), add:
  ```ocaml
  | E.Binary { f = E.Minus;
               x = E.Binary { f = E.Mul; x = E.Cst coefficient; y = body; _ };
               y = one; _ }
  | E.Binary { f = E.Minus;
               x = E.Binary { f = E.Mul; x = body; y = E.Cst coefficient; _ };
               y = one; _ }
    when is_number Z.one one ->
      let positive = Bitvector.neg coefficient in
      [ E.unary E.Not (E.binary E.Mul (E.constant positive) body) ]
  ```
  (Strictly smaller by 1 node: `(c * body) - 1` has cost `4 + cost body`, while `~((-c) * body)` has cost `3 + cost body`!)

### 2. `demorgan_not`, Signed-Additive `canonical_ac_atom`, and Fast `factored3` (`src/greysynth/norm_linear.ml`)
- In `demorgan_not` (lines 31–44), add:
  ```ocaml
  | E.Binary { f = E.Minus; x = a; y = one; _ } when is_number Z.one one ->
      choose [ direct; E.unary E.Minus a ]
  | E.Binary { f = E.Plus; x = E.Cst fill; y = a; _ }
  | E.Binary { f = E.Plus; x = a; y = E.Cst fill; _ }
    when Bitvector.is_fill fill ->
      choose [ direct; E.unary E.Minus a ]
  ```
- In `canonical_ac_atom` (lines 143–159):
  - Extend `E.Plus` to handle `E.Plus | E.Minus | E.Unary { f = E.Minus; _ }`:
    flatten `Plus (x, y)` with `(sign, x)` & `(sign, y)`, `Minus (x, y)` with `(sign, x)` & `(not sign, y)`, unary `Minus x` with `(not sign, x)`. If `<= 4` leaf terms, represent each `(true, t)` as `t` and `(false, t)` as `E.unary E.Minus t`, sort by `E.compare`, rebuild with `build_balanced E.Plus`, and call `record_ring original canonical`!
    (Keep `E.Mul` flattening unchanged!)
  - Verify `((x2 - x3) - x1)` and `(x2 - (x1 + x3))` both canonicalize to `(-x1) + (-x3) + x2` with a sound `ring_mod2w` bridge!
- In `factored3` (`norm_linear.ml:510-533`):
  - Precompute `let gmask = Array.make 15 0 and hmask = Array.make 15 0 in` outside the `gbits * hbits` nested loop, and ONLY call `synth2` when `(gm land hm = !target_mask) || (gm lor hm = !target_mask) || (gm lxor hm = !target_mask)`.

---

## Verification & Fast-Sprint Gate

1. Add `test/round73_test.ml` (wired into `test/dune`) proving via `dag_bottom_up_simplify ~zero_smt:true` / `Rewrite.accepts_compositional` (ZERO SMT) that:
   - `tigress_l5/target_1514` core `(0x4c*x1) + ((((-0x4c*x1) - 1) & x0) + ((0x4c*x1) & x0))` collapses to `<= 5`!
   - `tigress_l5/target_4671` core `(0x40*x1) + (x0 & ((0xc0*x1) - 1))` (8-bit) collapses to `<= 5`!
   - `tigress_l5/target_2719` core `(-2 * ((~((x2 - x3) - x1)) & x0)) + ((x2 - (x1 + x3)) ^ x0)` collapses to `<= 7`!
   - `c_mba_obfuscator/target_2008` `(x0 + x1) - ((-1 + x1) & x0)` collapses to `<= 7`!
   - `c_mba_obfuscator/target_456` `x1 - (((-1 + x0) & (x1 - x2)) + x2)` collapses to `<= 6`!
2. Pass warning-clean `make test`.
3. Run fast-sprint benchmark gates (`--workers 8`, R18 config, independent `mba_equiv` + `mba_proof` replay, `0` refutations):
   - `datasets/hard_cases/regression_smoke/` (`62` rows) -> `/tmp/r73-smoke/out.jsonl` (target: `62/62` proved & strict, **`57/58` exact, `<= 0.805x`**!).
   - Remaining `153`-row `datasets/hard_cases/all_non_exact/tigress_l5/` -> `/tmp/r73-l5/out.jsonl` (measure brand-new L5 exacts & geomean drop!).
   - Staged `89`-row `c_mba_obfuscator` (`30`) + `qsynth_ea` (`59`) in `/tmp/r73-cq-input` -> `/tmp/r73-cq/out.jsonl` (measure brand-new exacts on both suites!).
4. Record results in `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly.
