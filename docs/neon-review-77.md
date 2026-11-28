# GreySynth Round-77 Spec: Unblock Large `lowk_restrict_pushdown` Annihilation & Upgrade `ring_not_bridge_candidate` (Leeky v2 Core Wave 1)

**Context:** Round 76 established our zero-tuning Leeky v2 baseline across all `868` 64-bit cases (`0` refutations, `0` unknowns, `0` errors, `0` timeouts!). Dev-only forensic analysis of the top `0%`-exact v2 core families (`oses-dependent-feedback-inverse`: `0/39 @ 60.3x`, `order-three-dual-readouts`: `0/18 @ 33.5x`, `correlated-divided-difference`: `0/8 @ 69.7x`, `dyadic-norm-carry`: `0/8 @ 11.1x`, plus 1-node gaps in `oses-dyadic-quotient-products` and `oses-quadratic-transvection-readouts`) revealed three surgical, 100% general algebraic fixes:

1. **Unblock `lowk_restrict_homomorphism_candidate` on large masked/restricted nodes + fix `uext` re-wrap bug (`oses-dependent-feedback-inverse` `0/39 @ 60.3x` & `dyadic-norm-carry` `0/8 @ 11.1x`!):**
   - In `src/greysynth/normalization.ml:216`, `lowk_restrict_homomorphism_candidate` is capped at `cost !result <= 256 && !lowk_calls < 6` — so `restrict(0, 21) (((1 - 0x400000 * HUGE) * P) + (0x400000 * HUGE2))` (cost `~1,600`) NEVER runs `lowk_restrict_pushdown`, even though `lowk_restrict_pushdown` annihilates `0x400000 * HUGE -> 0` in O(1) without recursing into `HUGE`!
   - In `src/greysynth/norm_probes.ml:34-36`, when `expression` is `inner & low_mask` (not already `uext(restrict)`), `candidate` failed to re-wrap `E.unary (E.Uext amount) minimized` because it matched `E.Unary { f = E.Uext _; _ }` instead of checking `E.sizeof expression > E.sizeof minimized`!
   - In `src/greysynth/norm_peepholes.ml:665-667`, `simp_mul` didn't fold `1 * x -> x` / `x * 1 -> x`.
2. **Upgrade `ring_not_bridge_candidate` (`src/greysynth/norm_poly.ml:466-500`) for `order-three-dual-readouts` (`0/18 @ 33.5x`) & `correlated-divided-difference` (`0/8 @ 69.7x`):**
   - Recurse `rewrite x` inside `E.Unary { f = E.Not; x; _ }` (so nested `~` inside `~` expands too!).
   - Canonicalize commutative bitwise opaque atoms (`And | Or | Xor`: sort operands `(x, y)` by `E.compare`, emitting a zero-SMT `linear_mba_mod2w` bridge `[ original, canonical ]`!) so `(x3 ^ x2)` and `(x2 ^ x3)` (and `(x7 | x6)` vs `(x6 | x7)`) become the **exact same ring variable**!
   - Raise `ring_polynomial_candidate` bounds inside `ring_not_bridge_candidate` to `~max_operations:100_000 ~max_monomials:2048 ~max_degree:12` and trigger whenever `!linear_mba_equalities <> []` (either `~` expansion or bitwise-atom canonicalization).
3. **1-line signed-addition peephole (`src/greysynth/norm_peepholes.ml`):**
   - Add `(-a) + b -> b - a` and `a + (-b) -> a - b` (strictly smaller by 1 node; closes 1-node gaps in `oses-dyadic-quotient-products`, etc.).

**STRICT RULES FOR ROUND 77:**
1. **NO `src/proof/rewrite_proof.ml` changes!**
2. **STRICT ANTI-OVERFITTING:** NEVER inspect individual `"val"` cases in `leeky_v2` or ANY individual case in `datasets/leeky/adapted/heldout_balanced64/`. Report `"val"` split in aggregate ONLY!
3. **Focused edits:** Only touch `src/greysynth/normalization.ml`, `src/greysynth/norm_probes.ml`, `src/greysynth/norm_peepholes.ml`, `src/greysynth/norm_poly.ml`, `test/round77_test.ml`, `test/dune`, and `docs/IMPLEMENTATION_RESULTS.md`.

---

## Implementation

### 1. `lowk_restrict` Unblock + `uext` Re-Wrap Fix + `simp_mul` Unit + `(-a)+b -> b-a`
- In `src/greysynth/norm_peepholes.ml`:
  - In `lowk_restrict_pushdown` (`simp_mul`, line 665): add `let is_one = function E.Cst value -> Z.equal (Bitvector.value_of value) Z.one | _ -> false in` and simplify `1 * x -> x` / `x * 1 -> x` in `simp_mul`.
  - In `peepholes` (`E.Binary { f = E.Plus; x; y; _ }`): emit `E.binary E.Minus y a` when `x = E.Unary { f = E.Minus; x = a; _ }`, and `E.binary E.Minus x b` when `y = E.Unary { f = E.Minus; x = b; _ }`.
- In `src/greysynth/norm_probes.ml:33-37` (`lowk_restrict_homomorphism_candidate`):
  - Replace the `match expression with E.Unary { f = E.Uext amount; _ } -> ...` with:
    ```ocaml
    let delta = E.sizeof expression - E.sizeof minimized in
    let candidate =
      if delta > 0 then E.unary (E.Uext delta) minimized else minimized
    in
    ```
  - Also raise the `dag_size_bounded` guard on `inner` (line 22) from `1024` to `4096` (since `lowk_restrict_pushdown` skips dead branches in O(1) without traversing them!).
- In `src/greysynth/normalization.ml:216`:
  - Guard with an O(1) root shape check `is_lowk_root !result` (matching `E.Unary { f = E.Restrict { lo = 0; _ }; _ }`, `E.Unary { f = E.Uext _; x = E.Unary { f = E.Restrict { lo = 0; _ }; _ }; _ }`, `E.Binary { f = E.And; x = E.Cst _; _ }`, `E.Binary { f = E.And; y = E.Cst _; _ }`) and raise the limit from `cost !result <= 256 && !lowk_calls < 6` to **`cost !result <= 8192 && !lowk_calls < 24`**!

### 2. Upgrade `ring_not_bridge_candidate` (`src/greysynth/norm_poly.ml:466-500`)
- Recurse `rewrite x` inside `E.Unary { f = E.Not; x; _ }` (`let rx = rewrite x in ...`).
- Add commutative bitwise canonicalization for opaque atoms:
  ```ocaml
  | E.Binary { f = (E.And | E.Or | E.Xor as op); x; y; _ } as original
    when E.compare x y > 0 ->
      let canonical = E.binary op y x in
      linear_mba_equalities := (original, canonical) :: !linear_mba_equalities;
      canonical
  ```
- Call `ring_polynomial_candidate ~max_operations:100_000 ~max_monomials:2048 ~max_degree:12 cost substituted`.
- Raise entry guard on `ring_not_bridge_candidate` slightly to `cost expression <= 4096 && dag_size_bounded ~limit:1024 expression <= 1024`.

---

## Verification & Benchmarks

1. Add `test/round77_test.ml` (wired into `test/dune`, self-contained inline ASTs!) verifying:
   - `restrict(0, 21) (((1 - 0x400000 * huge) * p) + (0x400000 * huge2))` annihilates to `restrict(0, 21) p` via `lowk_restrict_homomorphism_candidate` + replays cleanly!
   - `(((1 - 0x400000 * huge) * p) + (0x400000 * huge2)) & 0x3fffff` (low-mask `&` form!) re-wraps `uext` cleanly and simplifies!
   - An order-3 ring polynomial with `~(A * B)` and commuted `(x3 ^ x2)` vs `(x2 ^ x3)` collapses via `ring_not_bridge_candidate` with ZERO SMT!
   - `(-a) + b` simplifies to `b - a`.
2. Pass full warning-clean `make test`.
3. Run benchmark gates (`--workers 8`, R18 config, independent `mba_equiv` + `mba_proof` replay, `0` refutations):
   - `datasets/hard_cases/regression_smoke/` (`62` rows) -> `/tmp/r77-smoke/out.jsonl` (require `62/62` proved & strict, `57/58` exact, `<= 0.805x`!).
   - `datasets/leeky_v2/adapted/core_64/` (`660` rows) -> `/tmp/r77-v2-core64/out.jsonl` and score with `python3 scripts/score_leeky_v2.py /tmp/r77-v2-core64/out.jsonl` (compare `dev` AND aggregate-only `val` against Round 76 baseline: `mba-core-capabilities-v2` `56.0% / 1.7104x`, `mba-oses-inspired-v2` `32.6% / 5.5343x`, `core/val` `49.2% / 2.5245x`!).
4. Record results in `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly.
