# GreySynth Round-78 Spec: Compiler Bitvector Peepholes for Mixed-Width & Typed Expressions (Leeky v2 Typed Wave 1)

**Context:** Round 76's zero-tuning Leeky v2 baseline showed `typed/mba-typed-boundaries-v2` at `36/200` (`18.0%`, `16.6%` fam-eq, `2.0394x`, `0` refutations). Dev-only inspection of the `0%`-exact and low-exact typed families exposed **five textbook, 100%-general compiler/bitvector identities** currently missing from `src/greysynth/norm_peepholes.ml`:

1. **Disjoint shifted-`uext` packing -> `Concat` (`++`)** (`typed-staggered-field-packing`: `0/24`):
   - `((uext(W - w_hi) hi<w_hi>) << w_lo) | (uext(W - w_lo) lo<w_lo>)` (or `+` / `^`, extended to `<= 8` contiguous disjoint slices) -> `uext(...) (hi_n ++ ... ++ lo_0)` (or bare `hi_n ++ ... ++ lo_0` when full width `W`).
2. **`ITE` cancellation pushdown, common-operand factoring, & unsigned-borrow `<u` recovery** (`typed-comparison-flag-consumers`: `0/24`, `typed-predicate-operand-routing`: `14/24`):
   - `M ^ (c ? (M ^ A) : B)` -> `c ? A : (M ^ B)` (all commuted `Xor` positions + `else` branch; also `(c ? (A + M) : B) - M -> c ? A : (B - M)` and `M + (c ? (A - M) : B) -> c ? A : (M + B)`).
   - `c ? (A op X) : (A op Y)` -> `A op (c ? X : Y)`, `c ? (X op A) : (Y op A)` -> `(c ? X : Y) op A`, `c ? (unop X) : (unop Y)` -> `unop (c ? X : Y)`.
   - `restrict(k, k) ((uext(m) a) - (uext(n) b))` (with `m >= 1, n >= 1`, `E.sizeof a + m = k + 1`) -> `(uext(k - E.sizeof a) a) <u (uext(k - E.sizeof b) b)` (omitting `uext(0)`).
3. **Sign-fill arithmetic right-shift commutation** (`typed-count-cast-sign-fill`: `7/24`):
   - `(sext(k) (restrict(w-1, w-1) a)) ++ (a >>s p)` (`E.sizeof a = w`) -> `(sext(k + 1) a) >>s (uext(k + 1) p)` (collapsing nested `uext(k + 1) (uext(m) q) -> uext(k + 1 + m) q`).
4. **Funnel-shift -> rotate (`rol` / `ror`)** (`typed-guarded-movement`: `1/18`):
   - `restrict(w, 2*w - 1) ((a ++ a) << r)` (`E.sizeof a = w`) -> `a rol r'` (where `r'` is `uext(w - E.sizeof q) q` if `r = uext(_) q` with `E.sizeof q <= w`, else `restrict(0, w - 1) r`).
   - `restrict(0, w - 1) ((a ++ a) >> r)` (`E.sizeof a = w`) -> `a ror r'`.
5. **Conditional single-wrap modulo -> `%`** (`typed-biased-motion-windows`: `4/8`):
   - `(x <u C) ? x : (x - C)` (for constant `C > 0` with `2 * C >= 2^width`) -> `x % C`.

**STRICT RULES FOR ROUND 78:**
1. **NO `src/proof/rewrite_proof.ml` changes!** All five peepholes are proved by existing `Rewrite.accepts` (Bitwuzla SMT, `< 5 ms` each, gated by `cost candidate < cost expression`!).
2. **STRICT ANTI-OVERFITTING:** NEVER inspect individual `"val"` cases in `leeky_v2` or ANY case in v1's `heldout_balanced64/`. Report `"val"` split in aggregate ONLY!
3. **Focused edits:** Only touch `src/greysynth/norm_peepholes.ml`, `src/greysynth/normalization.ml` (only if needed to make sure `peepholes` runs on `Ite` / `Concat` / `Restrict` / `Or` nodes!), `test/round78_test.ml`, `test/dune`, and `docs/IMPLEMENTATION_RESULTS.md`.

---

## Implementation (`src/greysynth/norm_peepholes.ml`)

Add all five rules cleanly inside `peepholes` (every candidate is strictly smaller and checked by `Rewrite.accepts` in `dag_bottom_up_simplify` and `local_candidates`):
1. **In `E.Unary { f = E.Restrict { lo; hi }; x; _ }`:**
   - **Funnel-shift rotate:**
     - If `lo = w && hi = 2 * w - 1` and `x = E.Binary { f = E.Lsl; x = E.Binary { f = E.Concat; x = a; y = b; _ }; y = r; _ }` with `E.is_equal a b && E.sizeof a = w`: emit `E.binary E.Rol a (narrow_count w r)`.
     - If `lo = 0 && hi = w - 1` and `x = E.Binary { f = E.Lsr; x = E.Binary { f = E.Concat; x = a; y = b; _ }; y = r; _ }` with `E.is_equal a b && E.sizeof a = w`: emit `E.binary E.Ror a (narrow_count w r)`.
   - **Unsigned-borrow `<u`:**
     - If `lo = hi` (`k = lo`) and `x = E.Binary { f = E.Minus; x = E.Unary { f = E.Uext m; x = a; _ }; y = E.Unary { f = E.Uext n; x = b; _ }; _ }` with `m >= 1 && n >= 1 && E.sizeof a + m = k + 1 && E.sizeof b + n = k + 1`:
       let `ext_to target e = let d = target - E.sizeof e in if d = 0 then e else E.unary (E.Uext d) e` in emit `E.binary E.Ult (ext_to k a) (ext_to k b)`.
2. **In `E.Binary { f = E.Concat; x; y; _ }`:**
   - **Sign-fill arithmetic right-shift:**
     - Match `x = E.Unary { f = E.Sext k; x = E.Unary { f = E.Restrict { lo; hi }; x = a1; _ }; _ }` (with `lo = hi && lo = E.sizeof a1 - 1`) and `y = E.Binary { f = E.Asr; x = a2; y = p; _ }` with `E.is_equal a1 a2`:
       let `ext_p = match p with E.Unary { f = E.Uext m; x = q; _ } -> E.unary (E.Uext (m + k + 1)) q | _ -> E.unary (E.Uext (k + 1)) p` in emit `E.binary E.Asr (E.unary (E.Sext (k + 1)) a1) ext_p`.
     - Also handle the `k = 0` (no `Sext`, bare 1-bit sign bit `restrict(w-1, w-1) a ++ (a >>s p) -> (sext(1) a) >>s (uext(1) p)`!).
3. **In `E.Binary { f = (E.Or | E.Xor | E.Plus); _ }`:**
   - **Disjoint shifted-`uext` packing -> `Concat`:**
     - Flatten same-operator tree (`<= 8` leaves) where every leaf is either `E.Unary { f = E.Uext _; x = a; _ }` (`lo = 0, hi = E.sizeof a - 1`) or `E.Binary { f = E.Lsl; x = E.Unary { f = E.Uext _; x = a; _ }; y = E.Cst shift; _ }` (`lo = shift, hi = shift + E.sizeof a - 1`, `lo >= 0 && hi < width`).
     - If `>= 2` slices, sort by `lo` ascending, verify exact contiguity (`prev.hi + 1 = next.lo`), fold right-to-left (highest `lo` on LHS of `++`) into `packed` (width `total_w`), and emit `packed` (if `total_w = width`), `uext(width - total_w) packed` (if `lo_min = 0`), or `(uext(width - total_w) packed) << lo_min`.
4. **In `E.Binary { f = (E.Xor | E.Plus | E.Minus); x; y; _ }`:**
   - **`ITE` cancellation pushdown:**
     - For `E.Xor`: if one operand is `m` and the other is `E.Ite { c; t; e; _ }`:
       - If `t` is `m ^ a` or `a ^ m`, emit `E.ite c a (E.binary E.Xor m e)`.
       - If `e` is `m ^ b` or `b ^ m`, emit `E.ite c (E.binary E.Xor m t) b`.
     - For `E.Minus`: if `x = E.Ite { c; t; e; _ }` and `t` is `a + y` or `y + a`, emit `E.ite c a (E.binary E.Minus e y)` (and symmetrically for `e`).
     - For `E.Plus`: if one operand is `m` and the other is `E.Ite { c; t; e; _ }` with `t = a - m`, emit `E.ite c a (E.binary E.Plus m e)` (and symmetrically for `e`).
5. **In `E.Ite { c; t; e; _ }`:**
   - **Common-operand `ITE` factoring:**
     - If `t = E.Binary { f = op1; x = x1; y = y1; _ }` and `e = E.Binary { f = op2; x = x2; y = y2; _ }` with `op1 = op2`:
       - If `E.is_equal x1 x2`, emit `E.binary op1 x1 (E.ite c y1 y2)`.
       - If `E.is_equal y1 y2`, emit `E.binary op1 (E.ite c x1 x2) y1`.
     - If `t = E.Unary { f = op1; x = x1; _ }` and `e = E.Unary { f = op2; x = x2; _ }` with `op1 = op2 && E.sizeof x1 = E.sizeof x2`:
       - Emit `E.unary op1 (E.ite c x1 x2)`.
   - **Conditional single-wrap modulo:**
     - If `c = E.Binary { f = E.Ult; x = a; y = E.Cst k; _ }` and `E.is_equal t a` and `e = E.Binary { f = E.Minus; x = a2; y = E.Cst k2; _ }` with `E.is_equal a a2 && Bitvector.equal k k2`:
       let `kv = Bitvector.value_of k` in if `Z.gt kv Z.zero && Z.geq (Z.shift_left kv 1) (Z.shift_left Z.one (E.sizeof a))` then emit `E.binary E.Umod a (E.constant k)`.

*(Note: verify `dag-peephole` in `src/greysynth/normalization.ml:470-476` runs on `E.Ite`, `E.Concat`, `E.Restrict`, `E.Or`, `E.Xor`, `E.Plus`, `E.Minus`! It already runs on EVERY node `!result` with `cost !result <= 512`, and if a peephole emits multiple candidates, try `List.find_opt` with `try_smt` instead of only checking the head `candidate :: _` so a secondary rule isn't shadowed!)*

---

## Verification & Benchmarks

1. Add self-contained `test/round78_test.ml` (wired into `test/dune`) proving all 5 identities via `dag_bottom_up_simplify` + `mba_proof` replay!
2. Pass full warning-clean `make test`.
3. Run benchmark gates (`--workers 8`, R18 config, independent `mba_equiv` + `mba_proof` replay, `0` refutations):
   - `datasets/hard_cases/regression_smoke/` (`62` rows) -> `/tmp/r78-smoke/out.jsonl` (require `62/62` proved & strict, `57/58` exact, `<= 0.805x`!).
   - `datasets/leeky_v2/adapted/typed_64/` (`208` rows) -> `/tmp/r78-v2-typed64/out.jsonl` and score via `python3 scripts/score_leeky_v2.py /tmp/r78-v2-typed64/out.jsonl` (compare `dev` AND aggregate-only `val` against Round 76 baseline: `mba-typed-boundaries-v2` `36/200 = 18.0% / 2.0394x`, `typed/val` `10/47 = 21.3% / 1.8531x`!).
4. Record results in `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly.
