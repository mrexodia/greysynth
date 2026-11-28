# Neon Review 81 — Leeky v2 Typed Wave 3 (Split-Limb `==`/Zero-High/N-Limb, Bitwise-over-Concat Factoring, Signed/Unsigned Wrap-Extend, 2-Var Div/Rem Probe & Barrel-Shifter Recombination)

## Context & Round 80 Audit
- **Round 80 (audited & pushed to `origin/proof-coverage`):** ZERO `src/proof/rewrite_proof.ml` edits, 100% warning-clean `make test`, `r80-smoke`: `62/62` proved, `0` refutations, `62/62` strict, `57/58` exact, `0.8032x`.
- **Leeky v2 `typed_64` explosion (`208/208` proved, `0` refutations, `0` timeouts):**
  - `mba-typed-boundaries-v2`: **`36/200 (18.0%, 16.6% fam-eq, 2.0394x) [R76] -> 67/200 (33.5%, 31.0% fam-eq, 1.9136x) [R78] -> 95/200 (47.5%, 47.6% fam-eq, 1.5721x) [R80]`** (`+28` exacts in R80, `+59` over baseline, strict `176/200`!).
  - `typed-guarded-lane-updates`: `0/8 -> 8/8 (100.0%)`! `typed-count-cast-sign-fill`: `12/24 -> 18/24 (75.0%, 1.066x)`. `typed-cross-limb-carry-borrow`: `0/18 -> 9/18 (50.0%)`. `typed-guarded-movement`: `9/18 -> 11/18 (61.1%, 0.970x)`. `typed-comparison-flag-consumers`: `2.019x -> 1.395x`.
  - Uninspected `typed/val` (aggregate-only): **`10/47 (21.3%, 1.8531x) [R76] -> 13/47 (27.7%, 1.7832x) [R78] -> 21/47 (44.7%, 1.5363x) [R80]`**!

## Objective (Round 81 — Leeky v2 Typed Wave 3)
Read-only `dev`-split forensics on `/tmp/r80-v2-typed64/out.jsonl` found six tiny, 100% general compiler bitvector idioms that directly finish the remaining typed families (`typed-comparison-flag-consumers`, `typed-staggered-field-packing`, `typed-mixed-sort-arithmetic-projection`, `typed-total-division`, `typed-cross-limb-carry-borrow`, `typed-decoded-boundary-placement`).

**ZERO `src/proof/rewrite_proof.ml` edits** — pure untrusted peephole/probe candidates in `src/greysynth/norm_peepholes.ml`, `src/greysynth/norm_probes.ml`, and `src/greysynth/normalization.ml`, strictly verified by `Rewrite.accepts`!

**Strict anti-overfitting rule:** NEVER inspect any `"val"` case in `datasets/leeky_v2/adapted/` or any case in v1 `heldout_balanced64/`. Report `"val"` in aggregate only via `scripts/score_leeky_v2.py`.

---

## Scope & Implementation Spec

### 1. Complete Split-Limb Comparison Recombination (`==`, Zero/Sign-Extended High Limb, Arbitrary Contiguous Range)
**File:** `src/greysynth/norm_peepholes.ml`
**Targets:** `typed-comparison-flag-consumers` (`2/24 @ 1.395x`), `typed-cross-limb-carry-borrow` (`9/18 @ 2.055x`)

In Round 80, our new `Restrict(Uext)` peephole folded `restrict(k, w-1) (uext(m) x)` to `0<w-k>`, which hid the wide operand `uext(m) x` from split-limb `<u`/`<s`! And split-limb `==` + arbitrary contiguous sub-ranges `(lo=0..k-1, hi=k..m)` (for 3-limb borrows!) were not yet handled.

- **Helper `recombine_slice_pair hi lo`:**
  Given a high slice `hi` (width `hw`) and low slice `lo` (width `lw`), returns a unified `(hw + lw)`-bit expression `X` if `hi ++ lo == X`:
  1. `hi = restrict(k, m) base` (with `k = lw`) and `same_low_slice k base lo`:
     - If `m = E.sizeof base - 1`: `Some base`
     - Else: `Some (E.restrict ~lo:0 ~hi:m base)` (enables arbitrary 3-limb / N-limb bottom-up recombination!!).
  2. `hi = 0<hw>` (zero constant of width `hw`):
     - If `lo = E.Unary { f = E.Uext inner; x = base; _ }`: `Some (E.unary (E.Uext (inner + hw)) base)`
     - Else: `Some (E.unary (E.Uext hw) lo)`!
  3. `hi = sext(hw - 1) (restrict(lw - 1, lw - 1) base)` (or `restrict(lw - 1, lw - 1) base` when `hw = 1`) and `same lo base`:
     - `Some (E.unary (E.Sext hw) lo)`!
  4. `hi = restrict(a, b) base` and `lo = restrict(c, d) same_base` with `same base same_base && a = d + 1`:
     - `Some (if c = 0 && b = E.sizeof base - 1 then base else E.restrict ~lo:c ~hi:b base)`!
- **Split-limb `==` recombination (in `E.Binary { f = E.And; x; y; _ }`):**
  Match `(lo_a == lo_b) & (hi_a == hi_b)` (in any commutation of `&` and either `==`!) where `E.sizeof lo_a = E.sizeof lo_b` and `E.sizeof hi_a = E.sizeof hi_b`:
  Try pairing `(hi_a, lo_a)` with `(hi_b, lo_b)` (and swapped `(hi_a, lo_b)` / `(hi_b, lo_a)` since `==` is symmetric!) via `recombine_slice_pair`. When both recombine to `A, B` of the same width:
  - Emit `[ E.binary E.Eq A B ]`!
- **Generalized split-limb `<s` / `<u` / `>s` / `>u` recombination (in `E.Binary { f = E.Or; x; y; _ }`):**
  Upgrade Round 80's matcher to use `recombine_slice_pair` on `(hi_a, lo_a)` and `(hi_b, lo_b)`!
  - Works when `hi_a = 0<hw>` (`uext` folded to zero!),
  - Works on sub-ranges `restrict(21, 37)` + `restrict(0, 20)` -> `restrict(0, 37) A <u restrict(0, 37) B` (collapsing 3-limb borrow chains in `typed-cross-limb-carry-borrow`!),
  - Also recognize `0<hw> <u hi_b` == `hi_b <> 0` (`~ (hi_b == 0)`), and `((0 == hi_b) & (lo_a <u lo_b)) | (0 <u hi_b)` directly via `recombine_slice_pair (0<hw>) lo_a = uext(hw) lo_a`!

### 2. Bitwise-over-`Concat` Factoring with Adjacent Slice Merging
**File:** `src/greysynth/norm_peepholes.ml`
**Targets:** `typed-staggered-field-packing` (`12/24 -> 24/24`)

In `E.Binary { f = E.Concat; _ }` (at the top of a `Concat` chain of `<= 16` leaves):
- Flatten the `Concat` spine into leaves `[l_1; l_2; ...; l_n]` (most-significant first).
- If `n >= 2` and ALL leaves are `E.Binary { f = op; x = a_i; y = b_i; _ }` with the **same** bitwise operator `op ∈ { E.And; E.Or; E.Xor }`:
  - Try merging adjacent contiguous `Restrict` slices in `[a_1; ...; a_n]` (and in `[b_1; ...; b_n]`):
    `merge_slices`: fold `Restrict(a, b) x :: Restrict(c, d) y :: rest` with `same x y && a = d + 1` -> `Restrict(c, b) x :: rest` (repeating to fixed point; also simplify `Restrict(0, w-1) x -> x`).
    - Note: since `op` is commutative, if `a_i` and `b_i` are in swapped order at some position `i` (e.g. `b_i` continues the previous `a_{i-1}` slice while `a_i` continues `b_{i-1}`), greedily align `(a_i, b_i)` to maximize adjacent slice merges!
  - Build `lhs = concat_list merged_a`, `rhs = concat_list merged_b`, `candidate = E.binary op lhs rhs`.
  - Emit `[ candidate ]` whenever `merged_a` or `merged_b` actually merged at least one slice (or `cost candidate < cost expression`)!

### 3. Signed/Unsigned Wrap-and-Extend Identities
**File:** `src/greysynth/norm_peepholes.ml`
**Targets:** `typed-mixed-sort-arithmetic-projection` (`1/18 @ 2.31x`)

Three universal textbook bitvector identities:
1. **`uext` minus sign-bit shift -> `sext`:**
   - `(uext(k) x) - ((uext(w + k - 1) (restrict(w - 1, w - 1) x)) << w)`
     where `w = E.sizeof x`, `k >= 1` `-> [ E.unary (E.Sext k) x ]`!
   - Also the multiply form (for any `k >= 1`, `W = w + k`, `neg_pow2 = -(2^w) mod 2^W`):
     `(uext(k) x) + (neg_pow2 * uext(W - 1) (restrict(w - 1, w - 1) x))` (and commuted `+`, `*`, or `- (pow2 * uext(W - 1) sign)`)
     `-> [ E.unary (E.Sext k) x ]`!
2. **Wrapped unsigned sum/diff extension:**
   Let `W = w + k` (`k >= 1`), `pow2 = 2^w`, `neg_pow2 = (-2^w) mod 2^W`:
   - `((uext(k) a) - (uext(k) b)) + (pow2 * uext(W - 1) (a <u b))` (and `((uext(W-1) (a <u b)) << w)` form, and commuted `+`/`*`)
     where `E.sizeof a = E.sizeof b = w` `-> [ E.unary (E.Uext k) (E.binary E.Minus a b) ]`!
   - `((uext(k) a) + (uext(k) b)) + (neg_pow2 * uext(W - 1) carry)` (or `- (pow2 * ...)` / `- (uext(...) << w)`)
     where `carry` is `restrict(w, w) (uext(1) a + uext(1) b)` or `(a + b) <u a` or `(a + b) <u b`:
     `-> [ E.unary (E.Uext k) (E.binary E.Plus a b) ]`!
3. **Wrapped signed sum/diff sign-extension:**
   - `((uext(k) a) + (uext(k) b)) + (neg_pow2 * uext(W - 1) (restrict(w - 1, w - 1) (a + b)))`
     (and `... - ...` for `a - b`, and when `uext(k) a + uext(k) b` is already `uext(k) (a + b)`!)
     `-> [ E.unary (E.Sext k) (E.binary E.Plus a b) ]` (or `E.Minus`)!
   (Note: Bitwuzla via `Rewrite.accepts` only accepts when universally valid — e.g. when `uext(k) a + uext(k) b` can't carry into bit `w`, or when the carry term cancels!)

### 4. Variable-Driven Narrow-Width (`2..8`-bit) 2-Variable Div/Rem Probe
**File:** `src/greysynth/norm_probes.ml`
**Targets:** `typed-total-division` (`9/18 -> 18/18`)

In Round 80, `Restrict(Sext)` exposed 1-bit sign slices `restrict(1,1) d<2>` and `restrict(3,3) a<4>` inside `sext(2)`, so leaf-atom collection saw 4 atoms instead of 2!
**Fix:** In the bounded narrow-width div/rem probe (`width >= 2 && width <= 8 && cost >= 12 && cost <= 256` and contains `Udiv | Umod | Sdiv | Smod`):
- Instead of requiring `<= 2` opaque leaf atoms, check `Sample_evaluator.variables_of_expr expression`:
  - If there are **exactly 2 distinct variables `(v1, v2)`**:
    - Collect up to 6 distinct width-`width` subexpressions in the AST that depend ONLY on `v1` (e.g., `v1`, `sext(_) v1`, `uext(_) v1`, `restrict(_,_) v1`) -> `cands1`, and similarly for `v2` -> `cands2` (filtering to `cost <= 4` so only simple casts/slices of each variable are tried!).
    - For each `(a, b) ∈ cands1 × cands2`, test `a /s b`, `b /s a`, `a %s b`, `b %s a`, `a /u b`, `b /u a`, `a %u b`, `b %u a` using fast `Rewrite.samples_agree expression candidate`!
    - Return the cheapest agreeing candidate with `cost candidate < cost expression` (verified universally by `Rewrite.accepts`!).

### 5. Barrel-Shifter / Shift-by-Bits Recombination Peepholes
**File:** `src/greysynth/norm_peepholes.ml`
**Targets:** `typed-decoded-boundary-placement` (`0/8 @ 12.15x`)

Standard logarithmic barrel-shifter peepholes for power-of-2 word width `W` (e.g. `W = 64, 32, 16, 8` with `half = W / 2`, `log2W = trailing_zeros W`):
1. **Half-word swap / shift recognition:**
   - `E.Binary { f = E.Concat; x = E.Unary { f = E.Restrict { lo = 0; hi = h1 }; x = a; _ }; y = E.Unary { f = E.Restrict { lo = h2; hi = w1 }; x = b; _ }; _ }`
     when `same a b && h1 = half - 1 && h2 = half && w1 = W - 1` -> `[ E.binary E.Rol a (integer W half) ]` (wait: only if `cost` drops — `a rol 32` has cost 3 vs `(restrict(0,31) a) ++ (restrict(32,63) a)` cost 5!).
   - `(restrict(half, W - 1) (a << s)) ++ (restrict(half, W - 1) ((a rol half) << s))` (and `((restrict(0, half-1) a) ++ (restrict(half, W-1) a))` form)
     -> `[ E.binary E.Rol a s ]` (when `s` is `uext (W - m) amt` with `m < log2W`, Bitwuzla verifies in `< 1 ms`!).
2. **Conditional half-word shift / rotate merge:**
   - `((restrict(log2W - 1, log2W - 1) k == 0) ? x : (uext(half) (restrict(half, W - 1) x))) >> (uext(W - (log2W - 1)) (restrict(0, log2W - 2) k))`
     (and with `~` / swapped `Ite` arms, or `((restrict(...) k) ? (uext(half)(restrict(half, W-1) x)) : x)`)
     `-> [ E.binary E.Lsr x (uext_to W (restrict(0, log2W - 1) k)) ]`!
   - Symmetrically for `<<` (with `((restrict(0, half-1) x) ++ 0<half>)` = `x << half`) and `rol` (with `x rol half` / half-swap `Concat`):
     - `((bit == 0) ? (x rol lo) : ((x rol half) rol lo))` `-> [ E.binary E.Rol x (uext_to W (restrict(0, log2W - 1) k)) ]`!
3. **Overshift zero-clamp merge (`bit >= log2W`):**
   - `((restrict(log2W, log2W) k) ? 0<W> : (x >> (uext(W - log2W) (restrict(0, log2W - 1) k))))` (when `E.sizeof k = log2W + 1`, and swapped `== 0` / `<<` forms):
     `-> [ E.binary E.Lsr x (E.unary (E.Uext (W - E.sizeof k)) k) ]` (and `E.Lsl` for `<<`)!
   - Similarly for `rol` / `ror` mod-`W` count widening: `((restrict(log2W, log2W) k) ? ... )` or `x rol (uext(W - log2W) (restrict(0, log2W - 1) k))` when `k` has width `log2W + 1` (note `rol` ignores bit `log2W` automatically!).

---

## Verification & Acceptance Gates
1. **ZERO changes to `src/proof/rewrite_proof.ml`!**
2. Add `test/round81_test.ml` covering all 5 groups (split-limb `==` + zero-high `<u` + 3-limb `<u`, bitwise-over-`Concat` slice merging, `uext - (sign << w) -> sext` + wrapped `uext(a - b)`, 2-variable narrow-width `Sdiv`/`Smod`, and barrel-shifter `Lsr`/`Rol` recombination).
3. Full warning-clean `make test` MUST pass 100%.
4. **Smoke Regression Gate (`--workers 8`):**
   - Audit `datasets/hard_cases/regression_smoke` -> `/tmp/r81-smoke/out.jsonl`.
   - Must hold: `62/62` proved, `0` refutations, `0` timeouts, `62/62` strict, `>= 57/58` exact, `<= 0.805x`.
5. **Leeky v2 `typed_64` Benchmark (`--workers 8`):**
   - Audit `datasets/leeky_v2/adapted/typed_64` (`208` cases) -> `/tmp/r81-v2-typed64/out.jsonl`.
   - Score with `python3 scripts/score_leeky_v2.py /tmp/r81-v2-typed64/out.jsonl` -> `/tmp/r81-v2-typed64-score.txt`.
   - Verify `208/208` proved, **`0` refutations**, major gains across `typed-comparison-flag-consumers`, `typed-staggered-field-packing`, `typed-mixed-sort-arithmetic-projection`, `typed-total-division`, `typed-cross-limb-carry-borrow`, `typed-decoded-boundary-placement`, and aggregate-only `typed/val`!
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage`.
