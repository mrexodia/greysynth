# Neon Review 80 — Leeky v2 Typed Wave 2 (Split-Limb Comparisons, Multi-Limb Carry/Borrow, SWAR Guard Lanes, Sign-Mask Shift & Signed Division)

## Context & Round 79 Audit
- **Round 79 (`4de168b`, audited line-by-line & pushed to `origin/proof-coverage`):**
  - `src/proof/rewrite_proof.ml` + `test/proof_test.ml` line-by-line audit passed (concrete `ring_equal` runs first unchanged; `Ring_limit_exceeded` fallback abstracts only hash-consed non-root node IDs, sound by ring homomorphism $\Phi_\sigma(X_{\text{id}}) = \llbracket \text{id} \rrbracket_\sigma$, and never refutes concrete equality; positive + negative Bitwuzla cross-tests pass).
  - `r79-smoke`: `62/62` proved, `0` refutations, `62/62` strict, `57/58` exact, `0.8032x`.
  - `r79-v2-core64` (`660/660` proved, `0` refutations, `0` timeouts):
    - `core/mba-oses-inspired-v2`: **`62/190 (5.5343x) -> 78/190 (41.1%, 2.6381x)`** (`-52.3%` geomean!; `oses-dependent-feedback-inverse` `0/39 (60.3x) -> 9/39 (4.774x)`; `oses-quadratic-transvection-readouts` `14/39 -> 21/39 (53.8%, 1.097x)`).
    - `core/mba-core-capabilities-v2`: `252/448 (56.2%)` at `1.6858x` (`dyadic-norm-carry` `11.11x -> 5.439x`).
    - Uninspected `core/val` (aggregate-only): **`61/124 (49.2%, 2.5245x) -> 65/124 (52.4%, 1.9078x)`** (`124/124` strict).

## Objective (Round 80 — Leeky v2 Typed Wave 2)
Read-only `dev`-split forensics on `/tmp/r78-v2-typed64/out.jsonl` identified six 100% general compiler bitvector idioms behind ALL remaining 0%-exact / sub-50% typed families (`typed-comparison-flag-consumers` 0/24, `typed-cross-limb-carry-borrow` 0/18, `typed-nested-flag-arithmetic` 0/8, `typed-guarded-lane-updates` 0/8, `typed-count-cast-sign-fill` 12/24, `typed-total-division` 9/18).

**ZERO `src/proof/rewrite_proof.ml` edits** — every rule is a pure untrusted peephole/probe candidate in `src/greysynth/norm_peepholes.ml` (plus optional narrow-width 2-atom div/rem probe in `src/greysynth/norm_probes.ml`), strictly verified by `Rewrite.accepts`!

**Strict anti-overfitting rule:** NEVER inspect any `"val"` case in `datasets/leeky_v2/adapted/` or any case in v1 `heldout_balanced64/`. Report `"val"` in aggregate only via `scripts/score_leeky_v2.py`.

---

## Scope & Implementation Spec (`src/greysynth/norm_peepholes.ml`)

### 1. Slice Composition & Projection Peepholes (Universal Cleanup)
In `peepholes` (`E.Unary { f; x; _ }` `composed` match):
- **Nested `Restrict`:**
  `E.Restrict { lo; hi }, E.Unary { f = E.Restrict { lo = inner_lo; hi = _ }; x = base; _ }`
  `-> [ E.restrict ~lo:(inner_lo + lo) ~hi:(inner_lo + hi) base ]`
- **Arbitrary-offset `Restrict` over `Uext`:**
  - When `lo >= E.sizeof base`: `[ zeros (hi - lo + 1) ]`
  - When `hi < E.sizeof base` (not just `lo = 0`!): `[ if lo = 0 && hi = E.sizeof base - 1 then base else E.restrict ~lo ~hi base ]`
- **Arbitrary-offset `Restrict` over `Sext`:**
  - When `hi < E.sizeof base`: `[ if lo = 0 && hi = E.sizeof base - 1 then base else E.restrict ~lo ~hi base ]`
  - When `lo >= E.sizeof base`: `[ let sign = E.restrict ~lo:(E.sizeof base - 1) ~hi:(E.sizeof base - 1) base in if hi = lo then sign else E.unary (E.Sext (hi - lo)) sign ]`
- **`Restrict` strictly inside one side of `Concat`:**
  `E.Restrict { lo; hi }, E.Binary { f = E.Concat; x = high; y = low; _ }`:
  - `let lw = E.sizeof low in`
  - If `hi < lw`: `[ if lo = 0 && hi = lw - 1 then low else E.restrict ~lo ~hi low ]`
  - Else if `lo >= lw`: `[ let lo' = lo - lw and hi' = hi - lw in if lo' = 0 && hi' = E.sizeof high - 1 then high else E.restrict ~lo:lo' ~hi:hi' high ]`

### 2. Split-Limb Lexicographic Comparison Recombination + Signed-Mask `Ite`
**Targets:** `typed-comparison-flag-consumers` (`0/24 @ 2.02x`)

- **Helper `same_low_slice k wide narrow`:**
  Returns `true` if `narrow` has width `k` and equals the low `k` bits of `wide` — i.e., `same narrow (E.restrict ~lo:0 ~hi:(k - 1) wide)`, OR `wide` is `E.Unary { f = (E.Uext _ | E.Sext _); x = base; _ }` with `E.sizeof base >= k` and `(E.sizeof base = k && same narrow base) || same narrow (E.restrict ~lo:0 ~hi:(k - 1) base)` (recursing through nested `Uext`/`Sext` if needed).
- **Split-limb `<s` / `<u` recombination (in `E.Binary { f = E.Or; x; y; _ }`):**
  Match (in either `Or` order, either `And` order, either `Eq` order):
  `((restrict(k, w-1) A == restrict(k, w-1) B) & (lo_a <u lo_b)) | (restrict(k, w-1) A <s restrict(k, w-1) B)`
  where `E.sizeof A = E.sizeof B = w`, `k > 0`, `same_low_slice k A lo_a`, `same_low_slice k B lo_b`:
  - Emit `[ E.binary E.Slt A B ]`!
  - Same pattern with `E.Ult` on the high slice: emit `[ E.binary E.Ult A B ]`!
  - Same patterns with `E.Sgt` / `E.Ugt` (high `>s`/`>u`, low `>u` or swapped `<u`): emit `[ E.binary E.Sgt A B ]` / `[ E.binary E.Ugt A B ]`!
- **Signed-mask branchless select -> `Ite` (in `E.Binary { f = (E.Or | E.Xor | E.Plus); x; y; _ }`):**
  Match (handling commuted outer op and commuted `&` operands):
  `(sext(w-1) cond & yes) op (sext(w-1) (~cond) & no)` (or with `~cond` on the first arm)
  `-> [ E.ite cond yes no ]` (or `[ E.ite cond no yes ]` if `~cond` was on `yes`).
  Also handle single-arm masked blend `(sext(w-1) cond & (yes ^ no)) ^ no -> E.ite cond yes no` (when `cost` decreases).

### 3. Multi-Limb Carry / Borrow Recombination
**Targets:** `typed-cross-limb-carry-borrow` (`0/18 @ 3.12x`), `typed-nested-flag-arithmetic` (`0/8 @ 5.22x`)

In `E.Binary { f = E.Concat; x = high_part; y = low_part; _ }` (with `k = E.sizeof low_part`, `hw = E.sizeof high_part`, `w = hw + k`):
- **Multi-limb subtraction with borrow:**
  When `low_part` is `E.Binary { f = E.Minus; x = lo_a; y = lo_b; _ }`:
  Extract `(hi_a, hi_b, borrow_bit)` from `high_part` matching any of:
  - `(hi_a - hi_b) - uext(hw - 1) borrow_bit`
  - `(hi_a - uext(hw - 1) borrow_bit) - hi_b`
  - `hi_a - (hi_b + uext(hw - 1) borrow_bit)`
  - `hi_a - (uext(hw - 1) borrow_bit + hi_b)`
  (allowing `hw = 1` where `uext(0)` is absent, i.e., `borrow_bit` directly).
  Check `hi_a = restrict(k, w-1) A`, `hi_b = restrict(k, w-1) B` (or `hi_a` / `hi_b` lifted via `same_high_slice k w`), `same_low_slice k A lo_a`, `same_low_slice k B lo_b`, and `borrow_bit` is `lo_a <u lo_b` (or `restrict(k, k) (uext(1) lo_a - uext(1) lo_b)`):
  - Emit `[ E.binary E.Minus A B ]`!
- **Multi-limb addition with carry:**
  When `low_part` is `E.Binary { f = E.Plus; x = lo_a; y = lo_b; _ }`:
  Extract `(hi_a, hi_b, carry_bit)` from `high_part` matching any association/commutation of `hi_a + hi_b + uext(hw - 1) carry_bit`:
  Check `hi_a = restrict(k, w-1) A`, `hi_b = restrict(k, w-1) B`, `same_low_slice k A lo_a`, `same_low_slice k B lo_b`, and `carry_bit` is `restrict(k, k) (uext(1) lo_a + uext(1) lo_b)` or `(lo_a + lo_b) <u lo_a` or `(lo_a + lo_b) <u lo_b`:
  - Emit `[ E.binary E.Plus A B ]`!
- **3-input carry-in multi-limb addition / borrow-in subtraction (`typed-nested-flag-arithmetic`):**
  When `low_part` is `lo_a + (lo_b + uext(k - 1) cin)` (or `(lo_a + lo_b) + uext(k - 1) cin` / commuted) and `high_part` is `hi_a + hi_b + uext(hw - 1) carry_out` where `carry_out` is `restrict(k, k) (uext(1) lo_a + (uext(1) lo_b + uext(k) cin))` (or commuted):
  - Emit `[ E.binary E.Plus (E.binary E.Plus A B) (E.unary (E.Uext (w - 1)) cin) ]`!
  - Symmetrically for borrow-in subtraction (`lo_a - lo_b - uext(k-1) bin`, `hi_a - hi_b - uext(hw-1) borrow_out`):
    emit `[ E.binary E.Minus (E.binary E.Minus A B) (E.unary (E.Uext (w - 1)) bin) ]`!
  - Note: also support `hi_a = restrict(k, w-1) (uext(1) A_narrow)` (width `w = sizeof A_narrow + 1`), where `A = uext(1) A_narrow` — `same_low_slice` handles `uext(1) A_narrow` automatically!

### 4. Arithmetic Right Shift via Sign-Mask XOR + Sign-Extended Shift Lifting
**Targets:** `typed-count-cast-sign-fill` (`12/24 @ 1.51x`)

- **Sign-mask XOR -> `Asr` (`E.Binary { f = E.Xor; x; y; _ }`):**
  Recognize `sign_mask a` = `E.Unary { f = E.Sext k; x = E.Unary { f = E.Restrict { lo; hi }; x = a; _ }; _ }` where `lo = hi && lo = E.sizeof a - 1 && k = E.sizeof a - 1`.
  Match (in any commutation of outer and inner `Xor`):
  `m ^ ((m ^ a) >> p)` where `m` is `sign_mask a`:
  - Emit `[ E.binary E.Asr a p ]`!
- **Sign-extended `Asr` lifting (`E.Unary { f = E.Sext ext; x = E.Binary { f = E.Asr; x = a; y = p; _ }; _ }`):**
  When `p` is `E.Unary { f = E.Uext inner; x = base; _ }` (or `E.Unary { f = E.Sext inner; x = base; _ }`):
  - Propose `[ E.binary E.Asr (E.unary (E.Sext ext) a) (E.unary (if uext then E.Uext (inner + ext) else E.Sext (inner + ext)) base) ]`!
  (Note: `Rewrite.accepts` via Bitwuzla only accepts this when it is universally bitvector-equivalent, e.g. when `base` cannot hit the `[w_a, w_a + ext)` gap! Wait: only emit when `cost` decreases OR equal-cost with `allow_equal_cost`? Wait: `sext(50) (b >>s uext(12) q)` has cost `6` while `(sext(50) b) >>s (uext(62) q)` ALSO has cost `6`! Check GT in `typed-count-cast-sign-fill`: `(sext(50) b) >>s (uext(62) q)` has the EXACT same cost as `sext(50) (b >>s uext(12) q)`! Even better, once `m ^ ((m ^ b) >> p)` collapses to `b >>s p`, `cost` ALREADY drops from `43` to `17` = exact GT! Still include the `Sext (Asr ...)` candidate only if it strictly reduces cost or exposes further CSE.)

### 5. SWAR Guard-Bit Extraction Peephole
**Targets:** `typed-guarded-lane-updates` (`0/8 @ 2.16x`)

In `E.Unary { f = E.Restrict { lo; hi }; x = inner; _ }`:
Helper `unpack_guarded_lane expr`:
- Matches `E.Binary { f = E.Concat; x = hi_lane; y = tail; _ }` where `tail` is:
  - `E.Binary { f = E.Concat; x = E.Cst bit; y = lo_lane; _ }` with `Bitvector.size_of bit = 1`: returns `Some (hi_lane, Bitvector.value_of bit, lo_lane)`
  - `E.Unary { f = E.Uext 1; x = lo_lane; _ }`: returns `Some (hi_lane, Z.zero, lo_lane)`
- When `inner` is `E.Binary { f = E.Minus; x = left; y = right; _ }`:
  If `unpack_guarded_lane left = Some (hi_a, g_a, lo_a)` and `unpack_guarded_lane right = Some (hi_b, g_b, lo_b)` with `E.sizeof lo_a = E.sizeof lo_b = k` and `Z.equal g_a Z.one && Z.equal g_b Z.zero`:
  - If `lo >= k + 1`:
    let `lo' = lo - (k + 1)` and `hi' = hi - (k + 1)` and `diff = E.binary E.Minus hi_a hi_b` in
    emit `[ if lo' = 0 && hi' = E.sizeof diff - 1 then diff else E.restrict ~lo:lo' ~hi:hi' diff ]`!
  - If `hi < k`:
    let `diff = E.binary E.Minus lo_a lo_b` in
    emit `[ if lo = 0 && hi = k - 1 then diff else E.restrict ~lo ~hi diff ]`!
- Symmetrically when `inner` is `E.Binary { f = E.Plus; x = left; y = right; _ }` with `Z.equal g_a Z.zero && Z.equal g_b Z.zero`:
  - If `lo >= k + 1`: emit slice of `E.binary E.Plus hi_a hi_b`!
  - If `hi < k`: emit slice of `E.binary E.Plus lo_a lo_b`!
(And remember: `E.Concat` of two slices of `hi_a - (-hi_b)` and `lo_a - lo_b` will then cleanly simplify `hi_a - (-hi_b) -> hi_a + hi_b` via existing peepholes!)

### 6. Signed Division / Remainder via Unsigned `abs` (+ Bounded Narrow-Width 2-Atom Div/Rem Probe)
**Targets:** `typed-total-division` (`9/18 @ 2.54x`)

- **General width-independent peephole in `norm_peepholes.ml`:**
  Recognize `abs_form x` = `(m ^ x) - m` (or `(x ^ m) - m`) where `m = sign_mask x`.
  - `((m_a ^ m_b) ^ (abs_a /u abs_b)) - (m_a ^ m_b)` (also accepting `sext(w-1) (sign(a) ^ sign(b))` for `m_a ^ m_b`, and commuted `^`) `-> [ E.binary E.Sdiv a b ]`!
  - `(m_a ^ (abs_a %u abs_b)) - m_a` (with commuted `^`) `-> [ E.binary E.Smod a b ]`!
- **Bounded 2-atom div/rem probe for unrolled narrow-width division (`src/greysynth/norm_probes.ml`):**
  When `E.sizeof expression <= 8`, `cost expression >= 12`, `cost expression <= 256`, and the expression contains `E.Udiv` or `E.Umod` (or `E.Sdiv` / `E.Smod`):
  Collect width-`w` leaf atoms (stopping at `Var`, `Restrict`, `Uext`, `Sext`, etc. — i.e., non-ring/non-div/non-bitwise leaves).
  If there are exactly **2 unique width-`w` atoms `A, B`**, test the 8 tiny candidates (`A /s B`, `B /s A`, `A %s B`, `B %s A`, `A /u B`, `B /u A`, `A %u B`, `B %u A`) on 16 random sample pairs (fast O(1) filter!) and return the cheapest agreeing candidate with `cost < cost expression` — verified universally by `Rewrite.accepts` (Bitwuzla proves 3..8-bit 2-variable division identities in `< 5 ms`!).

---

## Verification & Acceptance Gates
1. **ZERO changes to `src/proof/rewrite_proof.ml`!**
2. Add `test/round80_test.ml` testing all 6 compiler identity groups (nested/concat/ext `Restrict`, split-limb `<s`/`<u` + signed-mask `Ite`, multi-limb carry/borrow + 3-input carry-in, sign-mask XOR -> `Asr`, SWAR guard-bit extraction, signed-via-unsigned `Sdiv`/`Smod` + narrow-width 2-atom div/rem).
3. Full warning-clean `make test` MUST pass 100%.
4. **Smoke Regression Gate (`--workers 8`):**
   - Audit `datasets/hard_cases/regression_smoke` -> `/tmp/r80-smoke/out.jsonl`.
   - Must hold: `62/62` proved, `0` refutations, `0` timeouts, `62/62` strict, `>= 57/58` exact, `<= 0.805x`.
5. **Leeky v2 `typed_64` Benchmark (`--workers 8`):**
   - Audit `datasets/leeky_v2/adapted/typed_64` (`208` cases) -> `/tmp/r80-v2-typed64/out.jsonl`.
   - Score with `python3 scripts/score_leeky_v2.py /tmp/r80-v2-typed64/out.jsonl` -> `/tmp/r80-v2-typed64-score.txt`.
   - Verify `208/208` proved, **`0` refutations**, huge jumps on `typed-comparison-flag-consumers`, `typed-cross-limb-carry-borrow`, `typed-nested-flag-arithmetic`, `typed-guarded-lane-updates`, `typed-count-cast-sign-fill`, `typed-total-division`, and aggregate-only `typed/val` improvement!
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage`.
