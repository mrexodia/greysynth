# Round 109 Review & Specification — Typed Wave 9: Barrel-Decoded Shift Reassembly, Multi-Limb Carry/Borrow Chains, Sign-Bit-Flipped Comparisons & Guarded Shift Clamping

## Baseline (`e9bea0f` — Round 108 Verified & Pushed)
- `core_64 / mba-core-capabilities-v2`: `398–400/448` (`88.8–89.3%`, `gm = 1.06–1.09x`)
- `core_64 / mba-oses-inspired-v2`: `134–138/190` (`70.5–72.6%`, `gm = 1.47–1.51x`)
- `core_64 / val` (aggregate-only): **`102/124` (`82.3%`, `gm = 1.1824x`)**
- `typed_64` (from M104, untouched since Round 98): `174/200` (`87.0%`, `208/208` proved; unseen `typed_32 = 87.5%`, unseen `typed_16 = 87.5%`)
- `regression_smoke`: **`62/62` (`0.7797x`)**

## Engineering Guardrails
- **ZERO edits to `src/proof/rewrite_proof.ml`!**
- **100% general, width-polymorphic typed bitvector algebra** (works identically for ANY power-of-two width `w = 16, 32, 64, 128`, no hardcoded constants, bitwidths, or variable names).
- **Zero impact on `core_64` wall time:** All rules below trigger ONLY on typed ops (`Ite`, `Lshr`/`Ashr`/`Lsl`, `Uext`/`Sext`/`Restrict`/`Concat`, `Ult`/`Slt`/`Ule`/`Sle`), which never occur in pure ring/bitwise `core_64` cases.
- **Strict holdout isolation:** Never inspect individual `"val"` cases of `typed_64`, `typed_32`, or `typed_16`! Develop exclusively against `"dev"` cases of `typed_64`, then verify generalization on unseen `typed_32` and `typed_16` aggregate scores!

## Components (Diagnosed from `"dev"`-Only Forensics on `m104-v2-typed64`)

### Component 109A — Half-Word Barrel-Decoder Shift Reassembly (`typed-decoded-boundary-placement`, `0/8 -> ~8/8`!)
- **Root cause (`2db2fb88`, `880b3ff2`, `198fe521`):** A shift by a `(m+1)`-bit amount `k` on a `w = 2^m`-bit value `a` (`half = w / 2`) is expanded into a 2-level `Ite` barrel decoder checking bit `m` (out-of-range clamp/zero) and bit `m-1` (half-word shift by `w/2`), with low `m-1` bits `lo_k = restrict(0, m-2) k` shifting inside the half-word. Collapsing this inner barrel decoder immediately unlocks the outer quadrant shift/rotate reassembler too!
- **Width-polymorphic rules (for any `w = 2^m >= 4`, `half = w / 2`, `E.sizeof k = m + 1`):**
  1. **Logical right shift (`2db2fb88`):**
     ```
     (restrict(m, m) k ? 0<w>
       : (restrict(m-1, m-1) k
            ? uext(half) ((restrict(half, w-1) a) >> uext(half - (m-1)) (restrict(0, m-2) k))
            : a >> uext(w - (m-1)) (restrict(0, m-2) k)))
     ==>  a >> uext(w - (m+1)) k
     ```
  2. **Logical left shift (`880b3ff2`):**
     ```
     (restrict(m, m) k ? 0<w>
       : ((restrict(m-1, m-1) k ? (restrict(0, half-1) a ++ 0<half>) : a)
            << uext(w - (m-1)) (restrict(0, m-2) k)))
     ==>  a << uext(w - (m+1)) k
     ```
     (Also handle the equivalent branch-pushed form where `<<` is inside both branches of `restrict(m-1, m-1) k ? ... : ...`!)
  3. **Arithmetic right shift (`198fe521`):**
     ```
     b >>s (restrict(m, m) k ? (w-1)<w>
              : (restrict(m-1, m-1) k
                   ? (half<w> + uext(w - (m-1)) (restrict(0, m-2) k))
                   : uext(w - (m-1)) (restrict(0, m-2) k)))
     ==>  b >>s uext(w - (m+1)) k
     ```
     (Also handle `restrict(m, m) k ? sext(w-1)(restrict(w-1, w-1) b) : ...` and commuted `+` inside `half<w> + uext(...)`!)
  4. **Proof:** 1-ms abstract SMT via `Rewrite.accepts` (`$a, $k` abstract to 2 fresh variables!).
  - **Note on outer quadrant decoder:** Once the inner barrel shift collapses on `2db2fb88`, `880b3ff2`, `198fe521`, verify whether the outer 4-way `Ite` (`restrict(4,5) s == 0 ? ...`) already collapses via existing `typed` passes or needs `uext`/`sext` shift-amount tolerance in the existing quadrant shift/rotate reassembler!

### Component 109B — Iterative Multi-Limb Carry/Borrow Chain Reassembly (`typed-nested-flag-arithmetic`, `2/8 -> ~8/8`!)
- **Root cause (`5cec3591` `82 -> 48`, `83381739` `104 -> 48`, `b3437f4e` `114 -> 54`):**
  A full-width `2h`-bit subtract-with-borrow (or add-with-carry) is split into 2 limbs of width `h` (or recursively 4 limbs of width `h/2`!), chaining the lower limb's borrow/carry bit into the upper limb!
- **Width-polymorphic rules (for any limb width `h >= 1`, `w = 2 * h`):**
  1. **2-limb borrow-out flag:**
     ```
     restrict(h, h) ((uext(1) hi_a - uext(1) hi_b) - uext(h) (restrict(h, h) ((uext(1) lo_a - uext(1) lo_b) - uext(h) c_in)))
     ==>  restrict(w, w) ((uext(1) A - uext(1) B) - uext(w) c_in)
     ```
     where `A = merge_limbs hi_a lo_a` (if `hi_a = restrict(h, w-1) X` and `lo_a = restrict(0, h-1) X` then `X`, else `hi_a ++ lo_a`), and similarly for `B = merge_limbs hi_b lo_b`. (Also handle the `c_in = 0` / 2-term variant without `- uext(h) c_in`!)
  2. **2-limb borrow difference concat:**
     ```
     ((hi_a - hi_b) - uext(h-1) (restrict(h, h) ((uext(1) lo_a - uext(1) lo_b) - uext(h) c_in)))
       ++ ((lo_a - lo_b) - uext(h-1) c_in)
     ==>  (A - B) - uext(w-1) c_in
     ```
     (Note: `(A - B) - uext(w-1) c_in` is EVEN SMALLER than `restrict(0, w-1) ((uext(1) A - uext(1) B) - uext(w) c_in)`!)
  3. **Symmetric 2-limb add-with-carry flag & sum concat (`+` instead of `-`)!**
  4. **Iterative bottom-up application:** Because `dag_bottom_up_simplify` runs bottom-up, 4-limb chains (`16+16+16+16 -> 32+32 -> 64`, as in `83381739`) collapse automatically in two passes (`h=16 -> 32`, then `h=32 -> 64`)!
  5. **Proof:** 1-ms abstract SMT via `Rewrite.accepts` (`$A, $B, $c_in`).

### Component 109C — Sign-Bit-Flipped Unsigned-to-Signed Comparison (`typed-predicate-operand-routing`, `20/24 -> ~24/24`!)
- **Root cause (`6b14374a`, `8ee57663`):** `((0x3<3> ^ tag<3>) <u (0x4<3> ^ uext(1) key<2>))` is literally `((~tag<3>) <s uext(1) key<2>)` because `0x4<3> = 1 << 2` (the sign bit of width 3) and `0x3<3> ^ tag = 0x4<3> ^ (~tag)`!
- **Width-polymorphic textbook identity (for ANY width `w >= 2`, `sign_bit = 1 << (w - 1)`, `lo_mask = sign_bit - 1`):**
  For `op` in `{Ult -> Slt, Ule -> Sle, Ugt -> Sgt, Uge -> Sge}`:
  - `(sign_bit ^ x) op_u (sign_bit ^ y)  ==>  x op_s y`
  - `(lo_mask ^ x) op_u (sign_bit ^ y)   ==>  (~x) op_s y`
  - `(sign_bit ^ x) op_u (lo_mask ^ y)   ==>  x op_s (~y)`
  - `(lo_mask ^ x) op_u (lo_mask ^ y)    ==>  (~x) op_s (~y)` (strictly smaller: `y op_s_swapped x`!)
  (Match both operand orders of `^`!)
- Also check `4eb71ec8` (`(~(sext(w-1) c & A)) & ((~B) | sext(w-1) c)` -> De Morgan mux `(c ? (~A) : (~B))` where `c` is a 1-bit predicate!).

### Component 109D — Guarded Shift-Amount Clamping (`typed-guarded-movement`, `14/18 -> ~18/18`!)
- **Root cause (`4d22c320`, `dca69b33`, `96a32304`, all 1–2 nodes above GT):**
  `a >>s (e<1> ? (w-1)<w> : uext(w-k) p<k>)` -> `a >>s uext(w-(m+1)) (e<1> ++ uext(m-k) p<k>)` and `a >> (e<1> ? w<w> : uext(w-k) p<k>)` -> `a >> uext(w-(m+1)) (e<1> ++ uext(m-k) p<k>)` (strictly lowers cost when `e` is a 1-bit guard and `w = 2^m`, `k < m`!).

## Required Verification Protocol
1. Add width-polymorphic (`w16`, `w32`, `w64`) unit + replay tests in `test/round109_test.ml` covering `109A`–`109D` and register in `test/dune` and `Makefile` (`test-fast`).
2. **Fast inner loop FIRST (`< 20s`):** Run `make test-fast` AND a targeted `"dev"`-only self-check on all 12 `typed_64` dev cases:
   - `2db2fb88020f75b2_w64`, `880b3ff25ce22e06_w64`, `198fe521cfbd056d_w64` (`typed-decoded-boundary-placement`)
   - `833817390d079f9d_w64`, `b3437f4eacd27c1b_w64`, `5cec35911355035e_w64` (`typed-nested-flag-arithmetic`)
   - `4eb71ec8fd48b734_w64`, `6b14374a61969b49_w64`, `8ee57663dd275661_w64` (`typed-predicate-operand-routing`)
   - `4d22c320eabac66e_w64`, `dca69b337e6f6ad7_w64`, `96a32304227efff3_w64` (`typed-guarded-movement`)
   Verify they drop to exact GT (or beat GT) cleanly!
3. **Full Typed + Smoke Audit (`--workers 8 --proof-first --ground-truth-costs-only`, sequential!):**
   - Run `r109-v2-typed64` (`datasets/leeky_v2/adapted/typed_64`, ~85s)
   - Run `r109-v2-typed32` (`datasets/leeky_v2/adapted/typed_32`, unseen width! aggregate-only for `val`, ~75s)
   - Run `r109-v2-typed16` (`datasets/leeky_v2/adapted/typed_16`, unseen width! aggregate-only for `val`, ~65s)
   - Run `r109-smoke` (`datasets/hard_cases/regression_smoke`, ~25s)
   - Confirm **100% proved (0 ref / 0 U/E/T)** across all 4 suites and strong jumps across `typed_64`, `typed_32`, AND `typed_16`!
4. Run `DUNE_CONFIG__JOBS=1 make test`, update `docs/IMPLEMENTATION_RESULTS.md`, remove temp dirs, and commit Round 109 cleanly!
