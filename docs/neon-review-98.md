# Neon Review — Round 98 (Leeky v2 Typed Wave 8: Zero `0%` Families Across Entire Benchmark! `typed-decoded-boundary-placement`, `typed-guarded-movement` 100%, Aligned `bitwise_concat_factoring` & 2-Limb Carry-Out Recombination)

## Round 97 Verification Summary
- **Zero `src/proof/rewrite_proof.ml` edits.**
- **`make test`:** warning-clean build and full test suite passing (`round97_test` green, `permutation64` zero-SMT green).
- **`r97-smoke`:** `62/62` proved (`0` refutations, `0` unknowns, `0.7954x`).
- **Authoritative `r97-v2-core64` (`660/660` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - **`core/mba-core-capabilities-v2`:** **`322/448` (`71.9%`, `fam-eq=68.2%`) @ `1.4070x`** (**`+20` exact in one wave!!** `+71` exact over R76 baseline `251/448`, first time `> 70%`!).
  - **`core/mba-oses-inspired-v2`:** **`104/190` (`54.7%`, `fam-eq=49.0%`) @ `1.9121x`** (`oses-quadratic-transvection-readouts` `28/39 = 71.8%`).
  - **`core/mba-regression-v2`:** **`22/22` (`100.0%`, `1.0000x`)**.
  - **Uninspected `core/val` (aggregate-only):** **`78/124` (`62.9%`) @ `1.5808x`** (**ALL-TIME RECORD** on both exact% and geomean!).
  - **Huge family leaps:** `threshold-xor-product-triangles` **`13/39 -> 25/39` (`64.1%`, `1.339x`, `+12` exact!)**, `signed_wrapping_borrow` **`9/21 -> 13/21` (`61.9%`, `1.197x`, `+4` exact!)**, `interacting-product-convolutions` `15/39 -> 17/39`, `order-three-dual-readouts` `9/18 -> 10/18` (`6.82x -> 5.51x`), `linear_overlap_accounting` `34/39 -> 35/39 (89.7%)`.

---

## Round 98 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All 4 general, width-polymorphic passes below come **strictly from `"dev"`-split misses** of `/tmp/r96b-v2-typed64/out.jsonl` (`typed/val` remains strictly uninspected and aggregate-only). They eliminate `typed-decoded-boundary-placement` (**our VERY LAST `0%` family across ALL 37 core + typed families!**) and push **`mba-typed-boundaries-v2` past `180+/200` (`90%+`)** on BOTH `typed_64` AND unseen 32-bit `typed/w32`!

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 98.**

### 1. Overshift ITE Shift-Count Folding & Bare-Condition `Ite` Barrel Merge (`typed-decoded-boundary-placement`: `0/8 -> ~6–8/8` — ZERO `0%` Families Left!)
- **Exact Gaps (`dev` examples):**
  1. `0be02b845a87a6c0_w64` (`21 -> 20` GT — **1 node away!**):
     `cond ? 0x0<64> : (c<64> << count)` == `c<64> << (cond ? 64 : count)`!
     In bitvector semantics (`bvshl` / `bvlshr`), shifting a `w`-bit value by `w` produces `0<w>` identically!
  2. `923a39acb8575de5_w64` (`18 -> 17` GT — **1 node away!**):
     `cond ? (sext(63) (restrict(63,63) c<64>)) : (c<64> >>s count)` == `c<64> >>s (cond ? 63 : count)`!
     Check why our existing `E.Ite` rule (`norm_peepholes.ml:2536`) didn't fire on `923a39acb8575de5_w64` (probably because `cond ? ... : (c >>s count)` wasn't visited after `barrel_shift` collapsed `count` to `uext(58)(restrict(32,37) ...)`, or `cost` check tied on DAG cost — verify directly on `923a39acb8575de5_w64`!).
  3. `ec3961679b89db6d_w64` (`45 -> 17` GT) & `92202d6b4bd61058_w64` (`31 -> 17` GT):
     Contain `(restrict(5,5) S) ? (uext(32) ((restrict(32,63) a<64>) >> (uext(27) (restrict(0,4) S)))) : (a<64> >> (uext(59) (restrict(0,4) S)))`!
     Notice why the `E.Ite` barrel merge missed it: after `(c == 0<1>) ? A : B -> c ? B : A`, the condition is bare `restrict(5,5) S` (not `restrict(5,5) S == 0<1>`), with the half-shifted branch in `t` and the unshifted branch in `e`!
- **General Fix (`src/greysynth/norm_peepholes.ml`):**
  - On `E.Ite { c; t; e; _ }` (for `op in {E.Lsl; E.Lsr}`, width `w = E.sizeof expression`, both branch orders):
    - `c ? 0<w> : (X op count)` -> `X op (c ? w : count)` (and `c ? (X op count) : 0<w>` -> `X op (c ? count : w)`).
  - Fix the `E.Ite` barrel merge (width-polymorphic for any power-of-2 `w = 2 * half`, `1 lsl k = half`, `op in {E.Lsr; E.Asr; E.Lsl; E.Rol; E.Ror}`):
    - Accept BOTH bare `bit ? half_branch : base_branch` AND `(bit == 0<1>) ? base_branch : half_branch` (for `bit = restrict(lo+k, lo+k) S`, `low = restrict(lo, lo+k-1) S`), emitting `X op (uext(w-k-1) (restrict(lo, lo+k) S))`!
- **Mandatory dev self-checks:** `0be02b845a87a6c0_w64 <= 20`, `923a39acb8575de5_w64 <= 17`, `ec3961679b89db6d_w64 <= 17`, `92202d6b4bd61058_w64 <= 17`!

### 2. High-Bit Guarded Shift-Count ITE (`typed-guarded-movement`: `14/18 -> 18/18 = 100%`!)
- **Exact Gaps (`dev` examples — ALL 3 remaining `dev` misses!):**
  1. `4d22c320eabac66e_w64` (`18 -> 16` GT): `f<1> ? 0<64> : (X >> uext(62) q<2>)` -> `X >> (f<1> ? 64 : uext(62) q<2>)` (handled automatically by Item 1!).
  2. `dca69b337e6f6ad7_w64` (`17 -> 16` GT) & `96a32304227efff3_w64` (`18 -> 17` GT):
     Contain `X >> (uext(w-k-1) (flag<1> ++ (uext(k-m) q<m>)))` where `1 lsl k = w` (e.g. `w = 64, k = 6`, so `flag<1>` is at bit `6` = value `64`, which saturates `>>` to `0`!) -> `X >> (flag<1> ? w : uext(w-m) q<m>)` (4 nodes instead of 5 — saves 1 node, hitting exact GT on BOTH!).
- **General Fix (`src/greysynth/norm_peepholes.ml`):**
  - On `E.Binary { f = (E.Lsl | E.Lsr); x; y = E.Unary { f = E.Uext _; x = E.Binary { f = E.Concat; x = flag; y = E.Unary { f = E.Uext _; x = q; _ }; _ }; _ }; _ }`:
    - When `w = E.sizeof expression` is a power of 2 (`1 lsl k = w`), `E.sizeof flag = 1`, and `E.sizeof (uext q) = k`: emit `E.binary f x (E.ite flag (integer w w) (E.unary (E.Uext (w - E.sizeof q)) q))` (strictly when cost drops!).
- **Mandatory dev self-checks:** `4d22c320eabac66e_w64 <= 16`, `dca69b337e6f6ad7_w64 <= 16`, `96a32304227efff3_w64 <= 17`!

### 3. Boundary-Aware `bitwise_concat_factoring` Alignment (`typed-staggered-field-packing`: `14/24 -> 22–24/24`!)
- **Exact Gaps (`dev` examples):**
  - `46f714d95ea0c79e_w64` (`25 -> 23` GT) and `0810412bb39cfe15_w64` (`25 -> 23` GT) lost 2 nodes because `bitwise_concat_factoring`'s `align` (`norm_peepholes.ml:1077`) only checked `adjacent` on raw unflattened `(a, b)` rather than `last (flatten [] prev)` vs `List.hd (flatten [] cur)`, and didn't look ahead one leaf when the previous leaf didn't break a tie!
  - Fix `align` in `bitwise_concat_factoring` to:
    1. Compare `last_slice prev` (last element of `flatten [] prev`) against `first_slice cur` (first element of `flatten [] cur`), AND
    2. When choosing orientation of `(op, a, b)` with a following leaf `(op', c, d)`, score BOTH `(prev -> cur)` AND `(cur -> next)` (trying the 2 orientations `(a,b)` vs `(b,a)` against the best of `(c,d)` / `(d,c)` when `prev` is `None` or tied) — still `O(n)` for `n <= 16` leaves!
  - **Do NOT touch `greysynth.ml:702`** (keep `size_of_expr !best > 256` so `typed-cross-limb-carry-borrow` & `typed-comparison-flag-consumers` stay regression-free!).
- **Mandatory dev self-checks:** `46f714d95ea0c79e_w64 <= 23`, `0810412bb39cfe15_w64 <= 23`!

### 4. Mixed-Pair `limb_recombination` & 2-Limb Carry-Out / Borrow-Out Recombination (`typed-nested-flag-arithmetic`: `1/8 -> ~6–8/8`!)
- **Exact Gaps (`dev` examples):**
  - `5cec35911355035e_w64` (`94 -> 48` GT) and `b3437f4eacd27c1b_w64` (`114 -> 54` GT):
    1. In `limb_recombination` (`norm_peepholes.ml`), for `sub`/`add`/`sub_with_borrow`/`add_with_carry`: when `recombine_slice_pair` succeeds on ONE operand (`Some wide_a`) and the other operand is `(high_b, low_b)` of matching widths, allow `wide_b = E.binary E.Concat high_b low_b`! (This collapses `((hi(b) - q) - borrow) ++ ((lo(b) - p) - bin)` -> `(b - (q ++ p)) - uext(w-1) bin`!)
    2. Add **2-limb carry-out / borrow-out recombination** on `E.Unary { f = E.Restrict { lo = k; hi = k }; x = inner; _ }` (where `E.sizeof inner = k + 1`):
       - **Carry-out (`+`):** when `inner` is `(uext(1) hi_a) + (uext(1) hi_b) + (uext(k) low_carry)` (all `+` orders) and `low_carry = restrict(m, m) ((uext(1) lo_a) + (uext(1) lo_b) + (uext(m) cin))` (or without `cin`), where at least one of `(hi_a, lo_a)` or `(hi_b, lo_b)` recombines via `recombine_slice_pair` (the other falling back to `Concat`), emit `restrict(k+m, k+m) ((uext(1) wide_a) + (uext(1) wide_b) + (uext(k+m) cin))`!
       - **Borrow-out (`-`):** symmetrically for `((uext(1) hi_a) - (uext(1) hi_b)) - (uext(k) low_borrow)` where `low_borrow = restrict(m, m) (((uext(1) lo_a) - (uext(1) lo_b)) - (uext(m) bin))` (or without `bin`), emit `restrict(k+m, k+m) (((uext(1) wide_a) - (uext(1) wide_b)) - (uext(k+m) bin))`!
- **Mandatory dev self-checks:** `5cec35911355035e_w64 <= 48`, `b3437f4eacd27c1b_w64 <= 54`!

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Verify ALL 11 mandatory `dev` self-checks BEFORE full suites (`0be02b845a87a6c0 <= 20`, `923a39acb8575de5 <= 17`, `ec3961679b89db6d <= 17`, `92202d6b4bd61058 <= 17`, `4d22c320eabac66e <= 16`, `dca69b337e6f6ad7 <= 16`, `96a32304227efff3 <= 17`, `46f714d95ea0c79e <= 23`, `0810412bb39cfe15 <= 23`, `5cec35911355035e <= 48`, `b3437f4eacd27c1b <= 54`).
3. Add `test/round98_test.ml` (registered in `test/dune`) with independent `Rewrite_proof.verify` replay across widths `32` and `64`, and run `DUNE_CONFIG__JOBS=1 make test` (warning-clean).
4. Run `r98-smoke` (`62/62`, `0` refutations), `r98-v2-typed64` (`--workers 8`, `208/208` proved, **`0` refutations, `0` unknowns**; score -> `/tmp/r98-v2-typed64-score.txt`), AND unseen 32-bit `r98-v2-typed32` (`--workers 8`, `208/208` proved, `0` refutations, `0` unknowns; score -> `/tmp/r98-v2-typed32-score.txt`) — confirming **ZERO `0%` families across ALL 37 core + typed families** and width-polymorphic `64b`/`32b` parity! (Do NOT inspect individual `typed/val` cases.)
5. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage` (do NOT push; I will verify and push).
