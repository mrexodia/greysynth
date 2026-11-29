# Neon Review — Round 94 (Leeky v2 Core Wave 9: `u - 2*(u&a)` Bilinear Nilpotence, Compound-Atom Partial Linear MBA, Zero-SMT Negation Cleanup & Bit-0 Pull-Out)

## Round 93 Verification Summary (Pushed @ `321d353`)
- **Zero `src/proof/rewrite_proof.ml` edits** in `321d353`.
- **`make test`:** warning-clean build and full test suite passing (`round93_test` green).
- **Authoritative `r93-v2-typed64` & Unseen `r93-v2-typed32` (`416/416` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - `typed_64`: **`142/200` (`71.0%`, `fam-eq=67.7%`, `189/200` strict) @ `1.1675x`** (up `+15` exact and `-15.8%` geomean from R90 `127/200 @ 1.3870x`; up `+106` exact from R76 baseline `36/200 = 18.0% @ 2.0394x`!).
    - `typed-total-division`: **`9/18 -> 18/18` (`100.0%`, `1.000x`)**!
    - `typed-cross-limb-carry-borrow`: **`9/18 -> 14/18` (`77.8%`, `1.231x`)**!
    - `typed-nested-flag-arithmetic`: **`0/8 -> 1/8` (`2.035x`, down from `3.176x`)**!
    - `typed-decoded-boundary-placement`: **`9.448x -> 5.144x`**!
    - Uninspected `typed/val`: **`32/47` (`68.1%`) @ `1.1830x`** (new all-time record!).
  - Unseen 32-bit `typed/w32`: **EXACT `142/200` (`71.0%`, `fam-eq=67.7%`) parity across all 12 families at `1.1537x`** (`typed/val` jumped `48.4% @ 1.7369x -> 58.1% @ 1.2767x`!).

---

## Round 94 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All 4 general, width-polymorphic algebraic fixes below come **strictly from `dev`-split cases** of `r91b-v2-core64` (`core/val` remains strictly uninspected and aggregate-only), each with a **mandatory `dev` self-check BEFORE running the full benchmark**.

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 94.**

### 1. Support `u - (2 * (u & a))` (Positive-2 Subtraction Form) in `xor_delta` & `bilinear ()` (`crossed-radix-phase-products`: `5/18 -> ~15–18/18`)
- **Exact Gap (`dev` example: `14a633c1a215794e_w64` `127 -> 11` GT):**
  - `14a633c1a215794e_w64` is already in exact bilinear nilpotent form:
    `((u ^ a) * (b ^ v)) - ((v - (2 * (b & v))) * a + b * (u - (2 * (u & a))))`
  - It ONLY missed `xor_delta` and `low_zero_algebra_candidate`'s `bilinear ()` because the delta terms are written with `E.Minus` and positive `2` (`u - (2 * (u & a))` and `v - (2 * (b & v))`) instead of `u + (-2) * (u & a)`!
- **General Fix:**
  - In `xor_delta` (`norm_peepholes.ml`) AND `low_zero_algebra_candidate`'s `bilinear ()` (`norm_peepholes.ml`): match BOTH `u + (-2) * (u & a)` AND `u - (2 * (u & a))` (all commutations of `u & a` and `2 * ...`), emitting `(u ^ a) - a` via a zero-SMT 2-variable `linear_mba_mod2w` equality!
  - Wire a lightweight zero-SMT `xor_delta` normalization step into `dag_bottom_up_simplify` right before `dag-low-zero-algebra` (or directly inside `bilinear ()` with `linear_mba_equalities`!) so it never depends on SMT budget.
  - **Mandatory dev self-check:** `crossed-radix-phase-products/14a633c1a215794e_w64` collapses `127 -> <= 11` (GT `11`), `proved_compositional`!

### 2. Full `-(a - b)` Flattening & Compound Bitwise-Operand Atom Preservation in `partial_linear_sum_candidate` (`signed_wrapping_borrow` `9/21 -> ~16+/21`, `interacting-product-convolutions` `11/39 -> ~20+/39`)
- **Exact Gaps (`dev` examples):**
  1. `interacting-product-convolutions/f5192e20e462ef46_w64` (`24 -> 20` GT):
     `(((x1 & x2) + x0) - (x5 - (~ x6))) + (2 * (x5 & x6))` — flattening `-(x5 - (~x6))` into `(-x5) + (~x6)` puts `(-x5)`, `+(~x6)`, and `+(2 * (x5 & x6))` into the `{x5, x6}` linear MBA group, which immediately simplifies to `x5 ^ (~x6)`!
  2. `signed_wrapping_borrow/3254e9a366b50c2a_w64` (`20 -> 15` GT):
     `((x5 + x6) & x4) - (((x3 + x4) + (x5 + x6)) - ((~ (x0 & x1)) | x2))` — keeping the compound subterm `A = (x5 + x6)` intact (because `A` appears as an operand of `A & x4` in the same sum!) lets `partial_linear_sum_candidate` match `(A & x4) - x4 - A == -(A | x4)` via `linear_mba_mod2w`!
- **General Fix (`partial_linear_sum_candidate` in `src/greysynth/norm_nonlinear.ml`):**
  1. Ensure additive flattening pushes negation through `Minus` (`-(a - b) -> (-a) + b`) and `Plus` (`-(a + b) -> (-a) + (-b)`).
  2. Collect compound additive subexpressions `A` that appear directly inside any bitwise node (`And | Or | Xor | Not`) within the expression's additive terms; during flattening, do NOT split an additive node `t` when `t` matches one of those collected bitwise-operand atoms `A` (so `A` stays intact as an opaque atom matching `A & B`!).
  - **Mandatory dev self-check:** `signed_wrapping_borrow/3254e9a366b50c2a_w64` drops `20 -> <= 15` (GT `15`) and `interacting-product-convolutions/f5192e20e462ef46_w64` drops `24 -> <= 20` (GT `20`), both `proved_compositional`!

### 3. Zero-SMT Unary Negation Cleanup in `dag_bottom_up_simplify` & Post-Egraph (`oses-dyadic-quotient-products`: `6/39 -> ~16+/39`)
- **Exact Gap (`dev` example: `e5a31a961035ead5_w64` `23 -> 22` GT):**
  - `((- ((1 ^ x2) * x1)) + x0)` stays 1 node above `(x0 - ((1 ^ x2) * x1))` because `(-A) + B -> B - A` was only in SMT-gated `peepholes` and did not run after e-graph/ring rewriting!
- **General Fix:**
  - Add a zero-SMT `unary_neg_cleanup_candidate`:
    - `(-A) + B -> B - A`, `B + (-A) -> B - A`, `(-A) * (-B) -> A * B` (proved via `ring_mod2w`, zero SMT!),
    - `-(1 + X) -> ~X`, `-(X + 1) -> ~X` (proved via `linear_mba_mod2w`, zero SMT!).
  - Run it in `dag_bottom_up_simplify`, `local_candidates` (as ring/linear, NOT SMT!), and in post-egraph / final zero-SMT `dag_bottom_up_simplify` cleanup!
  - **Mandatory dev self-check:** `oses-dyadic-quotient-products/e5a31a961035ead5_w64` drops `23 -> <= 22` (GT `22`), `proved_compositional`!

### 4. Bit-0 `0x1 & (uext/sext ...)` Pushdown & Pull-Out (`dyadic-norm-carry`: `0/8 -> ~6–8/8`)
- **Exact Gap (`dev` examples: `42b0b4b8d79c31a1_w64` `39 -> 31` GT, `470b59a2ae79429b_w64` `39 -> 31` GT):**
  - `0x1<64> & (uext(61) ((restrict(0,2) ((x2 ^ x5) | x0)) + ((0x4<3> * Y) ^ (0x1<3> & Z))))`:
    1. Pushing `restrict(0,0)` into `uext(61)` eliminates `0x4<3> * Y -> 0<1>`, leaving `uext(63) ((restrict(0,0) A) + (restrict(0,0) B))`.
    2. Pulling `uext(w-1) (restrict(0,0) ...)` back out over `Plus`/`Xor`/`And`/`Or`/`Not`/`Mul` of `restrict(0,0)` slices of width-`w` expressions (`uext(w-1) ((restrict(0,0) A) op (restrict(0,0) B)) -> 0x1<w> & (A op B)`) eliminates the redundant `restrict(0,0)` wrappers and drops `42b0b4b8d79c31a1_w64` and `470b59a2ae79429b_w64` from `39 -> <= 31` GT!
  - **Mandatory dev self-check:** `dyadic-norm-carry/42b0b4b8d79c31a1_w64` (`39 -> <= 31` GT) and `470b59a2ae79429b_w64` (`39 -> <= 31` GT), both `proved`/`proved_compositional`!

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Verify ALL mandatory `dev` self-checks BEFORE the full benchmark (`14a633c1a215794e_w64 <= 11`, `3254e9a366b50c2a_w64 <= 15`, `f5192e20e462ef46_w64 <= 20`, `e5a31a961035ead5_w64 <= 22`, `42b0b4b8d79c31a1_w64 <= 31`, `470b59a2ae79429b_w64 <= 31`).
3. Add `test/round94_test.ml` (registered in `test/dune`) with independent `Rewrite_proof.verify` replay for all 4 passes.
4. Run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, all tests green).
5. Run `r94-smoke` (`62/62` proved, `0` refutations) and `r94-v2-core64` (`--workers 8`, `660/660` proved, **`0` refutations, `0` unknowns, `0` errors, `0` timeouts**; score -> `/tmp/r94-v2-core64-score.txt` — target **`mba-core-capabilities-v2 >= 300/448 (67%+)`**, **`mba-oses-inspired-v2 >= 100/190 (52.6%+)`**, and new all-time record on uninspected `core/val` `>= 74/124`! Do NOT inspect individual `core/val` cases).
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit (do NOT push; I will verify and push).
