# Neon Review 79 — Leeky v2 Core Wave 2 (O(1) Low-k Proofs, Abstracted Ring Polynomials, Low-Width Opaque Probe)

## Context & Round 78 Audit
- **Round 78 (`a38e4d1`, pushed to `origin/proof-coverage`):** Audited & approved! Zero `rewrite_proof.ml` edits, warning-clean `make test`, `r78-smoke`: `62/62` strict, `57/58` exact, `0.8032x`, `0` refutations.
- **Leeky v2 `typed_64` jump (`208/208` established, `0` refutations, `0` timeouts):**
  - `mba-typed-boundaries-v2`: **`36/200 (18.0%, 16.6% fam-eq, 2.0394x) -> 67/200 (33.5%, 31.0% fam-eq, 1.9136x)`** (`+31` exacts, strict `107 -> 149`!).
  - `typed-biased-motion-windows`: `0/8 -> 8/8 (100.0%)`; `typed-predicate-operand-routing`: `8/24 -> 16/24 (66.7%)`; `typed-guarded-movement`: `1/18 -> 9/18 (50.0%)`; `typed-staggered-field-packing`: `0/24 -> 12/24 (50.0%)`; `typed-count-cast-sign-fill`: `9/24 -> 12/24 (50.0%)`.
  - Uninspected `typed/val` (aggregate-only): **`10/47 (21.3%, 1.8531x) -> 13/47 (27.7%, 1.7832x)`**.

## Objective (Round 79 — Leeky v2 Core Wave 2)
Read-only `dev`-split forensics on `r77-v2-core64` identified four 100% general algebraic / proof-decomposition bottlenecks behind the worst remaining `core_64` families (`oses-dependent-feedback-inverse` 0/39 @ 60.3x, `order-three-dual-readouts` 0/18 @ 33.5x, `correlated-divided-difference` 0/8 @ 69.0x, `oses-quadratic-transvection-readouts` 18/39, `oses-skew-cube-product-differences` 6/18, `dyadic-norm-carry` 1/8 @ 8.23x).

**Strict anti-overfitting rule:** NEVER inspect any `"val"` case in `datasets/leeky_v2/adapted/` or any case in v1 `heldout_balanced64/`. Report `"val"` in aggregate only via `scripts/score_leeky_v2.py`.

---

## Scope & Implementation Spec

### 1. O(1)-per-node Congruence Proof Decomposition for `lowk_restrict_pushdown`
**Files:** `src/greysynth/norm_peepholes.ml`, `src/greysynth/norm_probes.ml`, `src/greysynth/normalization.ml`

**Root cause:** Currently `lowk_restrict_pushdown` emits an SMT edge `(restrict(0, hi) (x op y), simp_op (low x) (low y))` at every internal node, and `(restrict(0, hi) (c * HUGE), 0)` at annihilated products/masks/shifts. Because `x`, `y`, and `HUGE` do not appear verbatim on the RHS, `Rewrite_proof.abstract_pair` cannot abstract them — causing Bitwuzla to time out on 1,600-node subtrees!

**Fix (100% general congruence decomposition, ZERO `rewrite_proof.ml` edits needed):**
Update `lowk_restrict_pushdown` to collect and return `(candidate, pushed, smt_equalities, linear_mba_equalities, ring_equalities, inner, annihilated)`:
- At every recursive step `low node` (with `lhs = E.restrict ~lo:0 ~hi node`):
  - **`Unary (Not | Minus)` on `x`:**
    - Emit SMT edge `(lhs, E.unary op (E.restrict ~lo:0 ~hi x))` (`x` shared on both sides -> `abstract_pair` abstracts `x` -> `< 1 ms`!).
    - Return `E.unary op (low x)` (congruence closure automatically bridges `restrict x == low x`).
  - **`Unary (Uext _ | Sext _)` on `x` (`sizeof x >= width`) and `Unary (Restrict { lo = 0; hi = outer_hi })` on `x` (`outer_hi >= hi`):**
    - Emit SMT edge `(lhs, E.restrict ~lo:0 ~hi x)` (`x` shared on both sides -> `< 1 ms`!).
    - Return `low x`.
  - **Annihilators (2-step shared-operand bridge, O(1) SMT + O(1) decidable rule):**
    - `Mul (Cst c, y)` / `Mul (y, Cst c)` when `divisible c`:
      - SMT edge: `(lhs, E.binary E.Mul zero (E.restrict ~lo:0 ~hi y))` (`y` shared on both sides!).
      - Ring edge: `(E.binary E.Mul zero (E.restrict ~lo:0 ~hi y), zero)` (`ring_equal` proves `0 * opaque = 0` in O(1)!).
      - Return `zero`, set `annihilated := true`.
    - `And (Cst c, y)` / `And (y, Cst c)` when `divisible c`:
      - SMT edge: `(lhs, E.binary E.And zero (E.restrict ~lo:0 ~hi y))` (`y` shared!).
      - Linear MBA edge: `(E.binary E.And zero (E.restrict ~lo:0 ~hi y), zero)` (O(1)!).
      - Return `zero`, set `annihilated := true`.
    - `Or (Cst c, y)` / `Or (y, Cst c)` when `full c`:
      - SMT edge: `(lhs, E.binary E.Or fill (E.restrict ~lo:0 ~hi y))` (`y` shared!).
      - Linear MBA edge: `(E.binary E.Or fill (E.restrict ~lo:0 ~hi y), fill)` (O(1)!).
      - Return `fill`, set `annihilated := true`.
    - `Lsl (x, Cst k)` when `k >= width`:
      - SMT edge: `(lhs, E.binary E.And zero (E.restrict ~lo:0 ~hi x))` (`x` shared!).
      - Linear MBA edge: `(E.binary E.And zero (E.restrict ~lo:0 ~hi x), zero)` (O(1)!).
      - Return `zero`, set `annihilated := true`.
    - `Lsl (x, Cst k)` when `0 <= k < width`:
      - SMT edge: `(lhs, E.binary E.Lsl (E.restrict ~lo:0 ~hi x) (constant width k))` (`x` shared!).
      - Return `E.binary E.Lsl (low x) (constant width k)`.
  - **General `Binary (Plus | Minus | Mul | And | Or | Xor)` on `(x, y)`:**
    - Let `rx = E.restrict ~lo:0 ~hi x`, `ry = E.restrict ~lo:0 ~hi y`, `lx = low x`, `ly = low y`, `raw = E.binary op lx ly`, `result = simp_op lx ly`.
    - Emit SMT homomorphism edge `(lhs, E.binary op rx ry)` (both `x` and `y` shared verbatim on both sides -> `abstract_pair` abstracts both -> `< 1 ms`!).
    - If `not (E.is_equal raw result)` (e.g., `0 + ly -> ly`, `1 * ly -> ly`, `lx ^ lx -> 0`):
      - For `Plus | Minus | Mul`: emit `ring_equalities` edge `(raw, result)`.
      - For `And | Or | Xor`: emit `linear_mba_equalities` edge `(raw, result)`.
    - Return `result`.
  - **`Cst value`:** emit SMT edge `(lhs, constant width (constant_mod value))` (trivial constant fold).
- In `lowk_restrict_homomorphism_candidate` (`src/greysynth/norm_probes.ml`):
  - Merge the `linear_mba_equalities` and `ring_equalities` returned by `lowk_restrict_pushdown` with the post-minimization proof edges.
  - Also allow `dag_size_bounded ~limit:8192 inner <= 8192` (and in `normalization.ml`, allow the O(1) root-shape guarded low-k check up to `cost <= 16384` and `24` calls).

---

### 2. Repeated-Subterm Opaque Abstraction in `ring_polynomial_candidate` & Sound Fallback in `ring_equal`
**Files:** `src/greysynth/norm_poly.ml`, `src/proof/rewrite_proof.ml`, `src/greysynth/normalization.ml`, `test/proof_test.ml`

**Root cause:** Structured polynomials (`order-three-dual-readouts`, `oses-quadratic-transvection-readouts`, `correlated-divided-difference`, `oses-skew-cube-product-differences`, and the outer Hensel inverse in `oses-dependent-feedback-inverse`) reuse compound additive/ring subterms `U = (x0 * x1) + (x2 ^ x3)` multiple times. Expanding `U` down to leaves explodes degree past 8/16 and monomials past 256/4096, even though treating repeated ring subterms as opaque indeterminates gives a `< 50`-monomial polynomial that cancels in `< 1 ms`.

**Producer (`src/greysynth/norm_poly.ml`):**
- Parameterize `ring_polynomial_candidate` with an optional `?(opaque_node : (E.t -> bool) option)` predicate (when `Some pred`, any non-root node with `pred node = true` is treated as opaque `add_term [ node ] Z.one RingPolynomial.empty`).
- Keep the default concrete `ring_polynomial_candidate` fast path unchanged!
- Add a fallback inside `ring_polynomial_candidate` (or a wrapper called from `ring_polynomial_candidate` / `ring_not_bridge_candidate` when concrete expansion raises `Ring_candidate_too_complex` or fails to reduce on `cost >= 16` and `dag_size <= 4096`):
  - Compute `refcount` for every node reachable along the ring spine (`Unary Minus`, `Binary (Plus | Minus | Mul)`).
  - Compute `max_descendant_refcount` along the ring spine for every ring node (maximum `refcount` of any strict ring descendant of `n` that is a `Plus | Minus | Mul` with `cost >= 3`).
  - Try two deterministic opaque predicates in order (stopping at the first that reduces `cost candidate < cost expression`):
    1. **Strategy A (`additive_atoms`)**: `n != root` AND `n` is `Plus | Minus` with `cost n >= 3` AND `refcount(n) >= 2` AND `max_descendant_refcount(n) <= refcount(n)` (marks self-contained repeated sums like `U = (x0*x1)+(x2^x3)` opaque, while letting `U + 1` or `A = B + T` expand into `X_U + 1` and `X_B + X_T` when `U`/`B` has strictly higher refcount!).
    2. **Strategy B (`freq3_frontier`)**: `n != root` AND `n` is `Plus | Minus | Mul` with `cost n >= 3` AND `refcount(n) >= 3` (top-down frontier stops at the first `refcount >= 3` ring node).
- Also widen `ring_polynomial_candidate` budget when called from `dag_bottom_up_simplify` / `local_candidates` for large roots (`max_operations:100_000`, `max_monomials:2048`, `max_degree:12`, `cost <= 8192` or `dag_size <= 4096`) while keeping `check_timeout ()` every 256 ops so there is zero latency blowup.

**Sound Checker Fallback (`src/proof/rewrite_proof.ml` — STRICT AUDIT REQUIRED):**
- In `ring_equal g left right`:
  - Factor the core expansion into `ring_equal_with_opaque ~is_opaque g left right`.
  - First run `ring_equal_with_opaque ~is_opaque:(fun _ -> false) g left right` (100% identical to current behavior and zero cost on existing proofs!).
  - ONLY if concrete expansion returns `Ring_limit_exceeded`:
    - Compute `refcount` across the ring spines of BOTH `left` and `right` in the hash-consed graph `g` (never marking `left` or `right` themselves opaque).
    - Compute `max_descendant_refcount` on ring nodes (`bvadd | bvsub | bvmul`, `cost >= 3`).
    - Try Strategy A (`bvadd | bvsub`, `cost >= 3`, `refcount >= 2`, `max_descendant_refcount <= refcount`) and, if not `Ring_equal`, Strategy B (`bvadd | bvsub | bvmul`, `cost >= 3`, `refcount >= 3`).
    - **CRITICAL SOUNDNESS RULE:** If an abstracted pass returns `Ring_equal`, return `Ring_equal` (valid by ring homomorphism $\Phi_\sigma(X_{\text{id}}) = \llbracket \text{id} \rrbracket_\sigma$ on hash-consed IDs!). If an abstracted pass returns `Ring_not_equal` or `Ring_limit_exceeded`, do **NOT** return `Ring_not_equal` — return `Ring_limit_exceeded` (since abstraction is stronger and cannot refute concrete equality!).
- **MANDATORY `test/proof_test.ml` tests (positive + negative Bitwuzla cross-tests):**
  1. Positive: high-degree polynomial over repeated compound subterms where concrete `ring_equal` hits `Ring_limit_exceeded`, abstracted `ring_equal` proves `Ring_equal`, and certificate replay (`verify_certificate`) succeeds.
  2. Negative: same polynomial with RHS perturbed by `+ 1` or flipped sign MUST be rejected (not `Ring_equal`, certificate rejected), cross-verified SAT by Bitwuzla!
  3. Negative: structurally distinct repeated subterms (`(x0 + x1)` vs `(x0 + x2)`) MUST NOT conflate to the same indeterminate, cross-verified SAT by Bitwuzla!

---

### 3. Low-Width (`width <= 8`) Univariate Opaque-Atom Exact Probe
**Files:** `src/greysynth/norm_probes.ml`, `src/greysynth/normalization.ml`

**Root cause:** Narrow-width modular power/polynomial identities over compound atoms like `(restrict(0,4) ((x5|x6)^x4))^8 == (restrict(0,4) ((x5|x6)^x4)) & 1` (`dyadic-norm-carry`) are missed because `probe_low_width_exact` requires `<= 1` variable in the entire expression, and `probe_opaque_atoms_list` excludes non-constant `Mul` from its shell.

**Fix (ZERO `rewrite_proof.ml` edits):**
- Add `probe_low_width_opaque cost expression` in `src/greysynth/norm_probes.ml`:
  - Guard: `let width = E.sizeof expression in width >= 2 && width <= 8 && cost expression >= 5 && cost expression <= 256 && dag_size_bounded ~limit:128 expression <= 128`.
  - Walk through shell ops (`Cst`, `Not`, `Minus`, `Plus`, `Minus`, `Mul`, `And`, `Or`, `Xor`, `Lsl`/`Lsr`/`Asr` with constant shift) of width `width`; collect every other width-`width` node as an opaque leaf atom.
  - If there is **exactly 1 unique opaque leaf atom `A`** (and `not (E.is_equal expression A)`):
    - Replace `A` by fresh `width`-bit variable `$greysynth.opaque.0` -> `abstract_expr`.
    - Evaluate `abstract_expr` exhaustively on all `2^width` values `0 .. (1 lsl width) - 1`.
    - Generate candidates from `Smir_interp.analytical_candidates ~width ~target ~expression:var0 ~values`, plus `E.binary E.And var0 (constant width Z.one)` and `E.unary (E.Uext (width - 1)) (E.restrict ~lo:0 ~hi:0 var0)`.
    - Keep only candidates agreeing on ALL `2^width` inputs, restore `var0 -> A`, keep `cost candidate < cost expression`, sort by cost, return cheapest.
- Wire into `local_candidates` (with `direct "low-width-opaque"`) and `dag_bottom_up_simplify` (under `if E.sizeof !result >= 2 && E.sizeof !result <= 8 && cost !result >= 5 && cost !result <= 256`, gated by `Rewrite.accepts ~timeout:0.15 ~pass:"low-width-opaque"`). Because `abstract_pair` abstracts `A` into a single `<= 8`-bit variable, Bitwuzla proves it in `< 1 ms`!

---

### 4. Associated Boolean-Sum Peephole
**File:** `src/greysynth/norm_peepholes.ml`

In `peepholes`, add the associated `(a & b) + (a | b) == a + b` rule for `E.Plus`:
- `(a & b) + (z + (a | b))` / `(a & b) + ((a | b) + z)` / `(a | b) + (z + (a & b))` / `(a | b) + ((a & b) + z)` (with commuted `a, b` matching via `same`) `-> E.binary E.Plus z (E.binary E.Plus a b)` (and similarly for `(z + (a & b)) + (a | b)` / `((a & b) + z) + (a | b)`).

---

## Verification & Acceptance Gates
1. **Unit & Proof Tests:**
   - Add `test/round79_test.ml` testing all 4 items (O(1) `lowk_restrict_pushdown` on deep annihilated trees, abstracted `ring_polynomial_candidate`, `probe_low_width_opaque` on `a^8 mod 32 -> a & 1`, and associated `(a&b)+(1+(a|b))`).
   - Add mandatory positive + negative Bitwuzla cross-tests for abstracted `ring_equal` in `test/proof_test.ml`.
   - Full warning-clean `make test` MUST pass 100%.
2. **Smoke Regression Gate (`--workers 8`):**
   - Audit `datasets/hard_cases/regression_smoke` -> `/tmp/r79-smoke/out.jsonl`.
   - Must hold: `62/62` proved, `0` refutations, `0` timeouts, `62/62` strict, `>= 57/58` exact, `<= 0.805x` geomean.
3. **Leeky v2 `core_64` Benchmark (`--workers 8`):**
   - Audit `datasets/leeky_v2/adapted/core_64` (`660` cases) -> `/tmp/r79-v2-core64/out.jsonl`.
   - Score with `python3 scripts/score_leeky_v2.py /tmp/r79-v2-core64/out.jsonl` -> `/tmp/r79-v2-core64-score.txt`.
   - Verify `660/660` established, **`0` refutations**, strong gains across `oses-dependent-feedback-inverse`, `order-three-dual-readouts`, `oses-quadratic-transvection-readouts`, `correlated-divided-difference`, `dyadic-norm-carry`, and aggregate-only `core/val` improvement!
4. **Update `docs/IMPLEMENTATION_RESULTS.md`** with concise factual Round 79 results and commit cleanly on `proof-coverage`. (I will audit `src/proof/rewrite_proof.ml` line-by-line before pushing!)
