# Neon Review 83 — Leeky v2 Core Wave 3 (Unblock Abstracted Ring on Overflow, Half-Word Nilpotent/Low-Slice Algebra, Parity-XOR & Bit-0 Cleanup)

## Context & Milestone-82 Verification Summary (`dd6c13b`, pushed to `origin/proof-coverage`)
All **1,196 / 1,196** Milestone-82 verification cases across 4 suites were established with **0 refutations, 0 unknowns, 0 errors, 0 timeouts**:
- **Leeky v2 `core_64` (`660/660`):** `mba-core-capabilities-v2` `253/448 (56.5%, 1.6842x)`, `mba-oses-inspired-v2` `78/190 (41.1%, 2.6833x)` (vs R76 `62/190 @ 5.5343x`), `mba-regression-v2` `22/22 (100%)`, uninspected `core/val` `65/124 (52.4%, 1.9125x)` (vs R76 `61/124 @ 2.5245x`).
- **Leeky v2 `typed_64` (`208/208`):** `mba-typed-boundaries-v2` `113/200 (56.5%, 54.7% fam-eq, 1.4402x)` (vs R76 `36/200 = 18.0% @ 2.0394x`), `mba-regression-v2` `8/8 (100%)`, uninspected `typed/val` `26/47 (55.3%, 1.3896x)` (vs R76 `10/47 = 21.3% @ 1.8531x`).
- **Cross-width portability (`typed_w32`, `208/208`, unseen width!):** `mba-typed-boundaries-v2` **`113/200 (56.5%, 54.7% fam-eq, 1.4299x)`** — exact match with 64-bit across all 12 families!
- **Leeky v1 held-out (`mba-balanced-v1`, `120/120`, aggregate-only):** `0` refutations, `8/8` controls, `112/112` (100%) strict, `53/112` exact, `1.7315x` (improved slightly vs Milestone-74 `1.7397x`).

## Objective (Round 83 — Leeky v2 Core Wave 3)
Audit of `src/greysynth/norm_poly.ml` + read-only `dev`-split forensics on `m82-v2-core64` uncovered **three high-leverage, 100% general core improvements** — with **ZERO `src/proof/rewrite_proof.ml` edits**:

**Strict anti-overfitting rule:** NEVER inspect any `"val"` case in `datasets/leeky_v2/adapted/` or any case in v1 `heldout_balanced64/`. Report `"val"` in aggregate only via `scripts/score_leeky_v2.py`.

---

## Scope & Implementation Spec

### 1. Unblock Abstracted `ring_polynomial_candidate` (Overflow-Only Trigger) & Widen `ring_not_bridge_candidate`
**Files:** `src/greysynth/norm_poly.ml`, `src/greysynth/normalization.ml`
**Targets:** `order-three-dual-readouts` (`0/18 @ 33.4x`), `correlated-divided-difference` (`0/8 @ 68.7x`), `oses-quadratic-transvection-readouts`, `oses-skew-cube-product-differences`

**Critical finding:** Line 475 of `src/greysynth/norm_poly.ml` currently gates Round 79's abstracted `ring_polynomial_candidate` behind `when not !c_egraph_extraction`. Because production configs run with `egraph_extraction = true`, Strategies A & B were **completely disabled** on all benchmark runs!
That gate was added because `direct` collapsed both "concrete expansion succeeded without cost reduction" and "concrete expansion raised `Ring_candidate_too_complex`" into `None`, causing `strategy_a`/`strategy_b` to emit a partial simplification on `nonlinear factor chain 34` when concrete expansion had NOT overflowed.

**Clean fix:**
- In `ring_polynomial_candidate`:
  - Return a 3-way result internally from `direct`:
    - `Expanded_better candidate` -> return `Some candidate`
    - `Expanded_no_gain` -> return `None` (do **NOT** run abstracted strategies if concrete expansion already finished cleanly!)
    - `Overflowed` (`Ring_candidate_too_complex`) -> run Strategies A & B regardless of `!c_egraph_extraction`!
  - Align the overflow fallback budget with `Rewrite_proof.ring_equal`'s checked limits: `max_operations:(max 180_000 max_operations)`, `max_monomials:(max 4096 max_monomials)`, `max_degree:(max 16 max_degree)` (checking `check_timeout ()` every 256 ops so runtime stays bounded!).
  - Keep `cost expression >= 16 && dag_size_bounded ~limit:4096 expression <= 4096`.
- In `ring_not_bridge_candidate`:
  - Widen the guard from `cost <= 4096, dag_size <= 1024` to `cost <= 16_384, dag_size <= 4096` (and match any guard in `normalization.ml` where `ring_not_bridge_candidate` is invoked).
  - Pass `~max_operations:180_000 ~max_monomials:4096 ~max_degree:16` into `ring_polynomial_candidate`, so if concrete expansion after `~x -> -1 - x` overflows, Strategies A & B fire automatically and `Rewrite_proof.ring_equal`'s matching `Ring_limit_exceeded` fallback verifies the ring edge in `< 5 ms`!
  - Verify `test/normalization_test.exe` (`nonlinear factor chain 34`) passes 100% cleanly with `egraph_extraction = true`!

---

### 2. Trailing-Zero-Bits Multiplication, Nilpotent Product Annihilation & XOR-Delta Recovery
**File:** `src/greysynth/norm_peepholes.ml`
**Targets:** `crossed-radix-phase-products` (`0/18 @ 24.1x`)

Add a conservative O(1)-bounded structural helper `low_zero_bits ?(depth = 6) expression` returning a sound lower bound `k ∈ [0, W]` on the number of guaranteed trailing zero bits of `expression` (width `W = E.sizeof expression`):
- `depth <= 0`: `0`
- `E.Cst v`: `let z = Bitvector.value_of v in if Z.equal z Z.zero then W else Z.trailing_zeros z`
- `E.Unary { f = E.Minus; x; _ }`: `low_zero_bits (depth - 1) x`
- `E.Binary { f = E.Mul; x; y; _ }`: `min W (low_zero_bits (depth - 1) x + low_zero_bits (depth - 1) y)`
- `E.Binary { f = E.Lsl; x; y = E.Cst amt; _ }`: `min W (low_zero_bits (depth - 1) x + bounded_count W amt)`
- `E.Binary { f = E.And; x; y; _ }`: `max (low_zero_bits (depth - 1) x) (low_zero_bits (depth - 1) y)`
- `E.Binary { f = (E.Plus | E.Or | E.Xor); x; y; _ }`: `min (low_zero_bits (depth - 1) x) (low_zero_bits (depth - 1) y)`
- `E.Binary { f = E.Minus; x; y; _ }`:
  - Special XOR-delta pattern: if `x = E.Binary { f = E.Xor; x = u; y = a; _ }` with `same a y` (or `same u y` with swapped `u`), return `max (min (low_zero_bits x) (low_zero_bits y)) (low_zero_bits (depth - 1) u)` (because `(u ^ a) - a` agrees with `a - a = 0` in the low `low_zero_bits u` bits!).
  - Symmetrically if `y = E.Binary { f = E.Xor; ... }` sharing `x`, return `max ... (low_zero_bits (depth - 1) u)`.
  - Otherwise: `min (low_zero_bits (depth - 1) x) (low_zero_bits (depth - 1) y)`.
- Otherwise: `0`.

Add three universal peepholes in `peepholes` (all verified by `Rewrite.accepts` via `abstract_pair` in `< 2 ms`!):
1. **Redundant low-slice in product (`lo_k(A) * Y -> A * Y`):**
   In `E.Binary { f = E.Mul; x; y; _ }` (either operand order):
   If `x` is `E.Unary { f = E.Uext ext; x = E.Unary { f = E.Restrict { lo = 0; hi }; x = base; _ }; _ }` with `E.sizeof base = W` (`k = hi + 1`, `ext = W - k`) AND `low_zero_bits y >= W - k`:
   `-> [ E.binary E.Mul base y ]`! (Strictly reduces cost by 2!)
2. **Nilpotent high-half product annihilation (`X * Y -> 0`):**
   In `E.Binary { f = E.Mul; x; y; _ }`:
   If `low_zero_bits x > 0 && low_zero_bits y > 0 && low_zero_bits x + low_zero_bits y >= W`:
   `-> [ zeros W ]`!
   **Also handle distributed difference-of-products `(A' * B') - (A * (B' - B) + B * (A' - A))`:** note that after peephole (1) and (3) rewrite the expression into `A' * B' - (A * (B' - B) + B * (A' - A))`, `ring_polynomial_candidate` expands it to `A * B + (A' - A) * (B' - B)` ONLY if factored — wait: expanded form is `A' * B' - A * B' + A * B - B * A' + A * B` (degree 2, 5 terms!). So add a clean 5-line **bilinear nilpotent product cancellation peephole** on `E.Binary { f = E.Minus; x = E.Binary { f = E.Mul; x = a'; y = b'; _ }; y = ... }` (or general additive sum containing `a' * b'` where `low_zero_bits (a' - a) + low_zero_bits (b' - b) >= W`):
   Specifically, when `a' = u ^ a` (or `a ^ u`) and `b' = v ^ b` (or `b ^ v`) with `low_zero_bits u + low_zero_bits v >= W`, recognize:
   `((u ^ a) * (v ^ b)) - ((a * ((v ^ b) - b)) + (b * ((u ^ a) - a)))` (with commuted `*`, `+`, `^`) `-> [ E.binary E.Mul a b ]`!
   (Verified universally by `Rewrite.accepts` via `abstract_pair`: `a, b, u_hi, v_hi` abstract cleanly and Bitwuzla proves `((2^32*u_hi ^ a) * (2^32*v_hi ^ b)) - (a * ((2^32*v_hi ^ b) - b) + b * ((2^32*u_hi ^ a) - a)) == a * b` in `< 2 ms`!)
3. **XOR-delta recovery (`u + (-2) * (u & a) -> (u ^ a) - a`):**
   In `E.Binary { f = E.Plus; x; y; _ }` (commuted `+`, `*`, `&`):
   Match `u + (c * (u2 & a))` where `c = -2` (mod `2^W`) and `same u u2`:
   `-> [ E.binary E.Minus (E.binary E.Xor u a) a ]`! (Also match `u - (2 * (u & a))`.) Strictly reduces cost from 7 to 5!

---

### 3. Parity-XOR Cleanup & Bit-0 `Uext` Pushdown
**File:** `src/greysynth/norm_peepholes.ml`
**Targets:** `oses-dependent-feedback-inverse` (`cc308eb8d4d13034_w64`), `dyadic-norm-carry` (`42b0b4b8d79c31a1_w64`)

1. **Parity-XOR peephole:**
   In `E.Binary { f = E.Minus; x; y; _ }`:
   Match `(2 * (uext(W - 1) (restrict(0, 0) a))) - b` or `(2 * (1 & a)) - b` (commuted `*`, `&`) when `same a b`:
   `-> [ E.binary E.Minus (integer W 1) (E.binary E.Xor a (integer W 1)) ]`!
   (Cost drops from 7 to 5; lets `((2*(x&1) - x) * y) - y` immediately ring-collapse to `-((x ^ 1) * y)`!)
2. **Unified O(1) `bit0` pushdown through `Uext` / `Sext` and even `Mul`:**
   In `lowk_restrict_pushdown`, when `hi = 0` (`width = 1`), ensure `0x1 & (uext(k) inner)` pushes `restrict(0, 0)` through `E.Uext` / `E.Sext` AND annihilates `E.Mul (Cst even, y)` to `0` using the same O(1) shared-operand congruence decomposition as `hi > 0`! (Verify `bit0_restrict_pushdown` handles `Uext`, `Sext`, and `Mul (Cst even, _)` cleanly — or simply remove the `if hi = 0` branch if `lowk_restrict_pushdown`'s general `hi >= 0` path already handles `width = 1` cleanly and faster!)

---

## Verification & Acceptance Gates
1. **ZERO changes to `src/proof/rewrite_proof.ml`!**
2. Add `test/round83_test.ml` testing all 3 groups (abstracted `ring_polynomial_candidate` + `ring_not_bridge_candidate` with `egraph_extraction = true`, `low_zero_bits` `lo_k(A)*Y -> A*Y` + nilpotent product + `u - 2*(u&a) -> (u^a)-a` + bilinear crossed-radix cancellation, and parity-XOR `2*(x&1)-x -> 1-(x^1)` + `1 & uext(even*y + z)`).
3. Full warning-clean `make test` MUST pass 100% (including `normalization_test.exe` `nonlinear factor chain 34`!).
4. **Smoke Regression Gate (`--workers 8`):**
   - Audit `datasets/hard_cases/regression_smoke` -> `/tmp/r83-smoke/out.jsonl`.
   - Must hold: `62/62` proved, `0` refutations, `0` timeouts, `62/62` strict, `>= 57/58` exact, `<= 0.805x`.
5. **Leeky v2 `core_64` Benchmark (`--workers 8`):**
   - Audit `datasets/leeky_v2/adapted/core_64` (`660` cases) -> `/tmp/r83-v2-core64/out.jsonl`.
   - Score with `python3 scripts/score_leeky_v2.py /tmp/r83-v2-core64/out.jsonl` -> `/tmp/r83-v2-core64-score.txt`.
   - Verify `660/660` proved, **`0` refutations**, major gains across `order-three-dual-readouts`, `crossed-radix-phase-products`, `correlated-divided-difference`, `dyadic-norm-carry`, `oses-dependent-feedback-inverse`, and aggregate-only `core/val`!
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage`.
