# Neon Review 84 — Leeky v2 Core Wave 4 (DAG `partial_linear_sum` + O(1) Mask-Bridge Proofs for Crossed-Radix Algebra)

## Context & Round 83 Audit (`6bb80b0`, pushed to `origin/proof-coverage`)
- **Audit:** Zero `src/proof/rewrite_proof.ml` edits; warning-clean `make test` + `test/round83_test.ml`; new all-time `r83-smoke` record (`62/62` strict, `57/58` exact, **`0.8005x`**, `0` refutations).
- **Round 83 `core_64` gains (`660/660` proved, `0` refutations):**
  - `carry-coded-product-projections`: `15/21 -> 21/21 (100.0%, 0.629x)`!
  - `core/mba-core-capabilities-v2`: new record **`260/448 (58.0%, 51.9% fam-eq, 1.6730x)`** (`dyadic-norm-carry` `5.45x -> 4.63x`, `linear_overlap_accounting` `87.2%`, `masked_payload_splicing` `87.2%`).
  - Uninspected `core/val`: new record **`66/124 (53.2%, 1.8998x)`** (`124/124` strict).

## Forensic Diagnosis of the Two Biggest Remaining 0%-Exact Core Families (`dev` split only!)
1. **`order-three-dual-readouts` (`0/18 @ 37.2x`) — Missing bottom-up `partial_linear_sum_candidate`:**
   - Dev sample `9e34b2d6a1f1a3ee_w64` contains inner subsums mixing a nonlinear product with a 2-variable linear MBA:
     - `((x4 * x5) + (x6 + x7)) - (x6 & x7)` (`== (x4 * x5) + (x6 | x7)`)
     - `(((x0 * x1) + (-2) * (x2 & x3)) + (x2 + x3))` (`== (x0 * x1) + (x2 ^ x3)`)
     - `(((x4 * x5) + x6) - (~ x7)) - (x6 & x7)` (`== 1 + (x4 * x5) + (x6 | x7)`)
   - `partial_linear_sum_candidate` (`src/greysynth/norm_nonlinear.ml`) ALREADY solves all three with **zero SMT** (`ring_equalities` + `linear_mba_equalities`), but it was **never called inside `dag_bottom_up_simplify`**!
   - Verified directly via symbolic replay on `9e34b2d6a1f1a3ee_w64`: once `partial_linear_sum_candidate` cleans those inner subsums bottom-up, `ring_not_bridge_candidate` collapses the entire expression in **7,007 ops, max_deg 16, max_monomials 1,140 -> 8 monomials** (exact GT after factoring)!
2. **`crossed-radix-phase-products` (`0/18 @ 24.2x`) — Un-decomposed single-edge SMT timeout on `low_zero_product` & `bilinear_nilpotent`:**
   - Round 83's `xor_delta` ALREADY reduced `9bb55940444bda1b_w64` (`113 -> 99`) to:
     `((U ^ A) * (B ^ V)) - (lo32(B) * ((U ^ A) - A) + lo32(A) * ((B ^ V) - B))`
     where `U = 2^32 * H1` and `V = 2^32 * H2`.
   - `low_zero_product` proposed `B * ((U ^ A) - A)`, but as a single direct SMT edge `(lo32(B) * Y, B * Y)`, `Rewrite_proof.abstract_pair` abstracted the shared `Y` to a single unconstrained 64-bit variable `$p0` -> making the abstract query `lo32($p1) * $p0 == $p1 * $p0` **SAT**, and concrete Bitwuzla timed out in `0.15s` on the 64-bit product inside `H1`!
   - Decomposing the proof with a 2-step O(1) **mask-bridge** (`Y == mask & Y` + `lo_k(B) * (mask & Y) == B * (mask & Y)`) makes EVERY SMT edge abstract cleanly in `< 1 ms` regardless of AST size, with **ZERO `src/proof/rewrite_proof.ml` edits**!

**Strict anti-overfitting rule:** NEVER inspect any `"val"` case in `datasets/leeky_v2/adapted/` or any case in v1 `heldout_balanced64/`. Report `"val"` in aggregate only via `scripts/score_leeky_v2.py`.

---

## Scope & Implementation Spec (**ZERO `src/proof/rewrite_proof.ml` edits!**)

### 1. Wire `partial_linear_sum_candidate` into `dag_bottom_up_simplify` + Align `dag-ring-mod2w` Limits
**File:** `src/greysynth/normalization.ml`
- In `dag_bottom_up_simplify`, add a bounded counter `partial_linear_calls = ref 0` (cap `64`).
- Right **BEFORE** `ring_not_bridge_candidate` and `ring_polynomial_candidate` (so cleaned subsums feed directly into ring collapse!):
  When `!result` matches `E.Binary { f = (E.Plus | E.Minus); _ }` with `cost !result >= 5 && cost !result <= 256 && !partial_linear_calls < 64`:
  Call `partial_linear_sum_candidate cost !result`. If `Some (candidate, ring_equalities, linear_mba_equalities)`:
  `incr partial_linear_calls`; if `Rewrite.accepts_compositional ~pass:"dag-partial-linear-sum" ~equalities:[] ~ring_equalities ~linear_mba_equalities !result candidate` then `result := candidate`.
  (Note: pure decidable `ring_equalities` + `linear_mba_equalities`, ZERO SMT overhead!)
- Also update `dag-ring-mod2w` (`normalization.ml` ~line 481) when `cost !result >= 256` to use `~max_operations:180_000 ~max_monomials:4096 ~max_degree:16` (aligned with `ring_not_bridge_candidate` and `Rewrite_proof.ring_equal`), and after `ring_not_bridge_candidate` or `dag-ring-mod2w` produces a small polynomial (`cost !result <= 96`), let `factor_group_candidate` run in the existing pass so 8-monomial sums factor back cleanly into `(a - b) * (c - d)`!

### 2. O(1) Compositional Mask-Bridge Proof Decomposition (`low_zero_algebra_candidate`)
**Files:** `src/greysynth/norm_peepholes.ml`, `src/greysynth/norm_probes.ml`, `src/greysynth/normalization.ml`

Add `low_zero_algebra_candidate cost expression` returning `(E.t * (E.t * E.t) list * (E.t * E.t) list) option` (`candidate, smt_equalities, ring_equalities`):

1. **Helper `top_mask width k`:**
   Returns `constant width (Z.logand (Z.shift_left (Z.pred (Z.shift_left Z.one (width - k))) k) (Z.pred (Z.shift_left Z.one width)))` (bits `k .. width - 1` = `1`, bits `0 .. k - 1` = `0`).
2. **Helper `low_zero_mask_proof ?(depth = 6) node k`:**
   For `1 <= k < width`, returns `Some (smt_edges)` where every edge is an O(1) shared-operand SMT obligation proving `node == (top_mask width k) & node` (by congruence closure):
   - Let `mask = top_mask width k` and `masked e = E.binary E.And mask e`.
   - `depth <= 0`: `None`.
   - `E.Cst v`: if `low_zero_bits node >= k` then `Some [ node, masked node ]` else `None`.
   - `E.Binary { f = E.Mul; x = E.Cst c; y = _; _ }` / swapped: if `low_zero_bits (E.Cst c) >= k` then `Some [ node, masked node ]` (the non-constant factor is shared on both sides -> `abstract_pair` abstracts it -> `< 0.5 ms`!).
   - `E.Binary { f = E.Lsl; x = _; y = E.Cst amt; _ }`: if `bounded_count width amt >= k` then `Some [ node, masked node ]` (`x` shared -> `< 0.5 ms`!).
   - `E.Unary { f = E.Minus; x; _ }`: recurse `low_zero_mask_proof x k`; emit `edges @ [ E.unary E.Minus (masked x), masked (E.unary E.Minus (masked x)) ]`.
   - `E.Binary { f = E.Minus; x; y; _ }` with XOR-delta pattern (`x = u ^ a` with `same a y`, or commuted `^`, or `y = u ^ a` with `same a x`) where `low_zero_bits u >= k`:
     Recurse `Option.map (fun u_edges -> ...)` on `low_zero_mask_proof u k`.
     Let `u_m = masked u`, `delta_m = (if left_xor then E.binary E.Minus (E.binary E.Xor u_m a) a else E.binary E.Minus a (E.binary E.Xor u_m a))` (matching exact operand order of `node`'s `Xor` so congruence closure bridges `u == u_m` -> `node == delta_m`!).
     Emit `u_edges @ [ delta_m, masked delta_m ]`!
     (`u` and `a` are BOTH shared verbatim on both sides of `(delta_m, masked delta_m)` -> `abstract_pair` abstracts both to fresh variables `$v0, $v1` -> Bitwuzla proves `(((mask & $v0) ^ $v1) - $v1) == mask & (((mask & $v0) ^ $v1) - $v1)` in **`< 0.5 ms`**!)
   - `E.Binary { f = (E.Plus | E.Minus | E.Xor | E.Or as op); x; y; _ }` when both `low_zero_bits x >= k` and `low_zero_bits y >= k`:
     Recurse on `x` and `y`; emit `ex @ ey @ [ E.binary op (masked x) (masked y), masked (E.binary op (masked x) (masked y)) ]`.
   - `E.Binary { f = E.And; x; y; _ }`: if `low_zero_bits x >= k` recurse on `x` and emit `ex @ [ E.binary E.And (masked x) y, masked (E.binary E.And (masked x) y) ]` (and symmetrically for `y`).
   - Otherwise: `None`.

3. **Three compositional rules in `low_zero_algebra_candidate cost expression`:**
   - **Rule A — Redundant low-slice in product (`lo_k(base) * other -> base * other`):**
     Match `E.Binary { f = E.Mul; x; y; _ }` (both orders) where `x = E.Unary { f = E.Uext ext; x = E.Unary { f = E.Restrict { lo = 0; hi }; x = base; _ }; _ }`, `E.sizeof base = width`, `ext = width - hi - 1`, `m = ext >= 1`, `low_zero_bits other >= m`:
     On `low_zero_mask_proof other m = Some mask_edges`:
     Let `other_m = E.binary E.And (top_mask width m) other`.
     Emit `candidate = E.binary E.Mul base other`,
     `smt_equalities = mask_edges @ [ E.binary E.Mul x other_m, E.binary E.Mul base other_m ]` (or swapped order matching `expression`),
     `ring_equalities = []`!
     (Congruence closure bridges `other == other_m` -> `x * other == x * other_m == base * other_m == base * other` in `< 1 ms`!)
   - **Rule B — Nilpotent product (`x * y -> 0` when `kx > 0, ky > 0, kx + ky >= width`):**
     On `low_zero_mask_proof x kx = Some ex` and `low_zero_mask_proof y ky = Some ey`:
     Let `xm = E.binary E.And (top_mask width kx) x`, `ym = E.binary E.And (top_mask width ky) y`,
     `zero_bridge = E.binary E.Mul (zeros width) (E.binary E.Plus x y)`.
     Emit `candidate = zeros width`,
     `smt_equalities = ex @ ey @ [ E.binary E.Mul xm ym, zero_bridge ]`,
     `ring_equalities = [ zero_bridge, zeros width ]`!
   - **Rule C — Bilinear nilpotent crossed-radix cancellation (`(u^a)*(v^b) - (a*((v^b)-b) + b*((u^a)-a)) -> a * b`):**
     Match `E.Binary { f = E.Minus; x = E.Binary { f = E.Mul; x = a_prime; y = b_prime; _ }; y = E.Binary { f = E.Plus; x = first; y = second; _ }; _ }` (reusing the commuted `xor_parts` + `correction` matcher from Round 83, where `a_prime = u ^ a` or `a ^ u`, `b_prime = v ^ b` or `b ^ v`, `ku = low_zero_bits u > 0`, `kv = low_zero_bits v > 0`, `ku + kv >= width`):
     Let `da = E.binary E.Minus a_prime a`, `db = E.binary E.Minus b_prime b`, `ab = E.binary E.Mul a b`.
     On `low_zero_mask_proof da ku = Some ea` and `low_zero_mask_proof db kv = Some eb`:
     Let `da_m = E.binary E.And (top_mask width ku) da`, `db_m = E.binary E.And (top_mask width kv) db`,
     `zero_bridge = E.binary E.Mul (zeros width) (E.binary E.Plus da db)`.
     Emit:
     - `candidate = ab`
     - `smt_equalities = ea @ eb @ [ E.binary E.Mul da_m db_m, zero_bridge ]`
     - `ring_equalities = [ (expression, E.binary E.Plus ab (E.binary E.Mul da db)); (zero_bridge, zeros width); (E.binary E.Plus ab (zeros width), ab) ]`!
     (Note: EVERY SMT edge abstracts cleanly via `abstract_pair` in `< 1 ms`, and `ring_equal` proves the 3 tiny ring edges in `< 0.1 ms`!)

4. **Wiring (`norm_probes.ml` & `normalization.ml`):**
   - Wire `low_zero_algebra_candidate` into `local_candidates` (`norm_probes.ml`, `pass = "low-zero-algebra"`) AND `dag_bottom_up_simplify` (`normalization.ml`, right after `dag-peephole` — or before `dag-ring-mod2w` — under `match !result with E.Binary { f = (E.Mul | E.Minus); _ } when cost !result <= 2048`, verified by `try_smt (fun () -> Rewrite.accepts_compositional ~timeout:0.2 ~pass:"dag-low-zero-algebra" ~equalities:smt_equalities ~ring_equalities !result candidate)`!).
   - Also keep `xor_delta` running BEFORE `low_zero_algebra_candidate` in `dag_bottom_up_simplify` (e.g. run `dag-peephole` BEFORE `dag-low-zero-algebra`, or run `dag-low-zero-algebra` right after `dag-peephole` so `U + (-2)*(U & A) -> (U ^ A) - A` feeds directly into `low_zero_algebra_candidate` in the same bottom-up pass!).

---

## Verification & Acceptance Gates
1. **ZERO changes to `src/proof/rewrite_proof.ml`!**
2. Add `test/round84_test.ml` testing:
   - Bottom-up `partial_linear_sum` + `ring_not_bridge` collapsing an `order-three-dual-readouts`-style polynomial with nested `((x4*x5)+(x6+x7))-(x6&x7)` and `((x0*x1)+(-2)*(x2&x3))+(x2+x3)` (with independent certificate replay!),
   - Compositional `low_zero_algebra_candidate` proving deep `lo32(B) * (((2^32 * H1) ^ A) - A) == B * (((2^32 * H1) ^ A) - A)` and full crossed-radix `((2^32*H1 ^ A) * (B ^ 2^32*H2)) - (lo32(B)*((2^32*H1 ^ A)-A) + lo32(A)*((B ^ 2^32*H2)-B)) == A * B` where `H1, H2` contain nontrivial 64-bit multiplications (proving in `< 50 ms` with independent certificate replay!).
3. Full warning-clean `make test` MUST pass 100% (including `normalization_test.exe`!).
4. **Smoke Regression Gate (`--workers 8`):**
   - Audit `datasets/hard_cases/regression_smoke` -> `/tmp/r84-smoke/out.jsonl`.
   - Must hold: `62/62` proved, `0` refutations, `0` timeouts, `62/62` strict, `>= 57/58` exact, `<= 0.805x`.
5. **Leeky v2 `core_64` Benchmark (`--workers 8`):**
   - Audit `datasets/leeky_v2/adapted/core_64` (`660` cases) -> `/tmp/r84-v2-core64/out.jsonl`.
   - Score with `python3 scripts/score_leeky_v2.py /tmp/r84-v2-core64/out.jsonl` -> `/tmp/r84-v2-core64-score.txt`.
   - Verify `660/660` proved, **`0` refutations**, huge jumps on `order-three-dual-readouts`, `crossed-radix-phase-products`, and aggregate-only `core/val`!
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly on `proof-coverage`.
