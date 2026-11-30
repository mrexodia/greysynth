# Round 106 Spec — Top-Down Entry Fast Paths (`correlated-divided-difference`, `crossed-radix-phase-products`) + Remaining Cyclic Exchange & High-Mask Commutativity

## Goal
Eliminate the remaining 5-second timeout walls on `correlated-divided-difference` (`1/8`, `53.3x`) and `crossed-radix-phase-products` (`6/18`, `10.6x`), and close the remaining `cyclic-controlled-exchange` (`3/8`, `1.42x`) and complement-commuted `oses-dyadic-quotient-products` residuals — with **ZERO `src/proof/rewrite_proof.ml` edits** and **100% general, width-polymorphic algebra**.

---

## Component 106A: Top-Down Zero-SMT `early_borrow_and_poly` (for `correlated-divided-difference`)
In `r105-v2-core64`, 6 of 7 remaining `"dev"` cases (`95974251`, `9806e1b1`, `09d4a44d`, `37103baf`, `65c0c8fc`, `9e34bcf4`, `init = 2,276–6,880`) all timed out at `5.24s–7.63s` because:
- `early-opaque-ring-polynomial` in `greysynth.ml:532` ONLY inspected the root `!best`, whereas these expressions have `Xor` / `And` / `Plus` at the root with `compound_borrow` (`(A ^ B) - 2*(A & (~B))`) at depth `1..4`!
- `compound_borrow_candidate` and `opaque_ring_polynomial_candidate` had cost caps below `6,880` (so `6,676–6,880`-node nested divided-difference trees were skipped).

**Fix (100% zero-SMT, ~20 lines):**
1. Add `early_borrow_and_poly` in `src/greysynth/greysynth.ml`: top-down descent (depth `<= 4` through `Xor | Plus | Minus | And | Or | Mul`) on nodes with `size_of_expr node >= 256`:
   - First try `compound_borrow_candidate` (raise its cost cap to `16_384`, and ensure `(~a) ^ b` vs `~(a ^ b)` and commuted `&` operands match between `A` and `A'`, certified via `linear_mba_mod2w` + `ring_mod2w`).
   - Immediately try `opaque_ring_polynomial_candidate` (raise its cost cap to `16_384`, keeping the `size >= 512` + non-constant `Mul` guard so `masked_payload_splicing` is untouched!).
   - Run `early_borrow_and_poly` **both at entry AND right after the fast `dag_bottom_up_simplify ~zero_smt:true` pass** (before slow SMT/OES/CHS passes burn 5s!).
2. **Expected result:** `95974251`, `9806e1b1`, `09d4a44d`, `37103baf`, `65c0c8fc`, `9e34bcf4` collapse from `2,276–6,880` → `23–26` in `< 0.5s` each (`correlated-divided-difference`: `1/8 -> ~7–8/8`, slashing OSES geomean dramatically!).

---

## Component 106B: Entry & Post-Zero-SMT Top-Down `early_low_zero` (for `crossed-radix-phase-products`)
In `r105-v2-core64`, all 10 remaining `"dev"` cases of `crossed-radix-phase-products` (`9bb55940`, `02d62080`, `54a2f25a`, `1ac43fb6`, `6ef49727`, `1a9ee799`, `3dac67fe`, `6cea2fa7`, `f2e5e675`, `f37b0bf4`) timed out at `4.95s–7.01s`.
- Notice `9bb55940444bda1b_w64` (`init = 167 -> 11`) ALREADY has the exact `((Q1 ^ A) * (Q2 ^ B)) - (lo32(B) * (Q1 - 2*(Q1 & A)) + lo32(A) * (Q2 - 2*(Q2 & B)))` form at depth `1` of its raw `OBF`!
- **Diagnose & fix why `early_low_zero` missed `9bb55940` and `02d62080` at entry:**
  1. Raise `early_low_zero` depth limit `2 -> 4`, descend through `Xor | Plus | Minus | And | Or | Mul`, and give `accepts_compositional` a sensible `~timeout:0.75` (instead of `0.25` which starved multi-edge `low_zero_mask_proof` replays!).
  2. Run `early_low_zero` **both at entry AND right after `dag_bottom_up_simplify ~zero_smt:true`** (so cases whose `Q1`/`Q2` selectors simplify during zero-SMT cleanup collapse BEFORE expensive SMT/OES/CHS passes!).
  3. Check why `low_zero_algebra_candidate` missed `9bb55940` (likely `4294967295 & expr` vs `expr & 4294967295` or `normalize_delta` matching `u - 2*(u & A)` vs `u - ((u & A) * 2)` or `top_product - first - second` orientation in `norm_peepholes.ml`), and fix that general matching gap!

---

## Component 106C: Remaining `cyclic-controlled-exchange` & High-Mask Commutativity
1. **Commuted `arithmetic_mux_candidate` + Single-Tail Holdout in `shannon_davio_linear_candidate` (`norm_linear.ml`):**
   - Match ALL commuted/reassociated orientations of `((M & A) - (B & M)) + B -> ((A ^ B) & M) ^ B` (fixing `91b08d0e4595e982_w64` `77 -> <= 35` and `e572462a8af064ff_w64` `145 -> <= 85`).
   - In `shannon_davio_linear_candidate`, if the full additive sum `t_1 + ... + t_m` is not pure-bitwise, try holding out one simple additive term `t_i` (`cost t_i <= 4`) and checking if the remaining sum is pure-bitwise (`B + t_i`, certified zero-SMT via `ring_mod2w` + `linear_mba_mod2w`)!
2. **Commuted `Mul` / `Or` / `And` Canonicalization in `high_mask_ideal_cancel_candidate` (`norm_nonlinear.ml`):**
   - Sort commutative `*`, `|`, `&` operands by `E.compare` alongside `(~a) - b -> ~(a + b)` (with zero-SMT `ring_mod2w` / `linear_mba_mod2w` bridges) so `((~x4 - x6) | x4) * ((x5 - x6) | (x1 * x3))` unifies with `((x5 - x6) | (x1 * x3)) * ((~(x4 + x6)) | x4)` in `7b5c7fdb9a2b1175_w64` (`116 -> <= 28`)!

---

## Mandatory Guardrails & Verification Plan
- **ZERO edits to `src/proof/rewrite_proof.ml`!**
- **100% general, width-polymorphic algebra** — no hardcoded constants, bitwidths, variable names, or benchmark patterns.
- **Fast dev loop (per `AGENTS.md`):**
  1. Add focused unit + width-polymorphic (`w16/w32/w64`) tests in `test/round106_test.ml`.
  2. Run `make test-fast` (~11s) + targeted `"dev"`-only self-checks on these 10 dev cases:
     - `correlated-divided-difference`: `95974251e66846fb_w64` (`1184 -> <= 26`), `9806e1b1b2a14efe_w64` (`1196 -> <= 24`), `09d4a44d2379bcdd_w64` (`3848 -> <= 24`), `37103baf9691c2b6_w64` (`3843 -> <= 26`).
     - `crossed-radix-phase-products`: `9bb55940444bda1b_w64` (`99 -> <= 11`), `02d62080d2b8c96a_w64` (`293 -> <= 11`), `1ac43fb67df11881_w64` (`315 -> <= 12`).
     - `cyclic-controlled-exchange`: `91b08d0e4595e982_w64` (`77 -> <= 35`), `e572462a8af064ff_w64` (`145 -> <= 85`).
     - `oses-dyadic-quotient-products`: `7b5c7fdb9a2b1175_w64` (`116 -> <= 28`).
  3. Run full `DUNE_CONFIG__JOBS=1 make test` (warning-clean).
  4. Run proof-first audits (`--workers 8 --proof-first --ground-truth-costs-only`):
     - `regression_smoke` (`/tmp/r106-smoke/out.jsonl`, expect `62/62` proved, `0` ref/U/E/T, `<= 0.785x`)
     - `datasets/leeky_v2/adapted/core_64` (`/tmp/r106-v2-core64/out.jsonl`, expect `660/660` proved, `0` ref/U/E/T, big jump in `correlated-divided-difference`, `crossed-radix-phase-products`, `cyclic-controlled-exchange`, `oses-dyadic-quotient-products`, and aggregate `core/val` — **NEVER inspect individual `"val"` cases!**).
  5. Update `docs/IMPLEMENTATION_RESULTS.md` and commit cleanly (leave pushing to me after review).
