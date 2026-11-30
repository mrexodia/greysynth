# Round 111 Review & Specification — Eliminate Inconclusive SMT Bottleneck (`order-three-dual-readouts` `w64/w32/w16`), Universal Bilinear Linearization & Cyclic Exchange

## Baseline (`de9f98e` — Milestone-109 Verified & Pushed)
- `core_64`: capabilities `393/448` (`87.7%`, peaked `400/448`), OSES `131/190` (`68.9%`, peaked `138/190`), uninspected `val` `101/124` (`81.5%`).
- Unseen `core_32`: capabilities `387/448` (`86.4%`, **`order-three-dual-readouts = 0/18`**, 18/18 timed out at `5.61s`!), OSES `142/190` (`74.7%`), `val` `104/125` (`83.2%`).
- Unseen `core_16`: capabilities `387/448` (`86.4%`, **`order-three-dual-readouts = 0/18`**, 18/18 timed out at `5.45s`!), OSES `141/190` (`74.2%`), `val` `92/111` (`82.9%`).
- `typed_64 / 32 / 16`: `91.0% / 94.5% / 94.5%`.
- `mba-balanced-v1` (held-out v1, agg-only): `68/112` (`60.7%`, `1.526x`, `8/8` controls).
- `regression_smoke`: `62/62` (`0.7797x`).

## Engineering Guardrails
- **ZERO edits to `src/proof/rewrite_proof.ml`!**
- **100% general, width-polymorphic algebra** (zero hardcoded widths, constants, or variable names).
- **Per `AGENTS.md` ("Slowness is a bug"):** Profile and verify EVERY component (`111A`, `111B`, `111C`) on the fast targeted `"dev"` self-check FIRST before running full audits (`--workers 8 --proof-first --ground-truth-costs-only`). Never inspect individual `"val"` cases!

## Components

### Component 111A — Eliminate 4-Second Inconclusive SMT Waste & Cross-Width Timeout Bottleneck (`src/greysynth/greysynth.ml`, `src/greysynth/normalization.ml`, `src/greysynth/norm_poly.ml`)
- **Exact root cause (verified on `core_64` dev case `24949dcef27c42a2_w64` at `w=64` and synthetic width-resized `w=32` & `w=16`):**
  - `order-three-dual-readouts` proves with **ZERO SMT** (`112/112` certificate steps on `012a1142` are purely `ring_mod2w` + `linear_mba_mod2w`!).
  - Yet `24949dce` burns **`4.42s`** at `w=64` (barely passing solo, failing under 8 workers!) and **`5.38s` / `5.46s` (TIMEOUT!)** at synthetic `w=32` / `w=16`, with **`4` inconclusive SMT calls** consuming ~4.0 seconds out of the 5.0s budget!
  - In Milestone-109, this exact bottleneck caused **`18/18` timeouts on unseen `core_32` and `18/18` timeouts on unseen `core_16`** (`0/18` exact!) and `6/18` timeouts on `core_64`, plus `±7`-case jitter across other `core_64` families!
- **Diagnose & fix:**
  1. **Instrument/profile `24949dcef27c42a2_w64` (at `w=64` and synthetic `w=32`)** to confirm which exact pass(es) emit the `4` inconclusive SMT calls (`~4.0s`)!
  2. **Respect `zero_smt` & cumulative `smt_budget` + `total_timeout`:**
     - In `dag_bottom_up_simplify` (`src/greysynth/normalization.ml`), wrap SMT-using passes (`dag-low-zero-ideal`, `dag-low-zero-algebra`, `dag-limb-product`) in `try_smt` when `equalities <> []`, and clamp `dag-low-zero-algebra` timeout from `2.0s` to `0.4s`!
     - In `greysynth.ml:771-788` (Pass 2 of `dag_bottom_up_simplify`), share ONE cumulative `smt_budget` across the 4 rounds (instead of resetting `~smt_budget:1.0` on every round = `4.0s`!) and clamp `local_deadline` to the remaining `total_timeout`!
     - Add an O(1) structural zero-SMT fast path for `(a & b) + (a | b) -> a + B`, `(a & b) + (a ^ b) -> a | b`, `(a | b) - (a & b) -> a ^ b` (proved in 0.05ms by `linear_mba_mod2w`) BEFORE `dag-shannon-davio` in `dag_bottom_up_simplify` so 40+ simple Boolean sums don't pay full Shannon-Davio overhead on every DAG node!
  3. **Fix `95974251e66846fb_w64` (`correlated-divided-difference` regression `r107=26 (0 inconclusive) -> m109=1186 (19 inconclusive)`):**
     - Diagnose which R108 change triggered those `19` inconclusive queries on `95974251` and restore `95974251 -> 26` (`0` inconclusive)!
- **Target verification (MANDATORY before full audit):**
  - `24949dcef27c42a2_w64` MUST simplify `1620 -> 20` in **`< 1.0s`** at `w=64` AND at synthetic `w=32` AND synthetic `w=16` (`0` inconclusive SMT timeouts!).
  - `95974251e66846fb_w64` MUST simplify to **`26`** (`<= 1.5s`).

### Component 111B — Universal Ring-Quotient Bilinear Linearization (`src/greysynth/norm_peepholes.ml`, targets `crossed-radix-phase-products` `5–7/18 -> ~16-18/18` across ALL widths!)
- **Root cause (`02d62080d2b8c96a_w64` `523 -> 293` vs GT `11`):**
  `((A ^ Q1) * (B ^ Q2)) - (((-2*B + (B ^ Q2)) * A) + (((Q1 ^ A) * x0) * x1))` where `Q1, Q2` both have `>= w/2` low-zero bits (`ku + kv >= w`), so `bilinear ()`'s rigid `top - (term_a + term_b)` pattern misses `norm_poly`'s regrouped correction!
- **General width-polymorphic theorem:** Whenever `ap = a ^ u`, `bp = b ^ v`, `ku = low_zero_bits u >= 1`, `kv = low_zero_bits v >= 1`, `ku + kv >= width`, letting `da = ap - a` and `db = bp - b`:
  ```
  ap * bp  ==  (a * bp + b * ap) - (a * b)    (since da * db == 0 mod 2^w)
  ```
- **Implementation:** Inside `low_zero_algebra_candidate_extended` (fallback when `bilinear ()` returns `None`, gated on finding an explicit `(a ^ u) * (b ^ v)` product inside a `Plus`/`Minus` tree with `ku + kv >= width`):
  1. Substitute `ap * bp -> (a * bp + b * ap) - (a * b)` in `expression`.
  2. Canonicalize commutative `And`/`Or`/`Xor` subterms (recording `linear_mba_equalities` bridges `(x5 | x4, x4 | x5)`, `(Q1 ^ A, A ^ Q1)`).
  3. Run `ring_polynomial_candidate` on the canonicalized expression; if `cost candidate < cost expression`:
     - Prove via `equalities = ea @ eb @ [da_m * db_m, zero_bridge]` (1ms abstract SMT via `low_zero_mask_proof`), `linear_mba_equalities`, and `ring_equalities = [ap * bp, linearized + da * db; zero_bridge, 0; linearized + 0, linearized; canonical_substituted, candidate]`.
- **Target verification (MANDATORY before full audit):** `02d62080d2b8c96a_w64` MUST drop `523 -> 11` (exact GT!) and `6cea2fa7389b3517_w64` MUST drop `1464 -> 12` (exact GT!)!

### Component 111C — Commuted Arithmetic-Mux & Single-Tail Shannon/Davio Holdout (`src/greysynth/norm_linear.ml`, targets `cyclic-controlled-exchange` `3/8 -> ~7-8/8` across ALL widths!)
1. `arithmetic_mux_candidate`: handle all 4 operand orders of `&` in `((M & A) - (B & M)) + B` and `B + ((M & A) - (B & M))` -> `((A ^ B) & M) ^ B` (0ms `linear_mba_mod2w`).
2. `shannon_davio_linear_candidate`: when `cost <= 256` and the full sum fails to simplify, try holding out ONE small additive term `t_i` (`cost t_i <= 4`, e.g., `+ x5`, `+ x2`) and simplifying the remaining sum via `shannon_davio_linear_candidate` + `ring_equalities` for regrouping!
- **Target verification (MANDATORY before full audit):** `91b08d0e4595e982_w64` MUST drop `143 -> 35` (exact GT!) and `e572462a8af064ff_w64` MUST drop `257 -> 85` (exact GT!)!

## Required Verification Protocol
1. Add width-polymorphic (`w16`, `w32`, `w64`) unit + replay tests in `test/round111_test.ml` covering `111A`, `111B`, `111C`, and register in `test/dune` and `Makefile` (`test-fast`).
2. **Fast inner loop FIRST (`< 25s`):** Run `make test-fast`, `test/normalization_test.exe`, AND the targeted `"dev"`-only self-check verifying ALL 6 mandatory targets:
   - `24949dcef27c42a2_w64` (`w=64` + synthetic `w=32`/`w=16`): `< 1.0s`, exact `20`!
   - `95974251e66846fb_w64`: exact `26`!
   - `02d62080d2b8c96a_w64` -> `11` & `6cea2fa7389b3517_w64` -> `12`!
   - `91b08d0e4595e982_w64` -> `35` & `e572462a8af064ff_w64` -> `85`!
   - Plus 4 sanity cases (`dyadic-norm-carry`, `threshold-xor-product-triangles`, `oses-dyadic-quotient-products`, `oses-skew-cube`).
3. **Full Audit (`--workers 8 --proof-first --ground-truth-costs-only`, sequential!):**
   - `r111-smoke` (`regression_smoke`, verify `<= 0.780x`)
   - `r111-v2-core64` (`core_64` — target `>= 410/448 (~91.5%+)` capabilities, `>= 138/190` OSES, wall time `<= 300s`!)
   - `r111-v2-core32` (unseen `core_32` — target `order-three-dual-readouts` jumping from `0/18` to `~16-18/18` and capabilities `>= 405/448 (~90.5%+)`!)
4. Run `DUNE_CONFIG__JOBS=1 make test`, update `docs/IMPLEMENTATION_RESULTS.md`, clean temp dirs, and commit Round 111!
