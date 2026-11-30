# Round 112 Review & Specification — Kill 4s Inconclusive-SMT Bottleneck (`order-three-dual-readouts` `w64/w32/w16`), Universal Bilinear Linearization & Cyclic Exchange

## Baseline (`12094fc` — Round 111 Verified & Pushed)
- `core_64`: capabilities `396/448` (`88.4%`, `1.1006x`), OSES **`138/190` (`72.6%`, `fam-eq = 69.9%`, `1.4875x`)**, `val` `101/124` (`81.5%`), wall `331.7s`.
- Unseen `core_32`: capabilities **`390/448` (`87.1%`, `order-three-dual-readouts = 0/18`!)**, OSES **`148/190` (`77.9%`, `1.3583x`)**, `val` **`109/125` (`87.2%`, `1.1749x`)**, wall `284.5s`.
- `regression_smoke`: **`62/62` (`0.7797x`, `20.3s`)**.

## Engineering Guardrails
- **ZERO edits to `src/proof/rewrite_proof.ml`!**
- **100% general, width-polymorphic algebra.**
- **MANDATORY GATE (do NOT skip any of the 3 components!):** Do NOT run the full `r112-v2-core64` audit until ALL THREE targeted dev gates below PASS on `make test-fast` + `test/normalization_test.exe` + `test/round50_test.exe`!

## Components

### Component 112A — Diagnose & Eliminate the 4 Inconclusive SMT Calls on `order-three-dual-readouts` (`w64` `4.31s -> < 1.5s`, synthetic `w32`/`w16` `5.30s TIMEOUT -> < 1.5s`!)
- **Observed on clean `12094fc` binary (idle CPU) on `core_64` dev case `24949dcef27c42a2_w64`:**
  - `w=64`: `1620 -> 20` in `4.31s`, `inconclusive = 4`
  - Synthetic `w=32` (`obf_expr` with `<64>` → `<32>`): `1620 -> 976` TIMEOUT in `5.30s`, `inconclusive = 4`
  - Yet `order-three-dual-readouts` proves with **0 SMT** (`112/112` steps are `ring_mod2w` + `linear_mba_mod2w`)!
- **Step 1 (Profile first per `AGENTS.md`!):** Temporarily log every `inconclusive` rewrite pass name + elapsed time in `Rewrite.accepts` / `Rewrite.accepts_compositional` while running `greysynth_cli` on `24949dce` (`w=64` and synthetic `w=32`). This immediately identifies the EXACT pass(es) emitting those 4 inconclusive ~1s SMT calls!
- **Step 2 (Surgical fix — without breaking `nonlinear factor chain 34` or `target_1016`!):**
  - Fix the exact culprit pass(es) (e.g., skipping SMT or lowering timeout when `zero_smt = true` on `dag-low-zero-ideal` / `dag-low-zero-algebra` / `dag-limb-product`, sharing cumulative `smt_budget` across `greysynth.ml:776-788`, clamping `local_deadline` to remaining `total_timeout`, or gating the specific pass that emitted those 4 inconclusive calls on large pure-ring/bitwise expressions — **keeping `dag-shannon-davio` enabled during `zero_smt = true`** so `normalization_test` passes 100%!).
- **MANDATORY GATE 112A:**
  - `24949dcef27c42a2_w64` at `w=64`: `1620 -> 20` in **`< 1.5s`** (`inconclusive = 0` or `<= 1`)!
  - Synthetic `w=32` of `24949dce`: `1620 -> 20` in **`< 1.5s`**!
  - Synthetic `w=16` of `24949dce`: `1620 -> 20` in **`< 1.5s`**!
  - `test/normalization_test.exe` + `test/round50_test.exe` PASS!

### Component 112B — Universal Ring-Quotient Bilinear Linearization (`src/greysynth/norm_peepholes.ml`, targets `crossed-radix-phase-products` `6/18 -> ~16-18/18` across ALL widths!)
- **Root cause (`02d62080d2b8c96a_w64`, `523 -> 293` vs GT `11`):**
  `((A ^ Q1) * (B ^ Q2)) - (((-2*B + (B ^ Q2)) * A) + (((Q1 ^ A) * x0) * x1))` where `Q1, Q2` both have `>= w/2` low-zero bits (`ku + kv >= w`).
- **General theorem (width-polymorphic):** Whenever `ap = a ^ u`, `bp = b ^ v`, `ku = low_zero_bits u >= 1`, `kv = low_zero_bits v >= 1`, `ku + kv >= width`, letting `da = ap - a` and `db = bp - b`, we have `da * db == 0 (mod 2^w)`, hence:
  ```
  ap * bp  ==  (a * bp + b * ap) - (a * b)
  ```
- **Implementation:** Inside `low_zero_algebra_candidate_extended` (fallback when `bilinear ()` returns `None`, gated on finding an explicit `(a ^ u) * (b ^ v)` product inside a `Plus`/`Minus` tree with `ku + kv >= width`):
  1. Replace `ap * bp` with `linearized = (a * bp + b * ap) - (a * b)`.
  2. Canonicalize commutative `And`/`Or`/`Xor` subterms (recording `linear_mba_equalities` bridges `(x5 | x4, x4 | x5)`, `(Q1 ^ A, A ^ Q1)`).
  3. Run `ring_polynomial_candidate` on the canonicalized expression; if `cost candidate < cost expression`:
     - Prove via `equalities = ea @ eb @ [da_m * db_m, zero_bridge]` (1ms abstract SMT via `low_zero_mask_proof`), `linear_mba_equalities`, and `ring_equalities = [ap * bp, linearized + da * db; zero_bridge, 0; linearized + 0, linearized; canonical_substituted, candidate]`.
- **Note:** Extend `low_zero_algebra_candidate`'s return tuple (or add a companion `low_zero_linearized_candidate`) so `linear_mba_equalities` are passed to `Rewrite.accepts_compositional`!
- **MANDATORY GATE 112B:**
  - `02d62080d2b8c96a_w64`: `523 -> 11` (exact GT!)
  - `6cea2fa7389b3517_w64`: `1464 -> 12` (exact GT!)

### Component 112C — Commuted Arithmetic-Mux & Single-Tail Shannon/Davio Holdout (`src/greysynth/norm_linear.ml`, targets `cyclic-controlled-exchange` `3/8 -> ~7-8/8` across ALL widths!)
1. `arithmetic_mux_candidate`: handle all 4 operand orders of `&` in `((M & A) - (B & M)) + B` and `B + ((M & A) - (B & M))` -> `((A ^ B) & M) ^ B` (0ms `linear_mba_mod2w`).
2. `shannon_davio_linear_candidate`: when `cost <= 256` and the full sum fails to simplify, try holding out ONE small additive term `t_i` (`cost t_i <= 4`, e.g., `+ x5`, `+ x2`) and simplifying the remaining sum via `shannon_davio_linear_candidate` + `ring_equalities` for regrouping!
- **MANDATORY GATE 112C:**
  - `91b08d0e4595e982_w64`: `143 -> 35` (exact GT!)
  - `e572462a8af064ff_w64`: `257 -> 85` (exact GT!)

## Required Verification Protocol
1. Add width-polymorphic (`w16`, `w32`, `w64`) unit + replay tests in `test/round112_test.ml` covering `112A`, `112B`, `112C`, and register in `test/dune` and `Makefile` (`test-fast`).
2. Pass ALL 3 mandatory dev gates (`112A`, `112B`, `112C`) + `make test-fast` + `test/normalization_test.exe` + `test/round50_test.exe` FIRST!
3. Run sequential `--workers 8 --proof-first --ground-truth-costs-only` audits on `r112-smoke`, `r112-v2-core64`, and unseen `r112-v2-core32` (aggregate-only for `val`!). Confirm `100%` proved (`0` ref / `0` U/E/T), `core_64` capabilities `>= 408/448 (~91%+)`, unseen `core_32` capabilities `>= 405/448 (~90.5%+)` with `order-three-dual-readouts >= 15/18`, and `regression_smoke <= 0.780x`!
4. Run `DUNE_CONFIG__JOBS=1 make test`, update `docs/IMPLEMENTATION_RESULTS.md`, clean temp dirs, and commit Round 112!
