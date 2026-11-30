# Round 113 Review & Specification — `dag_bottom_up_simplify` Architectural Speedup (Memoized Cost, Duplicate-Work Removal, `can_smt` Pre-Gating & Operator Dispatch)

## Motivation (Per `AGENTS.md`: *"Slowness is a bug"*)
Round 112 profiling of `24949dcef27c42a2_w64` (`order-three-dual-readouts`, `1620 -> 20`) showed:
- `early zero-SMT DAG`: `1.57–1.73s`
- `main DAG portfolio`: `2.08–2.39s`
- Total: `4.1–4.6s` at `w64` (`5.3s` TIMEOUT at `w32`/`w16`, causing **`0/18` exact on unseen `core_32` and `core_16`**!)

Direct code audit of `src/greysynth/normalization.ml` (`dag_bottom_up_simplify`) and `src/utils/utils.ml` (`cost_of_expr`) revealed **six huge, 100% semantics-preserving waste bugs** causing that ~4-second slowdown:

1. **O(N) fresh-hashtable `size_of_expr` called ~40 times per DAG node (`src/utils/utils.ml:232`, `normalization.ml`):**
   Every call to `cost !result` allocates a new 128-bucket `Sexpr.BvTbl` and walks the entire DAG of `!result` from scratch (~100,000+ hashtable allocations & full walks per expression!).
   - **Fix:** Inside `dag_bottom_up_simplify`, maintain ONE persistent `cost_memo : int Nodes.t` table computing `cost node` in **O(1)** from its children's cached costs (using `Utils.unary_cost`, `Utils.binary_cost`, `Utils.conditional_cost` for `!Utils.cost_model` — expose helpers in `src/utils/utils.ml` if needed, exact bit-for-bit identical values to `Utils.size_of_expr`!).
2. **Duplicate `linear_candidates` call on 95% of DAG nodes (`normalization.ml:407-426`):**
   When `not (expression_cost <= 512 && contains_probe_shell !result)`, line 411 calls `linear_candidates ~max_atoms cost !result`, and when `List.find_opt accept_linear proposals` returns `None`, line 422 calls `linear_candidates ~max_atoms cost !result` **a second identical time**!
   - **Fix:** Only run the fallback on line 422 when `used_rings = true` (i.e., line 409 ran `linear_candidates_with_rings` instead of `linear_candidates`).
3. **`semantic_child` running 6-atom truth-table MBA on leaves, constants, `Mul`, and already-`pure_bitwise` children (`normalization.ml:171-195`):**
   Every `&`, `|`, `^`, `~` node called `is_semantically_bitwise cost child` (full 6-atom `linear_candidates`) even when `child` was `Var`, `Cst`, `Mul`, or already `pure_bitwise`!
   - **Fix:** Only invoke `is_semantically_bitwise` when `cost child >= 3` AND `not (pure_bitwise child)` AND `child` is not `E.Var _ | E.Cst _ | E.Binary { f = E.Mul; _ }` (or specifically when `child` contains arithmetic `Plus | Minus | Unary Minus` / non-pure-bitwise ops).
4. **No leaf early exit (`E.Var _ | E.Cst _`) and no `can_smt ()` pre-gate before 15 SMT-only candidate generators (`normalization.ml:206-590`):**
   - Immediately return `!result` when `!result` is `E.Var _ | E.Cst _`.
   - Define `let can_smt () = not zero_smt && not !soft_stopped && !smt_spent < smt_budget` and check `if can_smt () then ...` **BEFORE** invoking all SMT-only candidate generators (`high_shift_xor_candidate`, `nested_borrow_flag_candidate`, `typed_demorgan_mux_candidate`, `typed_barrel_decoder_candidate`, `restrict_pullup_candidate`, `constant_cast_fold_candidate`, `restrict_factoring_candidate`, `bit0_parity_candidate`, `abstract_slice_candidate`, `carmichael_parity_power_candidate`, `mask_lift_candidate`, `known_bits_candidate`, `power2_pullout_candidate`, `demand_bits_candidate`, `peepholes`, `low_zero_ideal_candidate`, `low_zero_algebra_candidate` when `equalities <> []`).
   - NOTE: Do NOT suppress `dag-low-zero-algebra` or `dag-limb-product` when `can_smt ()` is true, and keep `dag-shannon-davio` enabled during `zero_smt = true` so `normalization_test` and `round86_test` pass 100%!
5. **Root-operator fast dispatch inside `dag_bottom_up_simplify` + `shannon_davio_linear_candidate` guards (`norm_linear.ml`):**
   - Guard each pass by its required root AST constructor(s) (`Plus|Minus` vs `Mul` vs `And|Or|Xor` vs `Ite` vs `Restrict|Uext|Sext|Concat|Lshr|Ashr|Lsl`) so non-matching nodes skip in 1 cycle.
   - In `shannon_davio_linear_candidate` (`norm_linear.ml:1388`): return `None` on `E.Binary { f = E.Mul; _ }` and skip `holdouts` whenever `direct <> []` or `List.length terms < 2`.
6. **Zero-SMT proof fallback timeout clamp (`src/greysynth/rewrite.ml:229`):**
   ```ocaml
   let proof_timeout = if equalities = [] then min budget 0.05 else budget in
   Rewrite_proof.verify ~timeouts:[ proof_timeout ] ~original ~candidate certificate
   ```
   Eliminates 1.0s SMT fallback stalls when an algebraic (`equalities = []`) proof fails, while preserving 100% of valid algebraic proofs.

## Guardrails & Verification Protocol
- **ZERO edits to `src/proof/rewrite_proof.ml`!**
- **Fast inner loop FIRST:**
  1. Add unit/benchmark parity tests in `test/round113_test.ml` (confirming memoized `cost` equals `Utils.size_of_expr` across all 4 cost models & operators!) and register in `test/dune` and `Makefile` (`test-fast`).
  2. Run `make test-fast`, `test/normalization_test.exe`, `test/round86_test.exe`, `test/round50_test.exe` — ALL must pass!
  3. Measure solo wall time on `24949dcef27c42a2_w64` at `w=64`, synthetic `w=32`, and synthetic `w=16` (before: `4.31s / 5.30s TIMEOUT`; target: massive speedup & exact `20` at ALL THREE widths!).
- **Full Audit (`--workers 8 --proof-first --ground-truth-costs-only`, sequential!):**
  Run `r113-smoke`, `r113-v2-core64`, unseen `r113-v2-core32`, unseen `r113-v2-core16`, `r113-v2-typed64`.
  Confirm **100% proved (0 ref / 0 U/E/T)**, sharp wall-time reductions across EVERY suite, `order-three-dual-readouts` unlocked on `core_32` and `core_16`, and `regression_smoke <= 0.780x`!
- Run `DUNE_CONFIG__JOBS=1 make test`, update `docs/IMPLEMENTATION_RESULTS.md`, clean temp dirs, and commit Round 113!
