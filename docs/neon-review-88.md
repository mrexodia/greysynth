# Neon Review — Round 88 (Leeky v2 Typed Wave 4: Multi-Limb Recombination, Flat Concat/Shift/Barrel Idioms & Narrow Div/Rem)

## Round 87 + 87B Verification Summary (Pushed @ `0fe6945`)
- **Zero `src/proof/rewrite_proof.ml` edits** across `b01ad64` and `0fe6945`.
- **`make test`:** warning-clean build and full test suite passing (`tigress_lvl_8__target_1016` `1,324,003 -> 13`, `msimba disjoint masks` `<= 5`, `round87_test` green).
- **Authoritative `r87b2-v2-core64` (`660/660` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts):**
  - `core/mba-core-capabilities-v2`: **`275/448` (`61.4%`, `fam-eq=54.7%`) @ `1.5374x`** (all-time record; up from R76 `251/448 @ 1.7104x` and R86 `271/448 @ 1.5548x`)
  - `core/mba-oses-inspired-v2`: **`92/190` (`48.4%`, `fam-eq=41.9%`) @ `2.0904x`** (`+15` exact over R86 `77/190 @ 2.795x`, `-62.2%` geomean vs R76 `5.5343x`; `oses-dependent-feedback-inverse` jumped `10/39 -> 23/39 (59.0%) @ 1.219x`)
  - `core/mba-regression-v2`: **`22/22` (`100.0%`, `1.0000x`)**
  - **Uninspected `core/val` (aggregate-only):** **`70/124` (`56.5%`) @ `1.6541x`**, `124/124` strict (vs R76 `61/124 @ 2.5245x`)

---

## Round 88 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All findings below come **strictly from `dev`-split cases** of `r81-v2-typed64` (`typed/val` remains strictly uninspected and aggregate-only). Every transformation is a 100% general, width-polymorphic compiler/bitvector identity verified through existing `Rewrite.accepts` / `Rewrite.accepts_compositional` proof gating (Bitwuzla + independent `mba_proof` replay).

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 88.**

### 1. Flat `Concat` Slice Merging & Flattened `bitwise_concat_factoring` (`src/greysynth/norm_peepholes.ml:583-628`)
- **Gap (`dev` example: `typed-staggered-field-packing`):**
  1. Non-right-normalized `Concat` trees like `((restrict(8,23) X) ++ (((restrict(0,7) X) ++ (restrict(16,23) Y)) ++ (restrict(8,15) Y)))` do not merge adjacent contiguous slices of `X` or `Y` because `recombine_slice_pair` only checks the immediate 2 children of a `Concat` node.
  2. `bitwise_concat_factoring` (lines 619–620) does not flatten nested `Concat` trees inside each leaf's left/right operands before calling `merge`, so `((restrict(16,31) first) | (restrict(16,31) west)) ++ (A_48 | B_48)` fails to flatten `A_48`/`B_48` and merge `restrict(16,31) west` with `restrict(8,15) west` inside `B_48`; it also does not consider commuting `(a, b) <-> (b, a)` per leaf to align contiguous slices of the same base.
- **General Fix:**
  - Add a standalone `flat_concat_merge ()` on `E.Concat`: flatten up to 16 leaves `[s_0; ...; s_k]` (MSB to LSB) and iteratively merge any adjacent `Restrict(a, b) x :: Restrict(c, d) x` with `a = d + 1` into `Restrict(c, b) x` (collapsing `0 .. sizeof x - 1` to `x`). Emit the rebuilt `Concat` only if at least one adjacent pair merged.
  - In `bitwise_concat_factoring ()`: flatten nested `Concat` leaves inside each `a` and `b` BEFORE running `merge`, and allow flipping `(a, b) -> (b, a)` on a leaf when that aligns an adjacent slice of the same base (bounded to <= 16 leaves, e.g., greedy alignment with previous leaf's tail base).

### 2. Associativity-Independent 3-Term `wrap_extend` (`src/greysynth/norm_peepholes.ml:797-900`)
- **Gap (`dev` example: `typed-mixed-sort-arithmetic-projection`):**
  - `wrap_extend` currently expects left-associated `(uext a + uext b) + corr`, missing right-associated `uext(31) A<33> + (uext(31) B<33> + (-2^33 * uext(63) (restrict(32,32) (A + B)))) == sext(31) (A + B)`.
- **General Fix:**
  - Flatten up to 3 additive terms (`(x + y) + z` and `x + (y + z)`, plus `Minus` via signed terms) in `wrap_extend ()`:
    - When 2 terms are `Uext ext a` and `Uext ext b` (same `ext >= 1`, same `sizeof a = sizeof b`) and the 3rd term is a scaled 1-bit correction `±2^(sizeof a) * uext(...) flag`:
      - Offer `Uext ext (a + b)` (when adding with carry correction) and `Sext ext (a + b)` (when adding with sign-bit correction `-2^(sizeof a) * uext(wide-1) (restrict(w_a-1, w_a-1) (a + b))` or combined carry+sign).
      - Similarly for subtraction: offer `Uext ext (a - b)` and `Sext ext (a - b)` for `uext a - uext b + corr` in any associativity/order.
    - Let `Rewrite.accepts` (Bitwuzla) verify exact equivalence.

### 3. Width-Independent `saw_division` & Variable-Extension Seeding in `probe_narrow_divrem` (`src/greysynth/norm_probes.ml:873-935`)
- **Gap (`dev` example: `typed-total-division`):**
  - `probe_narrow_divrem` sets `saw_division := true` inside `walk`, which immediately stops when `E.sizeof node <> width`. When a width-4 signed `%s`/`/s` is implemented via a width-5 `uext(1)` unsigned `%`/`/` inside `restrict(0, 3)`, `walk` never descends into `Restrict`, so `!saw_division` stays `false`!
  - Also, a variable `v` of width `<= width` may not appear directly as a standalone width-`width` node (only as slices or extensions).
- **General Fix:**
  - Scan the entire subexpression tree (ignoring width changes, bounded by `cost <= 256`) to set `saw_division := true` whenever any `Udiv | Sdiv | Umod | Smod` appears anywhere below the node.
  - When there are 2 variables `[v1; v2]`, in addition to collecting width-`width` subterms of cost <= 4, always seed each variable's candidate list with:
    - `v` (if `w_v = width`),
    - `E.unary (E.Uext (width - w_v)) v` and `E.unary (E.Sext (width - w_v)) v` (if `w_v < width`),
    - `E.restrict ~lo:0 ~hi:(width - 1) v` and `E.restrict ~lo:(w_v - width) ~hi:(w_v - 1) v` (if `w_v > width`).
  - Keep strict `cost candidate < cost expression` + `Rewrite.samples_agree` + `Rewrite.accepts` gating.

### 4. XOR-Reassociated `branchless_select` & Post-CHS `ite_cancellation` (`src/greysynth/norm_peepholes.ml:947-987, 1324-1360`, `src/greysynth/normalization.ml`)
- **Gap (`dev` example: `typed-comparison-flag-consumers`):**
  - `((R ^ M) ^ (((A - M) ^ (R ^ M)) & sext(63) c))` is textbook branchless select `b ^ ((a ^ b) & sext(w-1) c) == c ? a : b` (`b = R ^ M`, `a = A - M`), but `dag-bitwise-ac` reassociates the XOR tree so `same fallback b` fails on binary `a ^ b`.
  - When `CHS AC-pair` later recovers `M ^ (c ? (M ^ (A - M)) : R)`, no subsequent `ite_cancellation` peephole runs to cancel `M` into `c ? (A - M) : (R ^ M)`.
- **General Fix:**
  - In `branchless_select ()` (`E.Xor` case): flatten XOR leaves (up to 4) of `fallback` and of the masked `inner_xor` in `fallback ^ (inner_xor & sext(w-1) c)`. Cancel identical leaves appearing in both `fallback` and `inner_xor`; if every leaf of `fallback` (or a non-empty subset reducing cost) cancels inside `inner_xor`, form `a = xor(remaining_inner_leaves)` and `b = fallback` and emit `E.ite c a b`!
  - Ensure `ite_cancellation` (and lightweight `peepholes` with strict cost decrease on `cost <= 256`) also runs once on the post-CHS / post-egraph result (or inside `postprocess` after `CHS`) so any `M ^ (c ? (M ^ X) : Y)` produced by synthesis immediately simplifies to `c ? X : (M ^ Y)`.

### 5. Split-Half `Asr`/`Lsr`, `Ite`-Rooted Barrel-Shifter Stages, & Overshift Clamping (`src/greysynth/norm_peepholes.ml:1241-1283` + `E.Ite` peepholes)
- **Gap (`dev` example: `typed-decoded-boundary-placement`, `typed-count-cast-sign-fill`):**
  - `barrel_shift ()` only triggers when the root is `E.Lsr | E.Lsl`, missing `E.Asr` and missing `E.Ite`-rooted barrel stages and overshift clamps:
    1. **Split-half shift recombination (`E.Concat`):**
       `(restrict(0, half-1) ((sext(half-1) (restrict(w-1,w-1) b) ++ restrict(half,w-1) b) >> lo)) ++ (restrict(0, half-1) (b >> lo))` (or with `sext(half) (restrict(half,w-1) b)` in the high half) `== b >>s lo` (and identically with `uext(half) (restrict(half,w-1) b)` -> `b >> lo`).
    2. **`Ite`-rooted barrel-shifter half-stage (`E.Ite`):**
       For power-of-2 `w >= 4`, `log_w = log2(w)`, `half = w / 2`, and `op` in `{Lsr, Lsl, Asr, Rol, Ror}`:
       - Match condition testing bit `log_w - 1` of `k` (`restrict(log_w-1, log_w-1) k`, `== 0`, `== 1`, with swapped arms when true means shift-by-half).
       - Match unshifted arm `b op uext(w - (log_w - 1)) (restrict(0, log_w - 2) k)` and half-shifted arm `half_op(b) op uext(...) (restrict(0, log_w - 2) k)` (or `half_op(b)` directly for `k = half + lo` when `lo` is already shifted inside `half_op`, recognizing `sext(half-1)(sign b) ++ restrict(half,w-1) b` / `sext(half)(restrict(half,w-1) b)` / `b >>s half` for `Asr`, `uext(half)(restrict(half,w-1) b)` / `b >> half` for `Lsr`, `restrict(0,half-1) b ++ 0<half>` / `b << half` for `Lsl`, and `restrict(0,half-1) b ++ restrict(half,w-1) b` / `b rol half` for `Rol`/`Ror`).
       - Emit `b op uext(w - log_w) (restrict(0, log_w - 1) k)`.
    3. **`Ite`-rooted overshift clamp (`E.Ite`):**
       When `c` tests high count bits `restrict(log_w, w_k - 1) k` (either direct 1-bit `restrict(log_w, log_w) k`, `hi != 0`, or `hi == 0` with swapped arms):
       - If clamped arm is `0<w>` and normal arm is `b >> uext(w - log_w) (restrict(0, log_w - 1) k)` (or `<<`), emit `b >> uext(w - w_k) k` (or `<<`).
       - If clamped arm is `sext(w - 1) (restrict(w - 1, w - 1) b)` and normal arm is `b >>s uext(w - log_w) (restrict(0, log_w - 1) k)`, emit `b >>s uext(w - w_k) k`.
    4. **Sign-fill shift over `Concat` MSB (`sign_fill_shift`):**
       When matching `(sext(m) sign_bit) ++ (x >>s k)`, recognize that the sign bit of `A ++ B` is `restrict(sizeof A - 1, sizeof A - 1) A` (not only `restrict(sizeof x - 1, sizeof x - 1) x`)!

### 6. Sub-Width N-Limb `limb_recombination` & 2-Limb `carry_out_recombination` (`src/greysynth/norm_peepholes.ml:629-725` + `E.Restrict` peepholes)
- **Gap (`dev` examples: `typed-cross-limb-carry-borrow`, `typed-nested-flag-arithmetic`):**
  1. In `limb_recombination ()` (line 636), `high_slice` requires `hi = E.sizeof wide - 1 && E.sizeof wide = k + high_width`. In a **3-limb** sum/diff (`0..20`, `21..37`, `38..63`), the middle limb `restrict(21,37) wide<64>` has `hi = 37 < 63`, so limbs `0+1` never recombine!
  2. In `typed-nested-flag-arithmetic`, a 2-limb carry-out chain computes:
     `restrict(w_hi, w_hi) ((uext(1) a_hi) + (uext(1) b_hi) + (uext(w_hi) (restrict(w_lo, w_lo) ((uext(1) a_lo) + (uext(1) b_lo) + (uext(w_lo) cin)))))`
     without concatenating the sum bits — it only extracts the top carry-out bit!
- **General Fix:**
  - **Sub-width N-limb `limb_recombination`:** Relax `high_slice` to accept ANY `Restrict { lo = k; hi } wide` where `hi - lo + 1 = high_width` (not just `hi = E.sizeof wide - 1`), returning `(wide, hi)`.
    - When `hi = E.sizeof wide - 1`, emit `wide_a ± wide_b` (+ carry_in / - borrow_in) as before.
    - When `hi < E.sizeof wide - 1`, emit `E.restrict ~lo:0 ~hi (wide_a ± wide_b)` (or with carry_in / borrow_in).
    - Also allow `low_part` to match `E.Unary { f = E.Restrict { lo = 0; hi = k - 1 }; x = inner; _ }` where `inner` is `wide_a ± wide_b` (or with `cin`/`bin`) so the outer limb immediately recombines `(hi_limb) ++ (restrict(0, k-1) (wide_a ± wide_b))` into `wide_a ± wide_b`!
  - **2-limb `carry_out_recombination` (on `E.Unary { f = E.Restrict { lo; hi }; x; _ }` when `lo = hi` and `lo = E.sizeof x - 1`):**
    - When `x` is `(uext(1) a_hi) + (uext(1) b_hi) + (uext(lo) c_mid)` (any associativity/order, or `-` for borrow-out), and `c_mid` is `restrict(w_lo, w_lo) ((uext(1) a_lo) + (uext(1) b_lo) [+ uext(w_lo) cin])` (or `<u` / borrow-out), where `recombine_slice_pair a_hi a_lo = Some wide_a` and `recombine_slice_pair b_hi b_lo = Some wide_b`:
      - Emit `restrict(w, w) ((uext(1) wide_a) + (uext(1) wide_b) [+ uext(w) cin])` (where `w = lo + w_lo`), and similarly for subtraction borrow-out!
      - Verified directly by Bitwuzla via `Rewrite.accepts`.

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Add focused unit + proof-replay tests in `test/round88_test.ml` (registered in `test/dune`) covering all 6 general compiler idioms (across multiple bitwidths, e.g., 16/32/64-bit, with independent `Rewrite_proof.verify` replay).
3. Run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, all tests green).
4. Run `audit_dataset.py` on `datasets/hard_cases/regression_smoke` -> `/tmp/r88-smoke/out.jsonl` (`62/62` proved, `0` refutations, `0` unknowns).
5. Run `audit_dataset.py` (`--workers 8`) on `datasets/leeky_v2/adapted/typed_64` -> `/tmp/r88-v2-typed64/out.jsonl` + `scripts/score_leeky_v2.py` -> `/tmp/r88-v2-typed64-score.txt`:
   - **`208/208` proved, `0` refutations, `0` unknowns, `0` errors, `0` timeouts.**
   - Target: **`mba-typed-boundaries-v2` >= `140/200` (`70%+`, up from R81 `113/200 = 56.5%`)**, `typed/mba-regression-v2` `8/8 (100%)`, and strong aggregate-only improvement on uninspected `typed/val` (up from R81 `26/47 = 55.3%, 1.3896x`).
   - Do **NOT** inspect individual `typed/val` cases.
6. Update `docs/IMPLEMENTATION_RESULTS.md` and commit (do NOT push; I will verify and push).
