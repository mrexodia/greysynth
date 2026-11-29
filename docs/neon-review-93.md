# Neon Review — Round 93 (Leeky v2 Typed Wave 6: Pipeline Narrow Div/Rem, Split-Half Rotate/Asr Barrel, 3-Limb Borrow Stripping & Sign-Extended Limb Recombination)

## Milestone-92 Verification Summary (Pushed @ `e495972`)
All **2,126 / 2,126** formally verified cases on `864850f` passed independent `mba_equiv` + `mba_proof` replay with **`0` refutations, `0` unknowns, `0` errors, `0` timeouts**:
- **Strictly held-out v1 `mba-balanced-v1` (120 cases, aggregate-only):** `120/120` proved, `8/8` controls, `112/112` strict, **`63/112` exact (`56.3%`, up `+10` exact from Milestone-82 `53/112`!) @ `1.6276x`** (down from `1.7315x`).
- **Unseen 32-bit `core/w32` (660 cases):** `660/660` proved; `mba-core-capabilities-v2` `277/448` (`61.8%`, `1.5610x`), `mba-oses-inspired-v2` **`109/190` (`57.4%`, `1.7775x`)**, `core/val` **`80/125` (`64.0%`, `1.3864x`)**.
- **Cross-width `typed` portability (`624/624` proved across 64b/32b/16b):**
  - `typed_64`: `127/200` (`63.5%`, `1.3817x`), `typed/val` `29/47` (`61.7%`, `1.3439x`)
  - Unseen `typed/w32`: `127/200` (`63.5%`, `1.3652x`)
  - Unseen `typed/w16`: `126/200` (`63.0%`, `1.3691x`), `typed/val` `30/48` (`62.5%`, `1.3082x`)

---

## Round 93 Scope & Guardrails (ZERO `src/proof/rewrite_proof.ml` Edits)
All 4 items below come **strictly from `dev`-split cases** of `m92-v2-typed64` (`typed/val` remains strictly uninspected and aggregate-only). Every transformation is 100% general and width-polymorphic across 8/16/32/64/128-bit bitvectors, with **mandatory `dev` self-checks BEFORE running the full benchmark** (just like Round 91!).

**Do NOT modify `src/proof/rewrite_proof.ml` in Round 93.**

### 1. Unblock `probe_narrow_divrem` in the Real Pipeline (`typed-total-division`: `9/18 -> ~18/18`)
- **Gap (`dev` examples: `d03da4d43c0631ab_w64` `37 -> 27` vs GT `9`, `1b6eaf00038fbdbf_w64` `77 -> 59` vs GT `9`):**
  - Both contain width-3 and width-4 division/modulo subexpressions (`a<4> / (uext(1) d<3>)`, `(restrict(1,3) b<4>) / (uext(1) e<2>)`, `a<4> %s (sext(1) d<3>)`) that agree on 100% of inputs (verified exhaustively across all 128 inputs for `d03da4d43c0631ab_w64`), yet `narrow-divrem` NEVER fires on them during full `greysynth_cli` execution (`d03da4d43c0631ab_w64` certificate only shows `constant-cast-prepass` and `dag-semantic-cse`!).
- **General Fix:**
  - Trace why `narrow-divrem` does not trigger on `d03da4d43c0631ab_w64` and `1b6eaf00038fbdbf_w64` in `greysynth.ml` / `egraph.ml` / `norm_probes.ml` (check: `greysynth.ml:685` skipping `dag_bottom_up_simplify ~zero_smt:false` for `size <= 256`, `egraph` saturation / `verify_local` / `local_candidates` gating, and `probe_narrow_divrem` candidate generation for signed/unsigned div/rem with narrow variables & slices) and fix it cleanly!
  - **Mandatory dev self-check:** `d03da4d43c0631ab_w64` drops `37 -> <= 9` (GT `9`) and `1b6eaf00038fbdbf_w64` drops `77 -> <= 9` (GT `9`), both `proved`/`proved_compositional`!

### 2. Split-Half `Rol`/`Ror`/`Asr` Recombination & `Ite` Half-Rotate/Shift Barrel Merge (`typed-decoded-boundary-placement`: `0/8 -> ~6–8/8`)
- **Gap (`dev` examples: `ec3961679b89db6d_w64` `448 -> 46` vs GT `17`, `0be02b845a87a6c0_w64` `538 -> 116` vs GT `20`):**
  1. In `ec3961679b89db6d_w64`, Round 90 already collapsed the branchless overshift clamp! What remains is:
     - Split-half rotate (`E.Concat` peephole):
       `(restrict(half, w - 1) (b << lo)) ++ (restrict(half, w - 1) ((b rol half) << lo))` `-> b rol lo`
       (and dual `Ror`: `(restrict(0, half - 1) ((b ror half) >> lo)) ++ (restrict(0, half - 1) (b >> lo))` `-> b ror lo`, plus swapped-half `(restrict(0, half-1) b) ++ (restrict(half, w-1) b)` in place of `b rol half` / `b ror half`!).
     - Enclosing `Ite` half-rotate merge:
       `((bit == 0) ? (b rol uext(w - (log_w - 1)) lo) : ((b rol half) rol uext(w - (log_w - 1)) lo))` (and `Ror`, and `bit == 1` / direct 1-bit `bit`) `-> b rol uext(w - log_w) (bit ++ lo)`!
  2. In `0be02b845a87a6c0_w64`, check why the split-half `Asr` `((restrict(0, half - 1) ((sext(half - 1) (restrict(w - 1, w - 1) b) ++ restrict(half, w - 1) b) >> lo)) ++ (restrict(0, half - 1) (b >> lo)))` and its enclosing `Ite` half-stage & overshift clamp did not fire in `m92-v2-typed64`, and complete the match so `b >>s uext(57) k` collapses cleanly!
  - **Mandatory dev self-check:** `ec3961679b89db6d_w64` drops `448 -> <= 18` (GT `17`) and `0be02b845a87a6c0_w64` drops `538 -> <= 28` (GT `20`), both `proved_compositional`!

### 3. Complete 3-Term `uext(1)` Subtraction Stripping & 3-Limb `limb_recombination` (`typed-cross-limb-carry-borrow`: `9/18 -> ~18/18`)
- **Gap (`dev` example: `becd38d95397f36c_w64` `72 -> 46` vs GT `14`):**
  - `restrict(0, 16) (((uext(1) A_17) - (uext(1) B_17)) - (uext(17) borrow_lo))` was not stripped to `(A_17 - B_17) - (uext(16) borrow_lo)`, blocking 3-limb `(hi ++ mid) ++ lo` recombination into `wide_a - wide_b`.
- **General Fix:**
  - Ensure `restrict(0, hi)` strips ALL 3-term `uext(1)` subtraction/addition shapes (`(uext(1) a - uext(1) b) - uext(hi+1) bit`, `uext(1) a - (uext(1) b + uext(hi+1) bit)`, `(uext(1) a - uext(hi+1) bit) - uext(1) b`, and `Plus` variants with arbitrary nesting/order).
  - Ensure `limb_recombination` recombines the resulting 3-limb `(hi ++ mid) ++ lo` (and `hi ++ (mid ++ lo)`) in two clean steps into `wide_a - wide_b` (and `wide_a + wide_b`).
  - **Mandatory dev self-check:** `becd38d95397f36c_w64` drops `72 -> <= 14` (GT `14`) `proved_compositional`!

### 4. Sign/Zero-Extended High-Limb Recombination (`typed-nested-flag-arithmetic`: `0/8 @ 3.18x`)
- **Gap (`dev` example: `f41d96eb50fc9f0d_w64` `1007 -> 93` vs GT `53`):**
  - In `limb_recombination`, `high_slice` only recognizes `Restrict { lo = k; hi } wide`, missing a sign-extended operand whose low limb is `p<k>` and whose high limb is `sext(high_width - 1) (restrict(k - 1, k - 1) p<k>)` (= high bits of `sext(high_width) p<k>`) or `0<high_width>` (= high bits of `uext(high_width) p<k>`).
- **General Fix:**
  - Generalize `limb_recombination`'s pair matcher to use `recombine_slice_pair high_term low_term` directly (which already knows `(restrict(k, w-1) wide, restrict(0, k-1) wide) -> wide`, `(sext(m-1)(sign p), p) -> sext(m) p`, and `(0<m>, p) -> uext(m) p`!).
  - **Mandatory dev self-check:** Verify `f41d96eb50fc9f0d_w64` improves substantially below `93` toward `53` GT!

---

## Verification & Acceptance Criteria
1. **Zero `src/proof/rewrite_proof.ml` changes.**
2. Verify ALL mandatory `dev` self-checks BEFORE running the full benchmark (`d03da4d43c0631ab_w64 <= 9`, `1b6eaf00038fbdbf_w64 <= 9`, `ec3961679b89db6d_w64 <= 18`, `0be02b845a87a6c0_w64 <= 28`, `becd38d95397f36c_w64 <= 14`).
3. Add multi-width unit + independent `Rewrite_proof.verify` replay tests in `test/round93_test.ml` (registered in `test/dune`).
4. Run `DUNE_CONFIG__JOBS=1 make test` (warning-clean, all tests green).
5. Run `audit_dataset.py` on `regression_smoke` -> `/tmp/r93-smoke/out.jsonl` (`62/62` proved, `0` refutations, `0` unknowns).
6. Run `audit_dataset.py` (`--workers 8`) on:
   - `datasets/leeky_v2/adapted/typed_64` -> `/tmp/r93-v2-typed64/out.jsonl` + `scripts/score_leeky_v2.py` -> `/tmp/r93-v2-typed64-score.txt` (`208/208` proved, `0` refutations, `0` unknowns; target **`mba-typed-boundaries-v2 >= 150/200 (75%+)`** and strong `typed/val` jump — do NOT inspect individual `typed/val` cases!), AND
   - Unseen 32-bit `datasets/leeky_v2/adapted/cross_width/typed/w32` -> `/tmp/r93-v2-typed32/out.jsonl` + `scripts/score_leeky_v2.py` -> `/tmp/r93-v2-typed32-score.txt` (`208/208` proved, `0` refutations, `0` unknowns; confirm 64b-to-32b parity!).
7. Update `docs/IMPLEMENTATION_RESULTS.md` and commit (do NOT push; I will verify and push).
