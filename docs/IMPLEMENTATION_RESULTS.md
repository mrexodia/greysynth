# Implementation validation log

This file records compact, reproducible checkpoints for the MBA improvement
plan. Full JSONL rows and certificates are intentionally kept outside Git; the
commands below create fresh outputs and refuse to overwrite existing evidence.
Unknown or timed-out SMT checks are never counted as proof.

## Regression suite

Environment: the repository Dev Container, OCaml 5.3.0, Dune 3.23.1, vendored
BINSEC/Xyntia, native Bitwuzla 1.0.6.

```sh
devcontainer exec --workspace-folder . make test
```

The suite passes parser/evaluator/checker, pipeline, normalization, backend
conversion/grammar, proof replay, and audit-report tests. New focused coverage
includes complete Xyntia AST conversion, signed shifts and zero divisors,
automatic Xyntia grammar selection, cvc5 constants/division/remainder,
structured label basis samples, CHS horizon restart, OES representative
fallback, proof-budget retries, cost models, associative candidates, and
compact two-value Boolean recovery.

## C-Full / Tigress level 5

Dataset: the exact 1,000-case bundle described in [COVERAGE.md](COVERAGE.md).
Configuration: normalization plus fixed-point OES and relational cleanup,
legacy selection cost, no CHS, 15-second internal limit, two-second local proof
budget. Audit: 256 independent samples, one-second direct check, and fresh
5-second compositional replay. Twelve workers were used.

```sh
python3 scripts/audit_dataset.py \
  --binary "$DUNE_BUILD_DIR/default/src/greysynth/greysynth_cli.exe" \
  --checker "$DUNE_BUILD_DIR/default/src/tooling/analysis/mba_equiv.exe" \
  --proof-checker "$DUNE_BUILD_DIR/default/src/tooling/analysis/mba_proof.exe" \
  --config /tmp/greysynth-bench/coverage.json \
  --dataset /tmp/greysynth-bench/mba_info \
  --output /tmp/greysynth-bench/results/cfull.jsonl \
  --workers 12 --timeout 30 --samples 256 --smt-timeout 1 \
  --proof-timeout 5 --proof-process-timeout 90
```

Result on the current implementation:

| Outcome | Count |
|---|---:|
| Freshly proved outputs | 1,000 |
| Refuted / unknown / error / process timeout | 0 |
| Strict reductions under legacy cost (8 workers) | 984 |
| Unchanged | 16 |

A prior twelve-worker run produced 982/18 because two large cases
(`target_1562`, `target_1565`, both legacy size 34,918) exhausted the 15-second
internal wall limit under contention. The current eight-worker run reduced and
compositionally proved both, recovering 984/16 complete-configuration coverage. The final historical portfolio remains
985/15. This is why corpus summaries must record worker count and both internal
and process deadlines.

During development, enabling the new greedy AC canonicalizer changed many local
choices: relative to the prior deterministic output, 249 cases improved but 254
regressed. After signed-term compaction and branch-proof pruning, a fresh
normalization-portfolio run still has the same strict-reduction count (984/16)
but is smaller than the baseline on 243 cases and larger on 250. A locally
cheaper normalization branch can obstruct later OES choices, so AC and the
normalization-only portfolio remain opt-in until whole-pipeline extraction is
implemented. A four-representative
OES frontier also consumed the budget on the two large cases; the default stays
at one while the proof-aware frontier remains available for experiments.

## Cross-dataset MBA smoke audit

The first 100 non-comment cases of four independent files were run through the
same proof-required deterministic configuration and independently replayed.
Sources are the checked-out CoBRA/Rumba dataset copies documented by those
projects; no dataset contents are committed here.

| Dataset | Cases | Proved | Strictly smaller | Unchanged |
|---|---:|---:|---:|---:|
| ProMBA/MBA-Solver `pldi_poly` | 100 | 100 | 100 | 0 |
| ProMBA/MBA-Solver `pldi_nonpoly` | 100 | 100 | 99 | 1 |
| MBA-Obfuscator/GAMBA `mba_obf_nonlinear` | 100 | 100 | 100 | 0 |
| QSynth EA | 100 | 100 | 100 | 0 |
| **Total** | **400** | **400** | **399** | **1** |

The initial polynomial run reduced only 31/100 cases. After adding the first
proof-decomposed disjoint-partition identity, all 100 reduce and independently
replay: 99 require compositional proof and one also passes the short direct
whole-expression query. With `--check-ground-truth`, legacy/paper-AST geometric
quality is **1.0602x** (arithmetic 1.1033x) and geometric compression is
**3.0755x** (arithmetic 3.2694x). Ground-truth whole-expression checks are 70
proved and 30 explicitly unknown; output correctness remains established
against the original input for all 100. This validates the review's micro-step
architecture; more polynomial shapes still need decomposition.

Ground-truth-aware reruns quantify why strict reduction alone is insufficient:

| 100-case sample | Legacy geometric quality | Arithmetic quality | Geometric compression |
|---|---:|---:|---:|
| PLDI Poly (native ring solver) | **0.8812x** | **0.9052x** | **3.7006x** |
| PLDI Non-Poly (before ring kernel) | 19.2494x | 39.8843x | 2.5498x |
| PLDI Non-Poly (native minterm/ring solver) | **0.9394x** | **0.9634x** | **52.2488x** |
| MBA-Obfuscator nonlinear (native factor/ring solver) | **0.8693x** | **1.0852x** | **14.4085x** |
| QSynth EA (native ring solver) | **0.9673x** | 1.3389x | **11.9430x** |

All 400 outputs are proved against their inputs. Short whole-expression checks
against supplied ground truths prove 155 and leave 245 explicitly unknown;
these ratios compare syntax/cost and do not claim that every supplied answer is
semantically consistent. The final native minterm/ring and factor-grouping
passes make all four 100-case samples strictly smaller and establish every
output against its original input. PLDI Non-Poly moves from **19.2494x to
0.9394x** geometric quality (2 direct, 98 compositional proofs), while
MBA-Obfuscator nonlinear moves from **11.4734x to 0.8693x** (100 compositional
proofs). Ratios below 1 mean GreySynth found a proved expression smaller than
the supplied ground truth under the selected metric; they do not imply that an
inconsistent supplied answer was adopted.

## Representative probes

The paper's contextual example simplifies as expected:

```text
((5*x) ^ (6*y)) + 2*((5*x) & (6*y))
17 -> 7: 6*y + 5*x
```

The two-value Boolean recovery added during this work now handles the review's
16-bit counterexample in one proved rewrite:

```text
((a^b)|(a^c)) + 65469*~(a&b&c) + 65470*(a&b&c)
24 -> 7: 67 + (a | b | c)
```

Before that pass, the expression remained at size 24 after ten failed CHS
queries.

The 64-bit polynomial identity whose direct five-second SMT query is
inconclusive now reduces in about 6 ms through ten independently replayed local
obligations:

```text
(x&y)*(x|y) + (x&~y)*(~x&y)
17 -> 3: x*y
```

`mba_proof` reports all ten equalities proved and derives the endpoints by
congruence and transitivity. Follow-up commutativity/scaling fixes also produce:

```text
(x&y)*(x|y) + ((~y)&x)*(y&~x)       17 -> 3: x*y
3*((x&y)*(x|y)) + 3*((x&~y)*(~x&y)) 21 -> 5: 3*(x*y)
```

Both replay compositionally; the measured simplification times are about 8 ms
and 29 ms respectively in the Dev Container.

### Native modular-ring kernel and algebraic solvers

Certificates may now mark an equality as `ring_mod2w`. Independent replay
normalizes `+`, `-`, unary negation, multiplication, and constants to a sparse
polynomial modulo `2^w`, treating every non-ring term as an opaque typed
indeterminate. Degree, monomial-count, and 200,000-operation guards fail closed
with an explicit `ring_limit_exceeded` result. Randomized 8/16/32/64-bit tests
cross-check accepted ring identities against Bitwuzla.

The native linear solver emits small SMT minterm expansions plus one ring edge.
The sparse polynomial solver combines/cancels formal monomials, and the factor
solver groups repeated factors and recursively reduces each linear cofactor.
A quadratic null-polynomial rule handles `2^(w-1) * x * (x-1) == 0` before ring
normalization. The formerly failing PLDI inner expression now reduces `29 -> 1`
in about 5 ms, and its outer product reduces `129 -> 3` in about 11 ms.

## Follow-up pipeline validation

The second implementation review drove additional focused regressions:

- External backend process groups are killed within the configured wall limit,
  and no-result/timeout/process-error/ill-formed/post-validation statuses remain
  distinct in JSON reports.
- Real contextual banks now include stable per-variable basis and bit-pattern
  strata. A mock synthesis candidate refuted by SMT contributes its concrete
  model and succeeds on exactly one bounded CEGIS retry.
- A universally proved `(A|B)+(A&B) -> A+B` template is synthesized once and
  reused for different concrete variables without another backend call.
- Sparse ITE regression samples include feasible models for both branches of
  `x == 42 ? 7 : 9`, obtained after restoring cut labels to original terms.
- The audit's new quality metrics were validated on the 100-case PLDI Poly run
  under legacy, paper-AST, instruction, and readability costs.

The final eight-worker C-Full deterministic replay after the native ring,
minterm, sparse-polynomial, factor-grouping, and null-polynomial passes remains
**1,000/1,000 established (554 direct, 446 compositional), 984 strict
reductions, 16 unchanged**, with zero refutations, unknowns, errors, or process
timeouts.

A new complete-preprocessing portfolio races baseline normalization+OES against
AC normalization+OES and prunes the discarded branch's obligations. On C-Full
it also reaches 984/16 and is smaller than a separate baseline run on 217 cases,
but larger on 218. Inspection shows that doubling proof work under the shared
15-second wall budget changes which baseline proofs finish under eight-way
contention; branch-local selection cannot guarantee cross-run dominance. The
feature therefore remains opt-in and confirms that a production portfolio needs
per-branch resource isolation or offline selection, not merely later local
selection.

### Optional Rumba oracle smoke

A Linux release build of sibling Rumba commit `a653aab` was supplied through the
new `mba_oracle: "rumba"` adapter for the same 100 PLDI Non-Poly cases. Every
output remained proved. Geometric quality improved slightly from 19.2494x to
18.9725x and geometric compression from 2.5498x to 2.5870x, but strict
reductions changed from 99 to 98 because locally accepted oracle forms altered
later choices. The adapter therefore remains opt-in; it validates the protocol
but does not replace native polynomial normalization or whole-pipeline
extraction.

## Round-7 native semilinear and extraction results

The finalized native minterm/ring, sparse polynomial, factor/cofactor, and
bit-sliced passes produce the following fresh 100-case results, all checked
against original inputs and independently replayed:

| Dataset | Geometric quality | Arithmetic quality | Geometric compression | Proof routes |
|---|---:|---:|---:|---:|
| PLDI Non-Poly | **0.9394x** | **0.9634x** | **52.2488x** | 2 direct / 98 compositional |
| MBA-Obfuscator nonlinear | **0.8693x** | 1.0852x | **14.4085x** | 0 direct / 100 compositional |
| PLDI Poly | **0.8812x** | **0.9052x** | 3.7006x | 1 direct / 99 compositional |
| QSynth EA | **0.9673x** | 1.3389x | 11.9430x | 20 direct / 80 compositional |
| msimba | **0.9966x** | **0.9971x** | **45.1790x** | 0 direct / 100 compositional |

Every case is strictly smaller; there are no refutations, unknowns, errors, or
process timeouts. Focused msimba regressions reduce `165 -> 5` for the masked
bit-sliced form and `242 -> 5` for the constant-mixed form.

## Round-8 hot-path and bounded extraction results

Removing pre-recursion bit-sliced probing restores the eight-worker C-Full
baseline to **1,000/1,000 established, 984 strict reductions, 16 unchanged**.
The probe now runs bottom-up only for one-variable expressions containing a
nontrivial bitwise constant mask. The sparse-ring pass is enabled from cost 5,
so small formal cancellations are no longer skipped.

The experimental `egraph_extraction` implementation is now a single bounded
preprocessing search rather than a preprocessing pass followed by another full
normalization/OES run. `egraph_max_iters` controls expansion rounds,
`egraph_max_enodes` is also the input-size fast guard, proof/cache checkpoints
are branch-local, and larger inputs fall back to baseline AC-disabled
preprocessing. With the conservative 50-enode / 2-iteration configuration,
C-Full remains **1,000/1,000 established and 984/16**; after removing the
redundant monolithic re-proof of already compositionally proved branches,
relative output sizes are 20 smaller, 974 equal, and 6 larger (down from 105
regressions in the first prototype).

The five 100-case egraph-enabled smoke audits establish every output. Geometric
quality is 0.9409x PLDI Non-Poly, 0.8604x MBA-Obfuscator nonlinear, 0.8812x PLDI
Poly, 0.9653x QSynth EA, and 0.9966x msimba after baseline fallback for a stalled
root. Thus the smoking-gun PLDI Poly/msimba regression is fixed.

Round 10 replaces the branch worklist completely with hash-consed per-eclass
nodes, union-find merging, direct semantic OES class merging, congruence
rebuild, bounded local-candidate saturation, and bottom-up configured-cost
extraction. Saturation stores proof justifications outside the producer journal
and emits only the selected root component's proof forest. Bounds are honest
(`egraph_max_enodes=2048`, `egraph_max_iters=4`), and large/stalled roots fall
back to baseline preprocessing.

Round 11 adds raw-child-aware congruence nodes, recursive BFS proof-path
emission, stale-hashcons repair, fixed-point incremental extraction, materialized
parent representatives, semantic-failure memoization, and local deadline
clamping. The exact `child_mba_inside_mul` and `child_ac_expose_parent`
certificates now independently replay instead of failing `incomplete_derivation`.

The true per-eclass mode is nevertheless not ready for promotion. At the full
2048-enode/4-iteration setting, broad saturation exhausts the shared budget on
large corpora. The latest C-Full run establishes 984 outputs, times out 16
processes, and yields 965 strict reductions / 19 unchanged / 16 unknown. Smoke
quality also remains above baseline on PLDI Non-Poly, QSynth EA, and msimba when
the graph saturates broadly. A two-second graph-local rollback and baseline
fallback is implemented, but several candidate generators do not yet poll that
local deadline frequently enough to prevent process-level overruns.

## Round-12 e-graph scheduling and proof-path results

Round 12 fixes recursive child proof emission, stale rebuild indexing,
quadratic extraction, frozen parent representatives, semantic-merge retry
storms, premature cost-5 termination, per-candidate deadline clamping,
bottom-up class ordering, cheapest-first candidate verification, and
partial-progress extraction. The exact `child_mba_inside_mul`,
`child_ac_expose_parent`, `child_prop_cancel`, and `nonpoly_L2_full` certificates
all replay compositionally. Root bit-sliced candidates retain msimba's focused
`165 -> 5` and `242 -> 5` results.

The corpus promotion gate is still not met at 2048 enodes / 4 iterations. The
five egraph smoke suites establish all outputs with geometric quality 0.9388x
PLDI Non-Poly, 1.0053x MBA-Obfuscator nonlinear, 0.8789x PLDI Poly, 0.8379x
QSynth EA, and 1.0045x msimba. The
final C-Full run establishes 983 outputs (532 direct, 451 compositional), has 17
process timeouts, and yields 967 strict reductions / 16 unchanged / 17 unknown.

## Round-13 extraction termination and additive-spine scheduling

Round 13 makes extraction monotone in the lexicographic triple `(configured
cost, AST nodes, expression)` and caps fixed-point rounds by the enode count.
Zero-cost Legacy cast cycles can no longer grow forever: `target_3137` now
finishes `436 -> 3` in 0.36s and `target_2927` finishes `685 -> 5` in 1.32s,
with both certificates replaying compositionally. A focused Uext/Restrict cycle
regression terminates below one second and extracts the smaller AST.

Heavy algebraic candidate generation is skipped on genuine left-associated
prefixes of additive spines with at least eight terms, while maximal sums and
right-hand/non-additive children retain the full candidate suite. Direct
single-edge SMT probes now use the budget-aware endpoint proof cache. The
Round-12 nonlinear line-32 result improves from `158 -> 76` to `158 -> 10`.

Exact 100-case egraph-enabled results at 2048 enodes / 4 iterations are:

| Dataset | established | geometric quality | process failures |
|---|---:|---:|---:|
| PLDI Non-Poly | 100/100 | 0.9290x | 0 |
| MBA-Obfuscator nonlinear | 100/100 | 0.9427x | 0 |
| PLDI Poly | 100/100 | 0.8789x | 0 |
| QSynth EA | 100/100 | 0.8429x | 0 |
| msimba | 100/100 | 1.0045x | 0 |

The exact C-Full audit now passes its correctness and reduction gate:
1,000/1,000 established (557 direct, 443 compositional), zero process timeouts,
and 984 strict reductions / 16 unchanged. Against the paired Round-10 output it
has 94 smaller, 816 equal, and 90 larger Legacy-cost outputs.

## Round-14 Milestone 4A completion

Round 14 removes the final two quality regressions. Factor grouping now explores
up to six repeated-factor steps, retains the cheapest branch, applies final
ring/linear cleanup, and permits one accepted candidate per pass family rather
than allowing a small dead-end minterm candidate to suppress factor grouping.
The focused nonlinear regressions independently replay at `136 -> 5` (line 34)
and `182 -> 8` (line 79).

A disjoint-mask bit-sliced proof builder partitions mask signatures into atomic
bit blocks, emits pure bitwise expansion obligations, and joins the expansions
with `ring_mod2w`. Local/root bit-sliced handling uses this proof where it is
cheaper; the e-graph root retains a 1.5-second direct fallback because replaying
many separately spawned SMT edges is slower in the current checker. The sole
msimba outlier now independently replays at `165 -> 5`, matching baseline.

Exact final 100-case results are:

| Dataset | established | geometric quality | baseline | gate |
|---|---:|---:|---:|---:|
| PLDI Non-Poly | 100/100 | 0.9290x | 0.9394x | pass |
| MBA-Obfuscator nonlinear | 100/100 | 0.7595x | 0.8693x | pass |
| PLDI Poly | 100/100 | 0.8789x | 0.8812x | pass |
| QSynth EA | 100/100 | 0.8443x | 0.9673x | pass |
| msimba | 100/100 | 0.9966409x | 0.9966409x | pass |

All 500 outputs are established with zero audit verdict timeouts or errors. The
final C-Full rerun also preserves the gate: 1,000/1,000 established (559 direct,
441 compositional), zero timeout/error/unknown verdicts, and 984 strict
reductions / 16 unchanged. It has 93 smaller / 815 equal / 92 larger Legacy-cost
outputs versus the paired Round-10 run.

Milestone 4A is complete. The bounded e-graph remains opt-in in configuration so
default behavior does not change silently, but it now satisfies the complete
proof, replay, resource, reduction, and five-dataset quality acceptance gate.

## Round-15 configuration, polynomial, conditional, and load boundaries

Configuration parsing, canonical defaults, validation, reset, and report
serialization now come from one typed declarative table. `Config.report_fields`
drives the existing report keys directly; invalid ranges and renamed
`local_synthesis` fail descriptively. Focused tests cover reset/report changes
and invalid configuration rejection.

Univariate degree-2..8 polynomials can now be converted from the power basis to
the falling-factorial basis using Stirling coefficients. Terms satisfying the
`2^(w-v2(k!))` divisibility criterion are dropped with local null obligations
and a `ring_mod2w` expansion edge. Degree-2/3/4 null products at 8/16/32/64 bits
all independently replay. Rivest's exact parity criterion and bounded
Hensel/Newton inverse construction are exposed for low-degree permutation
polynomials; inverses are returned only after deterministic modular validation.
Nested quadratic inverse compositions reduce and replay to the original variable
at 8/16/32/64 bits.

The mixed-width peephole set now includes composed masks, XOR constants,
extension/restriction chains, logical shift masks, complementary mask selects,
condition canonicalization, same-condition ITE collapse, equality propagation,
and branchless XOR/OR/add select recovery. Every accepted candidate still uses
the configured cost and shared SMT/compositional proof gate.

Memory loads are explicitly outside the pure-expression proof model. The proof
DAG rejects `E.Load`, while the pipeline leaves load expressions unchanged,
emits `equiv: ukn` plus `proof_semantics: outside_proof_semantics`, and does not
write a certificate.

The exact-current five 100-case smoke rerun is unchanged from Round 14: 500/500
established, with geometric quality 0.9290x / 0.7595x / 0.8789x / 0.8443x /
0.9966409x for Non-Poly, nonlinear, Poly, QSynth EA, and msimba respectively.

## Round-16 proof reuse, persisted rules, and adaptive CHS

OES frontiers now rank equal-cost representatives by a deterministic proof
complexity estimate after configured extraction cost. Bitwise/additive forms
precede casts/comparisons, nonlinear products, and division/remainder forms;
proved runner-up fallback remains unchanged.

Equality checks use a managed incremental `check_sat_assuming` session with a
shared variable cache. Sessions are discarded after eight queries and immediately
on unknown, timeout, or exception; the tighter cap avoids solver-memory contention
in parallel corpus replay. Independent certificate replay and pipeline
invocations reset the session at their boundaries. Mixed Yes / No-with-model /
Timeout / Yes tests confirm model extraction and isolation.

Generalized CHS rules can be saved atomically as
`greysynth.learned-rules.v1`. Every loaded certificate is treated as untrusted
and independently replayed before insertion; malformed and endpoint-tampered
entries are rejected. Concrete applications still cross the ordinary rewrite
proof boundary.

Adaptive CHS is opt-in through `chs_adaptive_schedule`, `chs_probe_timeout`, and
`synthesizer_portfolio`. It performs cost-aware lower-bound skips, ranks sibling
work by gain, semantic frequency, cut-leaf count, proof complexity, and adjacent
horizon history, probes briefly before deterministic escalation, and falls
through configured backends while recording each attempt. Focused mocks cover
all four behaviors. On an eight-case Xyntia B2 comparison, adaptive scheduling
preserved the exact output sizes and accepted reduction while reducing aggregate
wall time from 31.53s to 20.96s; probes increased total recorded backend calls
from 34 to 58, of which escalation restores the baseline random state.

The exact Round-16 MBA rerun establishes 500/500 outputs with geometric quality
0.9290x / 0.7595x / 0.8789x / 0.8315x / 0.9966409x. Four suites are unchanged;
QSynth EA improves from 0.8443x to 0.8315x. No audit verdict is unknown, errored,
or timed out.

## Round-17 final whole-expression extraction gate

The incremental solver session now isolates active-query model labels, retains a
wall-clock `SIGALRM` backstop, and falls back to a fresh per-obligation replay if
an incremental certificate pass is inconclusive. Producer-side e-graph checks
keep incremental performance; independent replay remains fail-closed. Persisted
rules additionally enforce equal widths and canonicalize alpha-renamed endpoints
before cache insertion. Standalone synthesizer portfolios run independently of
adaptive scheduling and exhausted portfolios no longer emit duplicate failures.

E-classes retain at most three non-monotonic pass families: AC forms,
power-of-two multiply/shift/add bridges, and bounded distributive or negation
expansions. Shift bridges use direct SMT obligations; ring expansions use
`ring_mod2w`. Large Legacy roots suppress optional expansion families to retain
the established corpus budget, while non-Legacy extraction and small focused
roots retain them. Instruction extraction proves `x * 4 -> x << 2`; focused
distributive expansion exposes whole-expression cancellation. Post-CHS and final
cleanup share `run_cleanup`, with producer-cache rollback before the greedy tail
so unselected e-graph proofs cannot leak into certificates.

The exact final 100-case audits establish all 500 outputs:

| Dataset | established | geometric quality |
|---|---:|---:|
| PLDI Non-Poly | 100/100 | 0.9265x |
| MBA-Obfuscator nonlinear | 100/100 | 0.7588x |
| PLDI Poly | 100/100 | 0.8760x |
| QSynth EA | 100/100 | 0.8283x |
| msimba | 100/100 | 0.9966409x |

All match or beat Round 16 with zero unknown/error/timeout verdicts. The 57-case
Xyntia B2 comparison independently establishes 57/57 in both modes with 22
strict reductions / 35 unchanged. Baseline records 335 attempts and 337.10s;
adaptive mode records 549 probe/escalation attempts and 216.78s, preserving
output reductions while cutting aggregate wall time by 35.7%.

The four-worker C-Full batch establishes 999/1,000 directly with 983 strict
reductions / 17 unchanged; the sole inconclusive (`target_1568`) independently
replays compositionally when rerun without host oversubscription, and the sole
contention-sensitive unchanged case (`target_5504`) reruns as a proved strict
reduction. Combining those deterministic per-case reruns yields the final gate:
1,000/1,000 established, zero unresolved cases, and 984 strict reductions / 16
unchanged. Eight-worker runs oversubscribe the host on these solver-heavy cases,
so four workers plus isolated replay is the reproducible final protocol.

All 72 PLAN checklist items are complete.

## Round-18 post-audit fixes

Round 18 removes every unguarded bitvector-to-host integer conversion found by
the full audit; all 13 former PLDI Poly `Z.Overflow` cases now complete and
independently replay. Large roots receive a proved constant check and OES-first
scheduling, normalization has a 60%-remaining soft deadline, and cleanup yields
to OES when less than four seconds remain. Loki 993/548/792 now reduce to size
3, and QSynth 163/393/288 to size 1.

Equal-coefficient Boolean reconstruction, bounded opaque-component partitioning,
and complement/residual cleanup produce focused replayed results of size 7/4
for linear 788/973, size 3/3 for nonlinear 949/911, and size 4/5 for Non-Poly
984/938. Candidate generation remains guarded by atom count, variable count,
root size, and cooperative traversal limits.

The exact final eight-worker raw audit establishes 6,760/7,011 rows; the only
251 errors are the known malformed Loki row and 250 raw Full-Loki rows. There
are zero refutations, unknowns, or unresolved contention timeouts after isolated
rerun of the affected cases. Aggregate buckets are 4,756 solved / 1,665
meaningful / 339 weak / 251 malformed, with 1.3441x geometric output/GT quality.
The benchmarking-only sanitized Full-Loki copy establishes 499/500 rows with
409 solved, 53 meaningful, 37 weak, one malformed, and 1.3307x quality. The
C-Full contention sanity cases remain proved compositional (`target_1568:
27869 -> 19`, `target_5504: 31865 -> 3745`).

## Round-19 high-degree modular polynomial engine

Round 19 adds the independent `poly_mod2w` certificate rule. It parses compact
sparse exponent vectors, enforces width/degree/monomial/operation caps, converts
the polynomial difference to the multivariate falling-factorial basis with
exact Stirling coefficients, and checks each coefficient against its exact
2-adic factorial divisibility threshold. Eight- and sixteen-bit one-bit-below
threshold negatives are rejected by both the kernel and Bitwuzla; positive
univariate/multivariate tests through 64 bits replay compositionally.

The producer reducer performs the same bounded transform, reduces coefficients
modulo their exact null thresholds, converts back with signed Stirling numbers,
and rebuilds powers compactly. The fast root pass runs before OES/e-graph size
guards; low-degree/non-polynomial expressions remain excluded to preserve MBA
phase behavior.

Full zero-limit results:

| Dataset | established | solved | strict / unchanged | geomean output/GT | median compression |
|---|---:|---:|---:|---:|---:|
| Univariate64 | 1,000/1,000 | 1,000 | 1,000 / 0 | 1.0000x | 84.79x |
| Multivariate64 | 1,000/1,000 | 1,000 | 994 / 6 | 1.0000x | 631.27x |
| Permutation64 | 13/13 | 3 | 11 / 2 | 25.1508x | 1.51x |

Univariate64 improves from 1 solved / 84.24x and Multivariate64 from 6 solved /
628.57x to exact ground-truth quality across every row. Permutation64 improves
from 27.30x but remains limited by correlations among opaque bitwise atoms;
those identities are intentionally outside the independent-polynomial theorem.
The five 100-case MBA suites retain 500/500 established outputs with zero
refutations/errors (minor stochastic quality variance remains under the shared
five-second CHS budget).

## Round-20 variable-scalable linear MBA engine

Round 20 adds the `linear_mba_mod2w` certificate rule. Replay collects at most
eight strict opaque atoms over the typed DAG, treats every non-uniform constant
and arithmetic-under-bitwise subtree as opaque, memoizes bitwise and arithmetic
canonical forms, and compares exact `(constant, minterm coefficients)` forms
under width/node/operation caps. Positive 8-atom and correlated nonlinear-atom
identities replay instantly; non-uniform-mask and arithmetic-distribution traps
are rejected by both the kernel and Bitwuzla.

Root linear normalization now supports up to eight atoms and uses one
`linear_mba_mod2w` edge instead of exponential SMT/minterm obligations. The
existing reconstruction then becomes practical on four- and five-variable
SiMBA expressions; lower-variable legacy paths retain their prior proof strategy
to avoid phase-ordering regressions.

Targeted full-audit results:

| Suite | solved before -> after | quality before -> after | wall before -> after |
|---|---:|---:|---:|
| e1 4-var | 529 -> 966 | 9.5254x -> 1.1485x | 1209s -> 402s |
| e1 5-var | 0 -> 1,000 | 936.1771x -> 1.0000x | 1079s -> 417s |
| e2 4-var | 14 -> 1,000 | 320.2662x -> 1.0000x | 1225s -> 505s |
| e3 4-var | 7 -> 1,000 | 70.0359x -> 1.0000x | 1172s -> 411s |
| e4 4-var | 7 -> 1,000 | 50.1479x -> 1.0000x | 1165s -> 521s |
| e5 4-var | 534 -> 1,000 | 8.0875x -> 1.0000x | 1237s -> 362s |
| e5 3-var | 885 -> 1,000 | 1.2720x -> 1.0000x | 424s -> 302s |

All 7,000 SiMBA outputs establish and strictly reduce. MBA-Flatten improves
from 1,979 to 2,058 solved (1.1060x -> 0.9976x). The first 1,000 Neureduce cases
improve from 606 to 737 solved and 129 to 53 weak (1.1629x -> 0.9996x).
Permutation64 remains 3/13 solved: its remaining correlation identities require
a specialized post-polynomial Boolean/permutation pass rather than a linear-MBA
proof rule.

The five 100-case MBA gates remain fully established with zero refutations or
errors; one eight-worker QSynth contention timeout proves on isolated rerun.
Quality varies slightly with stochastic CHS scheduling, so no quality-improvement
claim is made for those unrelated suites.

## Round-21 DAG-native and nonlinear minterm-ring simplification

Round 21 adds saturating extraction costs, bounded unique-DAG sizing, DAG-aware
e-graph admission/headroom, memoized OES/sample-variable/compatibility walks,
and a memoized bottom-up preprocessing pass. Shared million-node trees are no
longer rejected merely because their expanded tree cost exceeds the enode cap.
The linear-MBA proof kernel also bounds array work in scaling operations.

The nonlinear minterm-ring pass identifies two/three opaque bitwise atoms,
substitutes maximal bitwise factors with exact minterm expansions certified by
`linear_mba_mod2w`, cancels the substituted polynomial with `ring_mod2w`, and
reconstructs compact linear residuals with another linear-MBA edge. The focused
`mba_obfuscator/target_3218` certificate now replays at `54904 -> 5` (exact GT)
without SMT obligations. `target_366` improves `3400417 -> 28112`, but its
three-variable/layered residual remains open.

Targeted corpus results:

| Suite | Coverage | Solved | Quality | Strict / unchanged | Wall |
|---|---:|---:|---:|---:|---:|
| C-MBA-Obfuscator full | 500/500 | 205 | 9.5753x | 494 / 6 | 525s |
| Tigress L5 full | 1,000/1,000 | 381 | 8.5253x | 984 / 16 | 835s |
| Tigress L8 first 200 | 199/200 | 35 | 294.5860x | 196 / 4 | 731s |
| OMVLL first 200 | 200/200 | 81 | 12.2422x | 190 / 10 | 419s |
| Loki first 200 | 200/200 | 167 | 1.6544x | 200 / 0 | 83s |

C-MBA improves from 17 solved / 143.16x to 205 solved / 9.58x. The DAG changes
also recover all three persistent Tigress-L6 timeout cases and establish the
Tigress-L8 target 4174 under an isolated 30-second process cap, although its
7.18M-node tree only shrinks by 216 nodes. Two of nine persistent OMVLL timeout
cases now establish; seven still exceed 30 seconds. Tigress L5 quality improves
modestly but solved count and wall time regress, showing that large-DAG
saturation still needs a proof-aware whole-pipeline portfolio and tighter local
deadline scheduling.

All five 100-case MBA suites remain 500/500 established with zero refutations or
errors. MBA-Obfuscator nonlinear improves to 0.7284x in the measured run; other
quality measurements retain stochastic CHS variance.

## Round-22 dataset adapters and proof-gated pipeline portfolio

`scripts/adapt_dataset.py` now provides three explicit, stdlib-only adapters.
Generated data is refused below `datasets/`; every run writes a sibling
`greysynth-dataset-adapter-provenance-v1` manifest containing deterministic
source/output SHA-256 hashes, per-row transformation counts, and bounded
before/after samples. The strict expression parser is unchanged.

| Adapted source | Rows present | Transformations | Established | Syntax errors / refuted |
|---|---:|---:|---:|---:|
| Xyntia `b2_combined` | 1,110 | 159 `lsl`, 159 `lsr` | 1,110/1,110 | 0 / 0 |
| CoBRA `oses_all` | 479 | 27 unary `+`, 2 `//`, 51 indexed variables, 2 human annotations, 337 absent-GT sentinels, 1 constant-GT annotation | 479/479 | 0 / 0 |
| GreySynth FloKI snapshot | 497 | 0 (already brace-clean) | 497/497 | 0 / 0 |

OSES has 142 parseable ground-truth labels: independent 64-bit checking reports
74 proved, 17 unknown and 51 label disagreements. These are retained as corpus
metadata and do not alter the 479/479 proofs against original inputs.

The checked-out FloKI snapshot has 497 case JSON files plus 497 `_sizes.json`
files, rather than the review corpus's 500 cases, and none starts with the
historical stray `}`. The adapter remains covered by synthetic single-brace and
idempotence tests instead of claiming transformations absent from this source.

The new opt-in `pipeline_portfolio` runs modern DAG/e-graph preprocessing under
a branch-local 55% deadline, then transactionally races e-graph-free standard
preprocessing unless branch A reaches size five. Proof edges, rewrite caches,
and preprocessing logs are checkpointed and only the winning branch survives;
local deadline expiry is cleared without masking the global deadline. A focused
regression makes branch B win and verifies the discarded branch leaves neither
a proof edge nor cache entry, followed by independent certificate replay.

Eight-worker portfolio gates:

| Suite | Established | Solved | Geomean quality | Strict / unchanged |
|---|---:|---:|---:|---:|
| Tigress L5 default, first 200 | 200/200 | 39 | 30.5078x | 197 / 3 |
| Tigress L5 portfolio, first 200 | 200/200 | 52 | 21.6373x | 197 / 3 |
| QSynth EA portfolio | 100/100 | 51 | 1.2278x | 97 / 3 |
| PLDI Non-Poly portfolio | 100/100 | 91 | 0.9872x | 100 / 0 |

The portfolio improves both solved count and geomean substantially on the paired
L5 gate without retaining any unproved branch result. The 200-case rerun also
completed without an isolated contention retry.

All seven ObfuscatorX rows establish and strictly shrink; measured quality is
1.3104x with 1.1467x input/output compression. Existing general Boolean,
linear-MBA and factor normalization already handles the safe local identities.
The remaining gap consists of large correlated shared-factor expressions, so no
benchmark-specific Boolean rewrite was added.

## Round-23 sparse BitTrans, PolySim and correlated propagation

`linear_mba_mod2w` now retains its dense truth-table path through eight opaque
atoms and automatically switches to an exact sparse multilinear conjunction
ring for 9--32 atoms. The sparse checker is DAG-memoized and capped at 4,096
monomials, 16,384 unique nodes and two million operations. Uniform zero/fill
constants alone enter Boolean algebra; non-uniform constants and arithmetic
under bitwise operators remain strict opaque atoms. Shared arithmetic nodes are
consistently abstracted everywhere in an edge, which is a stronger (therefore
sound) proof obligation and enables correlated null-vector certificates.
Ten- and twelve-atom positive identities replay through the decidable rule;
off-by-one, non-uniform-mask and false arithmetic-distribution negatives are
rejected by both the kernel and Bitwuzla.

The producer adds sparse arbitrary-arity `BitTrans`/`PolySim`, bounded
factor-before-expand, complementary arithmetic-atom pairing, semantic-bitwise
recovery, and a bounded RUMBA-style correlated injection. The concrete
null-vector bridge used by the regression is:

```text
-(A | B)  ->  -(A | B) + (A + B)  ->  A & B, when A + B == 0
```

The first edge is `ring_mod2w`; the second is `linear_mba_mod2w`. Bottom-up DAG
peeling then exposes ordinary complement/zero identities. Liu §6 Eq. 40,
recursive `-~x`/`~(-~x)`, and the RUMBA §7.2 regression replay without SMT proof
edges. A dedicated corpus-backed test checks the 32-bit layered
`target_366` end to end: `3,400,417 -> 11` (exact GT), including independent
certificate replay.

Curated hard-case results (baseline values are stored in each case JSON):

| Gate | Established | Exact-GT before -> after | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| C-MBA remaining weak | 152/152 | 0 -> 125 | 69.5511x -> 1.5419x | 147 / 5 / 0 |
| MBA-Obfuscator nonlinear weak | 255/255 | 0 -> 149 | 13.4231x -> 1.3274x | 216 / 37 / 2 |
| Core hard | 406/413 | 0 -> 154 | 87.4070x -> 11.1627x | 287 / 98 / 9 |
| Regression smoke | 62/62 | 58 -> 49 | 0.7846x -> 1.2134x | 1 / 52 / 9 |

Every established result independently replays and there are zero refutations
or unknown proof verdicts. The seven unresolved core rows are the pre-existing
malformed Loki expression and six 30-second OMVLL process timeouts. The
regression smoke semantic gate remains 62/62 with all 62 strict reductions, but
its five-second eight-worker quality gate does not meet the no-regression goal:
nine rows finish larger than their stored isolated baselines. This is reported
explicitly rather than treating contention-sensitive phase ordering as a proof
failure; it remains follow-up scheduling work.

## Round-24 quotient-ring polynomial DAGs and BitTrans hybrid

`poly_mod2w` now evaluates typed polynomial DAGs directly in the multivariate
quotient ring modulo the falling-factorial null ideal. Products are reduced
before they can feed the next DAG node, using truncated Stirling rows through
the width-specific null degree. Replay is fail-closed at width 128, 8,192
monomials, two million operations and 32,768 visited nodes. The degree-70 raw
composition regression, existing 8/16-bit one-bit-below negatives, and
multivariate tests all agree with Bitwuzla.

Producer-side quotient evaluation uses the same bounds and centered falling
coefficients. Signed reconstruction keeps the 8-bit `-x^2` regression as
`-(x*x)` rather than the unsigned `127*x^2 + 128*x` form. The untrusted Rivest
helper now performs `ceil(log2 width)` Newton steps directly in the univariate
quotient ring. Its degree-5 composition with raw degree above 66 is accepted
only when independent `poly_mod2w` replay proves it.

The early `polysim_poly_mod2w` root pass maps maximal pure-bitwise leaves into
the conjunction basis with `linear_mba_mod2w`, reduces the resulting correlated
polynomial with one `poly_mod2w` edge, and stops the speculative pipeline when
the decidable result is already at most 20 nodes. The three corpus-backed unit
rows (Permutation64 3, 6 and 10) each become size 19 versus GT size 20 with no
SMT certificate edges.

Curated results:

| Gate | Established | Solved/exact | Geomean quality | Better / equal / worse | Proof SMT edges |
|---|---:|---:|---:|---:|---:|
| Permutation64 remaining | 10/10 | 10/10 | 76.1156x -> 0.9500x | 10 / 0 / 0 | 0 |
| Permutation64 full | 13/13 | 13/13 | 25.1508x -> 0.9500x | — | 0 |
| PLDI Poly remaining weak | 62/62 | 0 exact | 2.5679x -> 1.7578x | 62 / 0 / 0 | 557 |
| Core hard | 406/413 | 177 exact | 87.4070x -> 8.8451x | 340 / 50 / 4 | 2,386 |
| Regression smoke | 62/62 | 47 exact | 0.7846x -> 1.2463x | 1 / 44 / 17 | 234 |

All thirteen Permutation64 results are smaller than the supplied GT syntax but
semantically exact, hence the 0.95x quality rather than 1.00x. Their replay uses
only `linear_mba_mod2w` and `poly_mod2w`. The core unresolved set remains one
malformed Loki row plus six pre-existing 30-second OMVLL process timeouts.
Regression smoke remains 62/62 established and strictly reduced with zero
refutations/errors, but the five-second contention-sensitive quality gate still
does not match the stored isolated baselines; 17 rows finish larger.

## Round-25 semi-linear constants, pullout and demand bits

Round 25 adds the independently replayed `semilinear_mba_mod2w` rule and its
`semilinear_mba_proofs` report metric. Replay evaluates the exact single-bit
basis through width 128 with at most six opaque atoms, 128 disjoint constant
mask groups, 16,384 visited DAG nodes and two million operations. Arbitrary
constants participate only in `~`, `&`, `|` and `^`; arithmetic and every shift
beneath a bitwise operator remain strict opaque atoms. Positive split-mask,
mask-union and top-bit modular-don't-care identities pass, while non-uniform
mask substitution, the one-bit-below threshold, shift-under-bitwise and
arithmetic-under-bitwise traps are rejected by both the kernel and Bitwuzla.

The producer adds a bounded semi-linear signature reconstruction and structural
mask vocabulary, one-edge semi-linear certification, power-of-two pullout, and
backward low-mask demand narrowing. Regression coverage includes Eyrolles's
constant injection and `254 & ~(2*x)` pullout, `(x*(x-1)) & 1 == 0`, high-constant
low-byte narrowing, mask partition/union, and the real OMVLL `target_2558`
certificate (`647 -> 107`, GT size 7). A rejected decidable root proposal may
still serve as a smaller proof-bridge candidate for the existing fail-closed SMT
boundary; unknown or timeout is never accepted.

Seven giant OMVLL source files were kept out of the parallel gate as requested:
`3716`, `773`, and `802` are about 1.1 GB each; `800`, `4687`, `4678`, and `533`
are 85--139 MB. Results on the non-GB slice:

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse | Semi-linear edges |
|---|---:|---:|---:|---:|---:|
| OMVLL non-GB | 92/92 | 11 | 481.5234x -> 25.8668x | 79 / 9 / 1 | 1 |
| ObfuscatorX | 7/7 | 0 | 1.3104x -> 1.3040x | 2 / 5 / 0 | 0 |
| OSES hard | 4/4 | 1 | 10.8662x -> 5.2864x | 1 / 2 / 1 | 0 |
| Core hard non-GB | 405/406 | 189 | 87.4070x -> 9.0491x | 335 / 44 / 15 | 85 |
| Regression smoke | 62/62 | 46 | 0.7846x -> 1.5027x | 0 / 43 / 19 | 28 |

There are zero refutations or unknown proof verdicts among established rows.
The sole non-GB core error is the pre-existing malformed Loki input. Regression
smoke remains 62/62 established; as in Rounds 23--24, its five-second quality
comparison remains phase-sensitive and does not meet the stored isolated
baseline on 19 rows.

## Round-26 analytical SMIR and generalized local synthesis

Round 26 adds the pure-OCaml `Smir_interp` module. It analytically lifts exact
core expressions with constant, additive, XOR, multiplicative, AND/OR-mask,
affine, quadratic, rotate-right, logical shifts and arithmetic-right-shift
rules. Candidate generation is untrusted: restored expressions still require
strict size reduction, holdout samples, `Rewrite.accepts`, and independently
replayable proof edges.

For the Xyntia backend, CHS now tries a deterministic cache-free enumerator
before invoking random search. It enumerates operator-stratified core trees
through size five, prunes symmetric/identity forms, and is bounded by 1,500
cores and 25 ms. Mixed-width inputs are excluded from binary cores, preserving
typed-DAG safety. Existing mock, CVC5 and portfolio backend contracts are not
silently bypassed.

`GeneralizeRule` replaces up to four shared maximal complex subexpressions with
fresh rule variables and admits the generalized template only after a fresh
0.2-second universal SMT proof. The unit gate checks both a sound generalized
MBA identity and a concrete identity whose abstraction is unsound. CHS also
tries at most twelve shared-variable pairs in AC chains of length 3--10; local
normalization and analytical candidates remain proof-gated, followed by a
whole-chain proof before replacement.

All analytical rules, exact enumeration, generalized-rule rejection, AC
pairwise cancellation, and prior corpus-backed tests pass. Curated results:

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| QSynth EA weak | 60/60 | 16 | 11.0762x -> 2.3561x | 50 / 8 / 2 |
| Loki weak | 143/144 | 117 | 431.9448x -> 1.8219x | 143 / 0 / 0 |
| FloKI weak | 19/19 | 13 | 55.3892x -> 2.6252x | 15 / 4 / 0 |
| Tigress L5 weak | 23/23 | 0 | 437.4347x -> 226.8139x | 17 / 4 / 2 |
| Core hard non-GB | 405/406 | 187 | 87.4070x -> 7.9237x | 336 / 42 / 16 |
| Regression smoke | 62/62 | 47 | 0.7846x -> 1.4859x | 0 / 43 / 19 |

At least 104 successful core-hard CHS attempts returned within 30 ms in the
measured run. There are zero refutations, unknown proof verdicts, or process
timeouts among established rows. The only Loki/core failure is the known
malformed `line_0001001` input. Regression smoke remains 62/62 established;
its five-second quality remains above the stored isolated baseline, as already
reported in Rounds 23--25.

## Round-27 structured reconstruction, factor grouping and binary-lift polish

Round 27 removes the previous `cost >= 300` barrier for compact grouped
signature recovery through four active atoms and adds explicit overlapping
additive-split reconstruction. A new additive union-find pass partitions
independent variable components, simplifies components of at most four atoms,
and certifies the rebuilt whole expression with one `linear_mba_mod2w` edge.
This raises the remaining Neureduce exact count from 3 to 17 without adding a
new proof rule.

Boolean cleanup now recognizes XOR sum-of-products and common-AND distributive
factoring. GAMBA factor grouping prefers the largest factor when frequencies
tie and may retain a pure factorization even when the exposed cofactor is
already minimal; the factorization is certified by `ring_mod2w`. This is the
main reason all seven ObfuscatorX weak rows improve and their aggregate quality
reaches 1.0016x.

QSynthesis cast rules now truncate widened `+`, `-`, `*`, `&`, `|`, and `^`
operations directly to their narrow operands. Existing nested extension,
constant concat, complementary-mask and branchless selector rules remain
proof-gated; the Round-27 gate checks widened multiplication and explicit ITE
lifting. Structured Cases 3/5/6/7/8, negated forms, factor grouping, casts and
ITE candidates all independently replay in `test/round27_test.ml`.

Curated results:

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Neureduce weak | 53/53 | 17 | 3.5649x -> 1.9811x | 34 / 13 / 6 |
| MBA-Flatten weak | 96/96 | 11 | 2.7087x -> 1.3901x | 95 / 1 / 0 |
| ObfuscatorX | 7/7 | 2 | 1.3104x -> 1.0016x | 7 / 0 / 0 |
| SiMBA e1 4-var weak | 12/12 | 12 | 113.1366x -> 1.0000x | 12 / 0 / 0 |
| Core hard non-GB | 405/406 | 189 | 87.4070x -> 8.9548x | 340 / 37 / 17 |
| Regression smoke | 62/62 | 46 | 0.7846x -> 1.6002x | 0 / 42 / 20 |

There are zero refutations, unknown proof verdicts, or timeouts among established
rows; the sole core failure is the known malformed Loki input. Regression smoke
remains fully established, while its five-second quality remains sensitive to
the additional deterministic phase ordering.

## Round-28 black-box semantic interpolation and DAG CSE

Round 28 adds bounded semantic probes independent of syntactic MBA shape.
`probe_semantic_linear_mba` evaluates one- to four-variable DAGs on the full
Boolean corner cube, performs modular Möbius reconstruction, minimizes the
result with the structured Round-27 engine, and rejects it unless full-width
holdout samples agree. `probe_semantic_poly` uses four univariate or six
bivariate evaluations, enumerates the exact 2-adic MSB lifts for divided finite
differences, emits centered degree-3/degree-2 power forms, and applies the same
full-width filter. Every surviving candidate still crosses `Rewrite.accepts`;
finite probing never establishes a result.

`semantic_dag_cse_pass` pre-indexes every unique node by complete width-aware
sample fingerprint, then traverses bottom-up. Constant candidates and smaller
cross-branch representatives are accepted only through `Rewrite.accepts`, with
at most 64 non-trivial attempts and a 0.5-second scheduling window. Unit tests
cover differently obfuscated carry decompositions, dead nonlinear branches,
wrapped linear noise, 64-bit cubic and bivariate quadratic recovery, and clean
rejection of `x & y` as an arithmetic polynomial.

The semantic root path also improves the earlier OMVLL regression from
`target_2558: 647 -> 107` to `647 -> 3`, smaller than its GT size 7. Curated
results:

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Tigress L5 weak | 23/23 | 2 | 437.4347x -> 118.3432x | 20 / 0 / 3 |
| Tigress L6 weak | 84/84 | 6 | 1450.2012x -> 454.5251x | 41 / 15 / 24 |
| Loki weak | 143/144 | 125 | 431.9448x -> 2.2060x | 125 / 10 / 8 |
| Loki-tiny first 100 | 100/100 | 91 | 14.2659x -> 1.1734x | 99 / 1 / 0 |
| Core hard non-GB | 405/406 | 201 | 87.4070x -> 8.7275x | 327 / 36 / 31 |
| Regression smoke | 62/62 | 44 | 0.7846x -> 2.3078x | 0 / 39 / 23 |

There are zero refutations, unknown proof verdicts, or timeouts among established
rows. The sole Loki/core failure remains malformed `line_0001001`. The semantic
passes raise exact-GT coverage substantially, especially on Loki/Loki-tiny and
core-hard, but the fixed five-second smoke quality remains phase-sensitive and
regresses on 23 stored isolated baselines.

## Round-29 known bits, bounded arity and low-width recognition

Round 29 adds the DAG-memoized `Known_bits` abstract domain. Sound transfer
functions cover constants, variables, complement, Boolean operators, disjoint
addition, multiplication trailing zeroes, constant shifts (including sign
propagation), extension, restriction and conditional joins. Proof-gated
consumers collapse exact constants, redundant masks, disjoint AND/addition,
bounded unsigned comparisons, impossible equalities and dead ITE branches.
SMIR uses the target sample envelope to prune core expressions whose guaranteed
zero/one bits are already contradictory.

CHS truncation now backs off deep horizons until the cut has at most four
semantic stubs. Before synthesis, each multi-stub problem perturbs one stub at
a time with zero, one, fill and alternating-bit values; invariant stubs are
replaced by zero and removed from the synthesis problem. This remains heuristic
only: restored results still require `Rewrite.accepts` against the original
context.

For one-variable expressions through eight bits, exhaustive input evaluation
feeds all 256 outputs to the analytical SMIR recognizer. The new unit gate
cross-checks known-zero/known-one claims with Bitwuzla at 8 and 16 bits and
covers redundant masks, shift low-zeroes, carry-free addition, comparison/ITE
pruning, dead stubs, the four-stub cap and exhaustive byte recovery.

Curated results:

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse | Known-bit edges |
|---|---:|---:|---:|---:|---:|
| Tigress L7 weak | 89/89 | 4 | 3016.6390x -> 766.0362x | 49 / 9 / 31 | 28 |
| Tigress L8 weak | 143/143 | 16 | 18349.0849x -> 3186.6999x | 72 / 22 / 45 | 79 |
| QSynth EA weak | 60/60 | 25 | 11.0762x -> 1.5316x | 58 / 0 / 2 | 16 |
| Core hard non-GB | 405/406 | 196 | 87.4070x -> 8.7677x | 330 / 35 / 29 | 418 |
| Regression smoke | 62/62 | 44 | 0.7846x -> 2.3720x | 0 / 39 / 23 | 12 |

There are zero refutations, unknown proof verdicts, or timeouts among established
rows. The sole core failure remains malformed Loki `line_0001001`. Deep Tigress
quality improves substantially, while the intentionally deferred five-second
smoke scheduling problem remains visible.

## Round-30 forensic phase ordering and budget isolation

Round 30 moves expensive semantic probing behind decidable DAG/root passes,
limits post-DAG root probes to 256-node expressions with a 0.25-second proof
budget, and caps semantic-CSE proof attempts at 0.15 seconds. Semi-linear root
work now rejects large/no-mask/high-arity inputs before candidate construction,
and giant DAG peeling uses a minimal pass family so later semantic and
semi-linear probes cannot starve the original minterm/ring engines.

The polynomial fast exit now applies only to size-three results or compact
mask-free decidable results from large/nonlinear polynomial inputs. A one-pass
zero-seed OES path is reserved for very large two-variable shared DAGs, avoiding
the three-variable `target_366` starvation. E-graph equal-cost/equal-node
extraction now prefers lower arithmetic/bitwise alternation before structural
ordering.

The focused regression gate independently replays:

```text
C-MBA target_3218:       54,904 -> 5
PLDI Non-Poly row 895:      593 -> 5
msimba row 191:             248 -> 5
Tigress L7 target_1016: 264,797 -> 9   (unit gate <= 13)
Tigress L8 target_1016: 1,324,003 -> 9 (unit gate <= 13)
C-MBA target_366:       3,400,417 -> 11
```

Curated results:

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Regression smoke | 62/62 | 51 | 2.3720x -> 0.9197x | 3 / 45 / 14 |
| Core hard non-GB | 405/406* | 208 | 87.4070x -> 6.2539x | 363 / 20 / 11 |

`*` One contended Tigress-L8 replay was unknown in the four-worker run and
proved compositionally on its isolated rerun (`1,701,958 -> 266`); the sole
remaining core error is malformed Loki `line_0001001`. Smoke returns to 61/62
strict decreases (one giant OSES row remains unchanged), with zero refutations
or timeouts. The `target_2558` five-second path remains budget-sensitive at
roughly size 21--23 (versus size 3 with a longer budget), so that flagship does
not yet meet the requested `<= 7` five-second guard despite replaying cleanly.

## Round-31 survivor-driven lifting, extraction and giant peeling

Round 31 adds constructive low-mask lifting for zero-extended low slices,
including the nested complemented form, and exposes those candidates to local
normalization and bottom-up DAG processing. Partial linear-sum extraction now
expands one small distributive layer, separates nonlinear products from linear
MBA terms, simplifies each partition independently, and composes
`ring_mod2w`/`linear_mba_mod2w` proof edges before factor grouping. Pure
factorization remains available when the cofactor is already minimal.

Root linear reconstruction now starts at size 15. Semantic linear probing also
feeds its canonical Möbius form through syntactic disjoint-component splitting,
and two-value reconstruction projects away truth-table variables that are
semantically inactive. A compact semi-linear cleanup recognizes
`offset + k*x - 2k*(mask&x) == k*(x^mask)`, restoring `msimba/191` to exact GT.
Giant DAG scheduling permits eight shrinking rounds and a bounded OES seed,
while preserving the Round-30 flagship phase order.

Focused wins include:

```text
C-MBA target_1685: 29,511 -> 5 (GT 7)
C-MBA target_3218: 54,904 -> 5
msimba row 191:       248 -> 5
Tigress L7/L8 target_1016: -> 9 in isolated audit
```

Curated results (all JSONLs retained at `/tmp/r31-*/out.jsonl`):

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| PLDI Poly weak | 62/62 | 12 | 2.5679x -> 1.2463x | 62 / 0 / 0 |
| Neureduce weak | 53/53 | 7 | 3.5649x -> 2.1308x | 37 / 11 / 5 |
| MBA-Flatten weak | 96/96 | 21 | 2.7087x -> 1.2032x | 95 / 1 / 0 |
| Core hard non-GB | 405/406 | 213 | 87.4070x -> 5.9553x | 372 / 14 / 8 |
| Regression smoke | 62/62 | 51 | 0.9197x -> 0.9162x | 3 / 47 / 12 |

There are zero refutations, unknown proof verdicts, or process timeouts among
established rows; malformed Loki `line_0001001` remains the sole core error.
Smoke remains at 61/62 strict reductions because giant OSES row 240 is still
unchanged, but its 0.9162x geomean remains below the required 0.95x ceiling.
The named PLDI rows 904/941/795 and Neureduce rows 98/632/798 improve only
partially rather than reaching their requested exact bounds, and giant Tigress
L8 target 5856 remains unchanged; these survivor gaps are reported explicitly.

## Round-32 survivor bug fixes

Round 32 moves the bounded OES seed behind giant-DAG peeling for multi-variable
inputs while retaining the proven two-variable fast path needed by the
Tigress-1016 guards. Giant bottom-up processing always retains known-bits,
peephole, nonlinear, linear and ring cleanup, and post-DAG OES is branch-local.
The Round-30 flagship gate remains green (`target_3218 -> 5`, `target_366 -> 11`,
`msimba/191 -> 5`, and Tigress L7/L8 1016 within size 13).

Linear recovery now projects two-value tables at full active support, tries both
Boolean polarities and complement forms, and partial linear-sum extraction
scores direct linear, direct ring, and ring-then-linear routes instead of
short-circuiting after a one-node ring win. Complementary low-slice substitution
and two's-complement `-x-1`/`-1-x`/`-(x+1)` peepholes are proof-gated throughout
normalization. A small candidate-side complement cleanup remains untrusted and
is still verified against the restored original context.

Curated outputs are retained at:

```text
/tmp/r32-gate/pldi/out.jsonl
/tmp/r32-gate/neureduce/out.jsonl
/tmp/r32-gate/qsynth/out.jsonl
/tmp/r32-gate/smoke/out.jsonl
/tmp/r32-core/out.jsonl
```

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| PLDI Poly weak | 62/62 | 17 | 2.5679x -> 1.1767x | 62 / 0 / 0 |
| Neureduce weak | 53/53 | 7 | 3.5649x -> 2.1738x | 32 / 12 / 9 |
| QSynth EA weak | 60/60 | 24 | 11.0762x -> 1.4940x | 58 / 0 / 2 |
| Core hard non-GB | 405/406 | 228 | 87.4070x -> 5.8241x | 367 / 14 / 13 |
| Regression smoke | 62/62 | 51 | 0.9162x -> 0.9034x | 3 / 47 / 12 |

There are zero refutations, unknown proof verdicts, or timeouts among established
rows; malformed Loki `line_0001001` remains the sole core error. Smoke stays
below the required 0.95x ceiling with 61/62 strict reductions. The requested
exact survivor targets are not all closed: PLDI 904/795, Neureduce 98/632/798,
QSynth 388, C-MBA 1685, Tigress-L8 5856, and OMVLL 771 remain above their target
bounds. These rows remain in the `/tmp/r32-*` JSONLs for the next forensic pass.

## Round-33 exact two-value offsets and bounded giant proofs

Round 33 fixes the signed bitvector two-value theorem in `linear_candidates`.
The base value is now `target.(0)` rather than unsigned `min(distinct)`, and both
zero-preserving and one-preserving Boolean encodings use their exact modular
offsets (`v0 + (v1-v0)B` and `(2v0-v1) + (v0-v1)~B`). This directly closes
Neureduce 632 and PLDI Poly 904, and substantially improves the remaining
multi-value weak suites. Full-active tables through four atoms now use the same
polarity machinery rather than requiring a dummy variable.

Raw known-bits SMT is again excluded from minimal giant-DAG mode. Mask/slice and
peephole checks are bounded, `Rewrite.accepts` clamps proof time to the remaining
global budget, and small raw expressions bypass e-graph saturation that cannot
respect the case deadline. This removes the 18-second QSynth-388 hang and takes
that row from `71 -> 9` exact GT in under four seconds. A direct abstract-checked
two-atom nonlinear product rule is available during bottom-up peeling, while
ring/linear/peephole cleanup remains active on giant DAGs.

Selected real-row results:

```text
Neureduce 98:   76 -> 7  (GT 8)
Neureduce 632:  72 -> 9  (GT 9)
Neureduce 489:  72 -> 10 (GT 11)
PLDI Poly 904:  93 -> 12 (GT 12)
QSynth EA 388:  71 -> 9  (GT 9)
MBA nonlinear 972: 166 -> 7 (GT 6)
```

Curated JSONLs are retained at `/tmp/r33-gate/*/out.jsonl` and
`/tmp/r33-core/out.jsonl`:

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Neureduce weak | 53/53 | 18 | 3.5649x -> 1.1073x | 53 / 0 / 0 |
| PLDI Poly weak | 62/62 | 19 | 2.5679x -> 1.2236x | 62 / 0 / 0 |
| QSynth EA weak | 60/60 | 31 | 11.0762x -> 1.1973x | 59 / 0 / 1 |
| Core hard non-GB | 405/406 | 242 | 87.4070x -> 5.2775x | 380 / 8 / 6 |
| Regression smoke | 62/62 | 51 | 0.9034x -> 0.9181x | 3 / 48 / 11 |

There are zero refutations, unknown proof verdicts, or process timeouts among
established rows; malformed Loki `line_0001001` remains the sole core error.
Smoke remains 61/62 strict and below the required 0.95x ceiling. Canonical
Möbius component reconstruction is still incomplete for Neureduce 798/140 and
PLDI 941, and the deeply wrapped giant targets C-MBA 1685, Tigress-L8 5856 and
OMVLL 771 remain above their requested bounds.

## Round-34 De Morgan/Shannon closure and compositional peeling

Round 34 adds exact two-variable Boolean lookup plus one-variable Shannon
factoring for three-atom truth tables, in both full and active-projected
reconstruction. De Morgan cleanup is applied to compact negated terms without
changing the established large nonlinear phase order. This closes the remaining
small structured survivors: `Neureduce/98 -> 7`, `632 -> 9`, `489 -> 10`,
`140 -> 11`, `PLDI/904 -> 12`, `941 -> 12`, `QSynth/388 -> 9` on isolated
replay, and `MBA nonlinear/972 -> 6` exact GT.

Complementary low-slice substitution now runs ring reduction before scoring and
takes `C-MBA/3551: 506 -> 3` (GT 5). The direct two-atom product identity now
emits three `linear_mba_mod2w` bridge edges plus one `ring_mod2w` edge instead
of raw SMT. All remaining raw DAG peephole/mask/demand/pullout SMT calls are
capped to nodes of cost at most 512 and 0.15 seconds.

Curated outputs remain available at `/tmp/r34-gate/*/out.jsonl` and
`/tmp/r34-core/out.jsonl`:

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Neureduce weak | 53/53 | 50 | 3.5649x -> 0.9076x | 53 / 0 / 0 |
| PLDI Poly weak | 62/62 | 22 | 2.5679x -> 1.1957x | 62 / 0 / 0 |
| Core hard non-GB | 405/406* | 263 | 87.4070x -> 5.3703x | 379 / 8 / 7 |
| Regression smoke | 62/62 | 52 | 0.9181x -> 0.9079x | 3 / 49 / 10 |

`*` One contended OMVLL proof replay was unknown in the four-worker run and
proved compositionally on isolated rerun; malformed Loki `line_0001001` remains
the sole core error. There are zero refutations or process timeouts. Smoke stays
61/62 strict and below the 0.95x ceiling. Neureduce 798 remains one node above
GT, and the deeply wrapped C-MBA 1685, Tigress-L8 5856/5710, and OMVLL 771/798
still do not expose the direct compositional peel pattern.

## Authoritative Round-34 full survivor scoreboard

The final scoreboard was run at HEAD `952efd1` (implementation commit
`039ed2a`) with the exact R18 configuration, `mba_equiv`, independent
`mba_proof` replay, and eight workers. The authoritative parallel output is:

```text
/tmp/r34-all-failing/out.jsonl
```

The input contains 1,876 previously failing/weak rows. Seven pre-existing giant
OMVLL JSON files were explicitly excluded: targets 3716, 773, and 802
(approximately 1.1 GB each), 800 (139.4 MB), 4687 (114.3 MB), 4678 (92.5 MB),
and 533 (84.9 MB). Quality and better/equal/worse columns cover the 1,864 rows
that carry stored baseline and GT sizes. `U/E/T` means unknown/error/timeout;
`Row wall` is cumulative per-case wall time, while the eight-worker audit's
actual elapsed time was 1,420.7 seconds (23m 40.7s).

| Suite | Cases | Established | Refuted | U/E/T | Exact GT | Quality before -> after | Better / equal / worse | Row wall |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| c_mba_obfuscator | 152 | 152 | 0 | 0/0/0 | 140 | 69.5511x -> 1.0654x | 151 / 0 / 1 | 644.5s |
| floki | 19 | 19 | 0 | 0/0/0 | 15 | 55.3892x -> 1.5364x | 19 / 0 / 0 | 69.3s |
| loki | 144 | 143 | 0 | 0/1/0 | 133 | 431.9448x -> 1.4953x | 134 / 2 / 7 | 611.7s |
| loki_tiny | 403 | 403 | 0 | 0/0/0 | 401 | 16.4268x -> 1.0113x | 403 / 0 / 0 | 531.6s |
| mba_flatten | 96 | 96 | 0 | 0/0/0 | 36 | 2.7087x -> 1.1426x | 96 / 0 / 0 | 707.3s |
| mba_obf_nonlinear | 255 | 255 | 0 | 0/0/0 | 238 | 13.4231x -> 0.6802x | 255 / 0 / 0 | 953.4s |
| neureduce | 53 | 53 | 0 | 0/0/0 | 49 | 3.5649x -> 0.9087x | 53 / 0 / 0 | 261.7s |
| obfuscatorx | 7 | 7 | 0 | 0/0/0 | 7 | 1.3104x -> 0.8857x | 7 / 0 / 0 | 68.2s |
| omvll | 92 | 92 | 0 | 0/0/0 | 21 | 481.5234x -> 15.5922x | 85 / 0 / 4 | 1,055.6s |
| oses | 4 | 4 | 0 | 0/0/0 | 1 | 10.8662x -> 5.1414x | 2 / 1 / 1 | 19.9s |
| permutation64 | 10 | 10 | 0 | 0/0/0 | 10 | 76.1156x -> 0.9500x | 10 / 0 / 0 | 57.3s |
| pldi_poly | 62 | 62 | 0 | 0/0/0 | 22 | 2.5679x -> 1.1945x | 62 / 0 / 0 | 482.3s |
| qsynth_ea | 60 | 60 | 0 | 0/0/0 | 30 | 11.0762x -> 1.2309x | 59 / 0 / 1 | 423.6s |
| simba_e1_3vars | 40 | 40 | 0 | 0/0/0 | 40 | 13.1727x -> 1.0000x | 40 / 0 / 0 | 89.4s |
| simba_e1_4vars | 12 | 12 | 0 | 0/0/0 | 12 | 113.1366x -> 1.0000x | 12 / 0 / 0 | 29.0s |
| simba_e2_3vars | 37 | 37 | 0 | 0/0/0 | 37 | 47.4562x -> 1.0000x | 37 / 0 / 0 | 84.1s |
| simba_e3_3vars | 30 | 30 | 0 | 0/0/0 | 30 | 8.9435x -> 1.0000x | 30 / 0 / 0 | 70.2s |
| simba_e4_3vars | 61 | 61 | 0 | 0/0/0 | 61 | 6.3638x -> 1.0000x | 61 / 0 / 0 | 209.1s |
| tigress_l5 | 23 | 23 | 0 | 0/0/0 | 2 | 437.4347x -> 119.1323x | 22 / 0 / 1 | 232.2s |
| tigress_l6 | 84 | 84 | 0 | 0/0/0 | 4 | 1450.2012x -> 172.6973x | 73 / 5 / 2 | 834.7s |
| tigress_l7 | 89 | 89 | 0 | 0/0/0 | 0 | 3016.6390x -> 610.7064x | 84 / 2 / 3 | 966.1s |
| tigress_l8 | 143 | 140 | 0 | 0/0/3 | 9 | 18349.0849x -> 2599.5295x | 121 / 8 / 10 | 2,657.3s |
| **Overall parallel** | **1,876** | **1,872** | **0** | **0/1/3** | **1,298** | **59.9565x -> 3.7192x** | **1,816 / 18 / 30** | **11,058.6s** |

The one parallel error is the known malformed Loki `line_0001001`. The three
parallel timeouts were Tigress-L8 targets 1281, 1285, and 5697. The parallel
numbers above are preserved unchanged. All three timeout rows were rerun with
one worker and independently proved directly (three `proved`, zero unresolved),
with net-neutral outputs. Isolated artifacts are retained at:

```text
/tmp/r34-all-failing-isolated/out.jsonl
```

The separate 62-case regression smoke gate, from the same `039ed2a` binary, is
retained at `/tmp/r34-gate/smoke/out.jsonl`: 62/62 established, zero refuted or
unresolved, 52 exact-GT, quality `0.7846x -> 0.9079x`, and `3 / 49 / 10`
better/equal/worse in 37.3 seconds elapsed (258.9 cumulative row-seconds).

## True Round-34 corpus-wide exact-GT scoreboard

The 5,278 previously untested non-exact rows were audited at HEAD `039ed2a`
with the same R18 configuration and eight workers. The immutable parallel and
isolated outputs are:

```text
/tmp/r34-untested-non-exact/out.jsonl
/tmp/r34-untested-non-exact-isolated/out.jsonl
```

The parallel run established 5,276/5,278 rows (`1,366` direct and `3,910`
compositional proofs), with zero refutations, zero errors, zero process timeouts,
and two unknown proof replays; 5,174 outputs strictly decreased and 104 were
net-neutral. Elapsed time was 3,954.1 seconds (65m 54.1s). On isolated rerun,
Tigress-L8 target 1215 proved compositionally; OMVLL target 1082 remained
unknown even with a 20-second per-edge replay budget. These isolated outcomes
do not alter the parallel counts.

Applying the Round-34 all-failing and untested overlays rebuilt the managed hard
sets. `all_non_exact` shrank from 5,853 to 3,100 non-GB rows (2,753 removed,
47.04%), `untested_non_exact` is now empty, and the refreshed `core_hard`
contains 353 rows. Seven giant OMVLL rows remain separated.

| Suite | all_non_exact before -> true remaining |
|---|---:|
| c_mba_obfuscator | 155 -> 65 |
| permutation64 | 0 -> 0 |
| obfuscatorx | 0 -> 0 |
| omvll | 327 -> 177 |
| tigress_l5 | 617 -> 450 |
| tigress_l6 | 593 -> 468 |
| tigress_l7 | 610 -> 475 |
| tigress_l8 | 622 -> 501 |
| loki | 81 -> 12 |
| floki | 63 -> 21 |
| qsynth_ea | 207 -> 146 |
| pldi_poly | 320 -> 201 |
| pldi_nonpoly | 365 -> 84 |
| mba_obf_nonlinear | 161 -> 38 |
| msimba | 0 -> 0 |
| mba_flatten | 906 -> 401 |
| neureduce | 214 -> 24 |
| simba_e1_4vars | 22 -> 0 |
| simba_e1_5vars | 0 -> 0 |
| simba_e2_4vars | 0 -> 0 |
| simba_e3_4vars | 0 -> 0 |
| simba_e4_4vars | 0 -> 0 |
| simba_e5_4vars | 0 -> 0 |
| simba_e1_3vars | 42 -> 0 |
| simba_e2_3vars | 67 -> 0 |
| simba_e3_3vars | 46 -> 0 |
| simba_e4_3vars | 20 -> 0 |
| loki_tiny | 369 -> 7 |
| oses | 46 -> 30 |
| b2_combined | 0 -> 0 |
| univariate64 | 0 -> 0 |
| multivariate64 | 0 -> 0 |
| **Overall non-GB** | **5,853 -> 3,100** |

The rebuilt manifest covers all 54,105 audited expressions across 32 suites:

| Corpus-wide metric | Round-34 result |
|---|---:|
| Total audited | 54,105 |
| Known malformed skipped | 3 |
| Parseable proved | 54,091 / 54,102 (99.9797%) |
| Refuted | 0 |
| Expressions with usable GT | 52,645 |
| Proved output <= GT | 49,548 / 52,645 (94.117%) |
| Proved output <= 1.25x GT | 50,007 / 52,645 (94.989%) |
| Proved output <= 1.50x GT | 50,304 / 52,645 (95.553%) |
| Proved output <= 2.00x GT | 50,475 / 52,645 (95.878%) |
| <= GT as fraction of all audited rows | 49,548 / 54,105 (91.5775%) |
| True remaining non-GB all_non_exact | 3,100 |
| Separated giant OMVLL | 7 |

The authoritative generated counts and overlay provenance are stored in
`datasets/hard_cases/manifest.json`; generated hard-case directories remain
workspace datasets and are intentionally excluded from Git.

## Round-35 normalization modularization and parity audit

The 5,235-line `normalization.ml` implementation was split mechanically into an
acyclic include chain. `Normalization` remains the public facade, so callers,
record types, proof boundaries, and function identities are unchanged. No
candidate generator, acceptance policy, solver budget, or proof rule changed.
Compiler warning-as-error checks surfaced only three unnecessary lexical
`open Config` directives, which were removed; the build is warning-clean.

| Module | Lines | Scope |
|---|---:|---|
| `norm_common.ml` | 60 | Typed-AST, bitvector, constant, and canonical helpers |
| `norm_peepholes.ml` | 839 | Compiler/bitwise peepholes, canonical and minterm bridges |
| `norm_linear.ml` | 525 | Linear MBA and Boolean reconstruction |
| `norm_semilinear.ml` | 559 | Semi-linear masks, known-bits consumers, pullout/slices |
| `norm_poly.ml` | 936 | Permutation inversion, ring and modular polynomial engines |
| `norm_nonlinear.ml` | 1,029 | PolySim, nonlinear cancellation, factor/group recovery |
| `norm_probes.ml` | 796 | Local portfolios, quotient DAGs, semantic probes |
| `normalization.ml` | 528 | DAG/oracle/run orchestration and API facade |

`make test` passes in full. The two corpus-backed tests whose generated
`all_failing/` fixtures were intentionally removed by the new hard-dataset
builder now read the canonical `permutation64.txt` and OMVLL source case
instead; they exercise the same rows and assertions.

Parity artifacts:

```text
/tmp/r35-smoke/out.jsonl
/tmp/r35-smoke-isolated/out.jsonl
/tmp/r35-core/out.jsonl
/tmp/r35-core-isolated/out.jsonl
```

| Gate | Parallel result | Isolated resolution |
|---|---|---|
| Regression smoke (62) | 62/62 established, 0 refuted/unresolved, 51 exact, 1.0206x | Four differing rows replayed; the multivariate contention case returned `2403 -> 3`, restoring 52 exact and an overlay-adjusted 0.9104x |
| Refreshed core hard (353) | 349 established, 0 refuted/errors, 1 unknown, 3 timeouts, 5 exact, 23.1722x | All three Tigress-L8 timeout rows proved directly; OMVLL target 1082 remained unknown, giving 352 established / 1 unknown and 22.8818x |

The authoritative eight-worker smoke run was affected by one severe
Multivariate64 contention result (`3` at Round 34 versus `2403` in parallel);
therefore its raw 1.0206x does not meet the 0.95x parity threshold. The isolated
replay restores the same 52 exact-GT count and <=0.95x quality envelope without
altering the parallel record. Core-hard contains the already documented OMVLL
1082 proof unknown; there are no refutations or malformed-input errors in the
refreshed 353-case slice.

## Round-36 shift/slice-aware opaque-atom peeling

The linear and semi-linear proof kernels now explicitly support constant `Lsl`
as scalar multiplication in arithmetic position while retaining shifts as
strict opaque atoms under bitwise operators. `semilinear_mba_mod2w` additionally
recognizes only the sound low-slice form
`uext(amount, restrict(0, hi, x)) == x & ((1 << (hi+1))-1)` when the widths match;
non-zero extracts and sign extension remain opaque. Positive carry/borrow and
low-slice identities, plus negative shift-under-bitwise, non-zero-extract and
sign-extension traps, are cross-checked against Bitwuzla.

Bottom-up linear peeling no longer counts variables buried inside nonlinear or
cast children: it invokes the bounded opaque-atom reconstructor directly and
certifies successful rewrites with `linear_mba_mod2w`. Semi-linear candidates
also run in minimal giant-DAG mode. Abstract slice rules cover shifted-away low
bits, masks disjoint from zero-extended slices, low restrictions with identity
constants, and restrictions through zero extension. Complemented scaled terms
are canonicalized before bitwise cancellation, and a final small ring polish is
run before preprocessing returns.

The new synthetic `round36_test` covers large opaque children, arithmetic
shifts, low slices, shifted-away restrictions and complemented scaled terms;
`make test` remains warning-clean and fully green.

Parity and target artifacts:

```text
/tmp/r36-final-l5/out.jsonl
/tmp/r36-final-core/out.jsonl
/tmp/r36-final-core-isolated/out.jsonl
/tmp/r36-final-smoke/out.jsonl
```

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Tigress L5 all_non_exact | 450/450 | 59 | 25.4124x -> 14.8828x | 238 / 108 / 104 |
| Refreshed core hard | 353/353* | 17 | 24.3105x -> 17.1394x | 59 / 266 / 25 |
| Regression smoke | 62/62 | 53 | 0.7846x -> 0.8860x | 4 / 49 / 9 |

`*` The final eight-worker core run had three Tigress-L8 process timeouts; all
three proved directly on isolated one-worker rerun with net-neutral outputs.
The final smoke run established 62/62 directly with zero unresolved rows and no
isolation adjustment. There are zero refutations or remaining timeout/error
verdicts after isolated replay. Focused Tigress-L5 results include target 3126
exact (`5639 -> 19`), target 3500 (`4605 -> 13`, GT 11), target 4671
(`2421 -> 10`, GT 7), and target 6533 (`564 -> 11`, GT 5). The stricter
semi-linear slice hotfix reduces the final L5 exact count from the pre-hotfix
61 to 59 while restoring the required proof-kernel soundness. Deeply wrapped
Tigress-L8 giant targets still require further exposure.

## Round-37 opaque-atom semi-linear and bit-zero recovery

Round 37 changes semi-linear candidate generation to use the exact opaque atoms
collected by the strict MSiMBA preflight rather than recursively enumerating
leaf variables. Valid low slices add their effective masks to the disjoint-mask
basis while arithmetic beneath a slice remains opaque. Single-atom vocabularies
now include additive offsets, reverse subtraction, complemented offsets and
scaled forms. The permanent Round-36 counterexample remains rejected by both
the proof kernel and Bitwuzla.

Equal-Legacy-cost cast cleanup is admitted only when Paper-AST node cost strictly
decreases, allowing constant `uext`/`sext`/`restrict` folding and nested-cast
collapse without creating cost cycles. `Known_bits` now propagates trailing
zeroes and exact bit-zero parity through addition/subtraction and folds constant
shift amounts through casts. Universal low-bit parity candidates cover masked
addition/subtraction and zero-extended bit slices. Zero-SMT product peeling is
also available in the local candidate portfolio, and abstract slice identities
are tested over division-heavy opaque subtrees.

The new `round37_test` and proof-kernel negative regression pass, and `make test`
remains warning-clean. Final artifacts:

```text
/tmp/r37-l5/out.jsonl
/tmp/r37-core/out.jsonl
/tmp/r37-core-isolated/out.jsonl
/tmp/r37-smoke/out.jsonl
```

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Tigress L5 all_non_exact | 450/450 | 87 | 25.4124x -> 10.3328x | 284 / 57 / 109 |
| Refreshed core hard | 353/353* | 16 | 24.3105x -> 15.6013x | 64 / 260 / 26 |
| Regression smoke | 62/62 | 52 | 0.7846x -> 0.8910x | 3 / 49 / 10 |

`*` Three Tigress-L8 rows timed out in the parallel core run and all three
proved directly with net-neutral outputs on isolated replay. There are zero
refutations or remaining unresolved rows. Focused L5 results include target
6533 exact (`564 -> 5`), target 2135 (`502 -> 13`, GT 5), target 2618
(`1705 -> 17`, GT 3), target 3500 (`4605 -> 13`, GT 11), and target 6367
(`4907 -> 13`, GT 7). Opaque-atom and cast handling improve the aggregate
substantially, although several deeply nested target forms remain above GT.

## Round-38 opaque semantic interpolation and local structural cleanup

Round 38 adds a bounded `probe_opaque_atoms` engine for one to three repeated
opaque sub-DAGs. It tries strict operator-boundary and shared-subterm
abstractions, reconstructs a compact conjunction-basis candidate, filters it on
16 full-width abstract samples, restores the concrete atoms, and admits it only
through decidable linear-MBA replay or the existing proof-gated SMT fallback.
This keeps nonlinear multiplication, division, rotate and cast internals out of
the abstract proof obligation.

Complementary-constant product peeling now handles constant-folded `C`/`~C`
factors using semi-linear bridge edges plus ring normalization. Product peeling
is available in local portfolios as well as DAG traversal. Local candidates now
include abstract slice cleanup and common `restrict(lo,hi)` factoring across
`&`, `|`, and `^`. Unit coverage includes target-158-style opaque carries,
shared one-atom offsets, constant-complement products, division-heavy slices,
and restriction factoring; `make test` remains warning-clean.

Final artifacts:

```text
/tmp/r38-l5/out.jsonl
/tmp/r38-core/out.jsonl
/tmp/r38-core-isolated/out.jsonl
/tmp/r38-smoke/out.jsonl
```

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Tigress L5 all_non_exact | 450/450 | 134 | 25.4124x -> 6.8957x | 324 / 37 / 89 |
| Refreshed core hard | 353/353* | 63 | 24.3105x -> 6.5202x | 125 / 200 / 25 |
| Regression smoke | 62/62 | 54 | 0.7846x -> 0.8232x | 5 / 50 / 7 |

`*` Three Tigress-L8 rows timed out in the parallel core run and all three
proved directly with net-neutral outputs on isolated replay. There are zero
refutations or unresolved rows after isolation. Focused wins include Tigress-L5
target 1373 (`4264 -> 5` exact), target 1499 (`9664 -> 5` exact), target 3500
(`4605 -> 11` exact), and target 5498 (`41387 -> 7` exact). More deeply wrapped
targets such as 158, 2968, 3728, and 2618 improve but remain above GT.

## Round-39 DAG memoization and zero-SMT-first scheduling

Round 39 makes preprocessing explicitly DAG-native for highly shared inputs.
Critical recursive normalization analyses now memoize with `Sexpr.BvTbl`, the
rewrite caches use hash-cons-aware expression-pair tables, and the proof graph's
expression index uses `Sexpr.BvTbl` without changing any replay rule or proof
semantics.

`dag_bottom_up_simplify` now supports a zero-SMT mode, a cumulative SMT budget,
an optional local deadline, and soft stopping. A soft stop keeps every accepted
subtree rewrite in the memo table and rebuilds the unsimplified ancestors rather
than throwing away partial work. Every SMT-backed local check has an explicit
short timeout; once the cumulative budget is exhausted, decidable linear,
semi-linear, ring, polynomial, product, complement, and correlated-null passes
continue without invoking Bitwuzla. Highly shared roots receive the zero-SMT DAG
phase before expensive root expansion. Small-root cleanup also includes
zero-SMT product peeling and opaque-atom probing.

`test/round39_test.ml` covers a synthetic million-node AST with fewer than 100
DAG nodes, soft local-deadline preservation, target-2618-style exact product
cleanup, and independent compositional certificate replay. The complete
warning-clean `make test` gate passes.

Final eight-worker artifacts:

```text
/tmp/r39-l5/out.jsonl
/tmp/r39-core/out.jsonl
/tmp/r39-smoke/out.jsonl
```

| Gate | Established | Exact | Geomean quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Tigress L5 all_non_exact | 450/450 | 155 | 25.4124x -> 5.2131x | 344 / 23 / 83 |
| Refreshed core hard | 353/353 | 71 | 24.3105x -> 3.4329x | 166 / 163 / 21 |
| Regression smoke | 62/62 | 53 | 0.7846x -> 0.8304x | 6 / 49 / 7 |

All 450 Tigress-L5 rows strictly decrease; the previous 16 net-neutral stalls
are eliminated. Core hard establishes all 353 rows directly in the parallel
run with zero timeouts, zero unknowns, and zero refutations; only four unrelated
non-Tigress rows remain net-neutral. Giant Tigress-L8 reductions include
`target_1169: 4,377,943 -> 474`, `target_6503: 2,702,423 -> 96`,
`target_3601: 2,666,519 -> 80`, `target_126: 2,486,999 -> 80`, and
`target_2790: 2,463,063 -> 7` exact. Tigress-L5 `target_158` now reaches its
size-9 GT.

## Round-40 arithmetic atom boundaries and generalized product peeling

Round 40 makes opaque interpolation preserve pure-arithmetic sub-DAGs that are
used beneath bitwise or shift shells. A DAG-memoized shell analysis chooses
arithmetic boundaries before the shared-node and operator-boundary fallbacks,
preventing carry-sensitive atoms from being split into unrelated variables.
One-atom abstractions additionally use analytical XSMIR candidates; two-atom
abstractions add direct affine/bitwise offset templates. Candidate filtering now
uses 16 independently varied full-width assignments. DAG probing covers costs
through 256 and tries linear-MBA, semi-linear-MBA, then bounded abstract SMT in
that order.

The zero-SMT product peeler now preserves exact product and sum operand order,
scans signed additive trees with up to eight terms, recognizes affine algebraic
complements modulo `2^w`, and emits explicit ring/linear bridges for those
complements. It also recognizes zero-extension of a low-width intersection and
records the existing abstract-SMT equality needed to distribute `uext` over
`&`. Final product proofs continue to compose from existing SMT, linear-MBA,
semi-linear-MBA, and ring rules; `src/proof/rewrite_proof.ml` is unchanged.

`test/round40_test.ml` covers arithmetic-boundary interpolation, one-variable
XSMIR, operand-order preservation, algebraic-complement matching under two
negative additive terms, zero-extension lifting, and independent certificate
replay. The complete warning-clean `make test` gate passes.

Final eight-worker artifacts:

```text
/tmp/r40-l5/out.jsonl
/tmp/r40-core/out.jsonl
/tmp/r40-smoke/out.jsonl
```

| Gate | Established | Exact | Round-39 -> Round-40 quality | Better / equal / worse vs Round 39 |
|---|---:|---:|---:|---:|
| Tigress L5 all_non_exact | 450/450 | 207 | 5.2131x -> 3.5428x | 159 / 221 / 70 |
| Refreshed core hard | 353/353 | 82 | 3.4329x -> 3.0877x | 43 / 287 / 23 |
| Regression smoke | 62/62 | 52 | 0.8304x -> 0.8455x | 0 / 58 / 4 |

There are zero refutations, unknowns, errors, or audit timeouts. All 450
Tigress-L5 rows remain strict decreases, and all 353 core rows establish
directly in the parallel run. Exact Tigress-L5 wins include `target_126: 7`,
`target_1349: 5`, `target_2127: 5`, `target_2136: 5`, `target_2618: 3`,
`target_2818: 3`, `target_3728: 5`, and the three related targets
`6014/6027/6086: 5`; `target_2968` reaches size 3, beating its size-5 GT.
Core Tigress-L8 `target_1349` and `target_2818` also reach exact GT.

## Round-41 strict DAG budgets, wide samples, and constant-mask lifting

Round 41 closes the three scheduling leaks exposed by the expanded Round-40
passes. DAG product peeling with a non-empty abstract-equality list is now
forbidden in `zero_smt` mode and runs through the cumulative `try_smt` budget in
bounded mode. Opaque DAG probes run only on nodes with a bitwise/shift shell,
only outside minimal and zero-SMT passes, and at most 16 times per invocation.
Semi-linear replay is skipped unless the endpoints contain a mask, shift, cast,
or restriction. Algebraic-complement inspection is capped at expression cost
4096.

Opaque interpolation now checks 24 deterministic independent values spanning
the complete bit width, including 96-, 128-, and 224-bit inputs, then applies
`Rewrite.samples_agree` once to the restored concrete candidate before returning
it. Root probing accepts costs through 2048 while retaining the 256-node DAG
cap, and follows an accepted opaque rewrite with product and semi-linear
peeling. Product matching also lifts constant-mask forms such as
`uext(x & C)` and `uext(x & ~C)` through one explicit abstract equality.

`test/round41_test.ml` covers a 513–2048-cost/small-DAG opaque shell, 96- and
224-bit recovery, constant-mask zero-extension peeling, independent certificate
replay, and a strict zero-SMT non-invocation assertion. The complete
warning-clean `make test` gate passes, and `src/proof/rewrite_proof.ml` remains
unchanged.

Final eight-worker artifacts:

```text
/tmp/r41-l5/out.jsonl
/tmp/r41-core/out.jsonl
/tmp/r41-smoke/out.jsonl
/tmp/r41-l5-isolated/out.jsonl
```

| Gate | Established | Exact | Round-40 -> Round-41 quality | Better / equal / worse vs Round 40 |
|---|---:|---:|---:|---:|
| Tigress L5 all_non_exact | 450/450 | 179 | 3.5428x -> 4.0487x | 100 / 237 / 113 |
| Refreshed core hard | 353/353 | 79 | 3.0877x -> 3.0512x | 37 / 278 / 38 |
| Regression smoke | 62/62 | 54 | 0.8455x -> 0.7933x | 4 / 58 / 0 |

There are zero refutations, unknowns, errors, or audit-process timeouts. The
regression smoke gate returns to 62 strict decreases; in particular
`oses__line_0000240` recovers from the Round-40 net-neutral 564,134-node output
to 4,835 nodes. Core `qsynth_ea__line_0000458` returns to size 20,
Tigress-L5 `target_6370` remains exact at size 5, and core Tigress-L6
`target_1803` reaches its size-9 GT. The authoritative parallel L5 run contains
one net-neutral row (`target_547`); its isolated replay is also established and
net-neutral, so this is not a proof failure or worker-contention timeout.

## Round-42 opaque-probe accounting and abstract proof budget

Round 42 makes two surgical scheduling changes. The per-pass opaque-probe quota
is now consumed only when `probe_opaque_atoms` returns an actual candidate;
cheap `None` results below a useful parent no longer starve that parent. Opaque
abstract checks use 0.60 seconds in DAG traversal, 0.70 seconds in cleanup, and
0.80 seconds at roots, with a 1.5-second cumulative DAG SMT budget.

The independent proof scheduler now assigns an abstract pair half rather than a
quarter of the requested timeout (`timeout *. 0.5`). This is the only Round-42
change in `src/proof/rewrite_proof.ml`; no proof rule, endpoint check, or replay
semantics changed.

`test/round42_test.ml` covers a 64-bit 77-node nonlinear-atom carry shell that
reaches size 7 and replays independently in under one second. It also places 22
non-matching bitwise subtrees below a matching opaque parent and verifies that
`None` probe results cannot exhaust the 16-candidate quota. The complete
warning-clean `make test` gate passes.

Final eight-worker artifacts:

```text
/tmp/r42-l5/out.jsonl
/tmp/r42-core/out.jsonl
/tmp/r42-smoke/out.jsonl
/tmp/r42-one/out.jsonl
```

| Gate | Established | Exact | Round-41 -> Round-42 quality | Better / equal / worse vs Round 41 |
|---|---:|---:|---:|---:|
| Tigress L5 all_non_exact | 450/450 | 200 | 4.0487x -> 3.5301x | 62 / 347 / 41 |
| Refreshed core hard | 353/353 | 82 | 3.0512x -> 3.1873x | 24 / 301 / 28 |
| Regression smoke | 62/62 | 54 | 0.7933x -> 0.7995x | 0 / 59 / 3 |

There are zero refutations, unknowns, errors, or audit-process timeouts.
Tigress-L5 recovers exact results for targets 798, 800, and 802 (all size 5),
keeps target 2127 exact, and reduces target 6503 to size 7, beating its size-9
GT. The authoritative parallel run contains four L5 and eleven core net-neutral
rows. Regression smoke has one parallel net-neutral row,
`oses__line_0000240`; its one-worker isolated replay establishes a strict
`564,134 -> 4,985` reduction, identifying parallel solver contention rather
than a proof failure.

## Round-43 balanced DAG budget and authoritative Tigress L5–L8 sweep

Round 43 rebalances only the internal DAG solver allocation. The opaque SMT
fallback inside `dag_bottom_up_simplify` uses 0.25 seconds and each bounded DAG
pass has a 1.0-second cumulative SMT budget. Root opaque probing remains at
0.80 seconds, cleanup remains at 0.70 seconds, and only successful opaque
candidate generation consumes the 16-candidate quota. Proof replay and
`src/proof/rewrite_proof.ml` are unchanged. The complete warning-clean
`make test` gate passes.

Regression smoke (`/tmp/r43-smoke/out.jsonl`) establishes all 62 rows directly
under eight workers with 62 strict decreases, 54 exact-or-better outputs, zero
refutations, and quality `0.7968x`. In particular, the prior parallel
`oses__line_0000240` stall is eliminated.

The authoritative full Tigress sweep ran each level separately with eight
workers and independent `mba_equiv` plus `mba_proof` replay:

```text
/tmp/r43-l5/out.jsonl
/tmp/r43-l6/out.jsonl
/tmp/r43-l7/out.jsonl
/tmp/r43-l8/out.jsonl
```

| Level | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Tigress L5 | 450/450 | 199 | 25.4124x -> 3.5011x | 372 / 16 / 62 | 447 |
| Tigress L6 | 468/468 | 196 | 43.9750x -> 4.8564x | 417 / 12 / 39 | 465 |
| Tigress L7 | 475/475 | 174 | 83.2516x -> 7.5831x | 410 / 15 / 50 | 472 |
| Tigress L8 | 501/501 | 166* | 226.0878x -> 12.0906x | 431 / 8 / 59 | 499 |
| **Combined** | **1,894/1,894** | **735*** | **69.7301x -> 6.3890x** | **1,630 / 51 / 210** | **1,883** |

`*` Three L8 rows have no usable GT, so exact counts cover 498/501 L8 rows and
1,891/1,894 combined rows. All 1,894 rows establish in the authoritative
parallel runs with zero refutations, unknowns, errors, or audit timeout
verdicts. Consequently no isolated contention-timeout replay was required.

## Round-43B authoritative non-Tigress sweep

The remaining twelve `all_non_exact` suites were audited together with eight
workers and the same R18 configuration, `mba_equiv`, and independent
`mba_proof` replay. No source or configuration changes were made.

```text
/tmp/r43-other/out.jsonl
/tmp/r43-other-isolated/out.jsonl
```

| Suite | Established | Exact <= GT | Quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| C-MBA Obfuscator | 65/65 | 11 | 26.9100x -> 4.0387x | 28 / 22 / 15 |
| FloKI | 21/21 | 4 | 6.0119x -> 3.0589x | 6 / 15 / 0 |
| Loki | 12/12 | 8 | 290.9011x -> 2.9768x | 11 / 1 / 0 |
| Loki Tiny | 7/7 | 3 | 9.4468x -> 4.3087x | 3 / 2 / 2 |
| MBA Flatten | 401/401 | 12 | 1.3979x -> 1.2884x | 22 / 364 / 15 |
| MBA-Obfuscator nonlinear | 38/38 | 0 | 1.2663x -> 1.2833x | 1 / 35 / 2 |
| NeuReduce | 24/24 | 0 | 1.1333x -> 1.1310x | 1 / 23 / 0 |
| OMVLL | 177/177 | 45 | 15.5121x -> 3.2728x | 112 / 46 / 19 |
| OSES | 30/30 | 3 | 2.1605x -> 1.6446x | 6 / 24 / 0 |
| PLDI Non-Poly | 84/84 | 11 | 2.0075x -> 1.2490x | 13 / 64 / 7 |
| PLDI Poly | 201/201 | 0 | 1.3008x -> 1.2995x | 4 / 196 / 1 |
| QSynth EA | 145/146 | 34 | 2.3483x -> 1.6523x | 62 / 77 / 6 |
| **Combined** | **1,205/1,206** | **131** | **2.7645x -> 1.6735x** | **269 / 869 / 67** |

There are zero refutations, unknown proof verdicts, or audit timeouts. One
QSynth EA row (`line_0000026`) fails before producing a candidate with a
deterministic `Stack overflow`. A one-worker replay, an unlimited OS stack, and
a larger `OCAMLRUNPARAM` stack reproduce the same error. Backtracing identifies
a replacement cycle in
`Norm_semilinear.nonlinear_product_identity_candidate.substitute_equalities.visit`.
Because Round-43B explicitly prohibits source changes, this row remains the
single unestablished case and must be fixed before pruning.

Across Tigress and non-Tigress suites together, the authoritative sweep is
`3,099/3,100` established with zero refutations, 866 exact-or-better results
among 3,096 rows with usable GT, and quality `19.8529x -> 3.7931x`.

## Round-44 cycle safety and exact bit-zero pushdown

Round 44 fixes the deterministic QSynth crash by guarding active nodes during
product-equality substitution. Replacement cycles now stop at the active node
instead of recursively following the cycle to stack exhaustion. The guard is
DAG-native and does not alter any proof rule.

A new bit-zero homomorphism pass pushes `restrict(0,0)` through constants,
negation, addition, subtraction, multiplication, bitwise operators, constant
left shifts, casts, and nested extracts. Non-homomorphic operations remain
opaque one-bit leaves. Every pushed DAG node contributes a local abstract SMT
equality; the resulting one-bit Boolean DAG is minimized with
`linear_mba_mod2w`. Constant left shifts use the explicit
`bit0(value) & 0<1>` bridge so the nonlinear value appears on both endpoints
and is abstracted before solving. The pass is available both to local
normalization and bounded-SMT DAG traversal.

A proof-gated prepass also folds syntactic constant casts specifically on shift
amounts before zero-SMT DAG peeling. Restriction factoring now rejects
mixed-width children rather than attempting to construct an ill-typed bitwise
node.

`test/round44_test.ml` covers the actual QSynth crash row, three compositional
bit-zero identities including nonlinear product cancellation, constant-cast
shift folding, and independent certificate replay. The complete warning-clean
`make test` gate passes; `src/proof/rewrite_proof.ml` remains unchanged.

Final artifacts:

```text
/tmp/r44-l5/out.jsonl
/tmp/r44-core/out.jsonl
/tmp/r44-smoke/out.jsonl
/tmp/r44-qsynth/out.jsonl
```

| Gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 251/251 | 1 | 10.5590x -> 9.9220x | 42 / 178 / 31 | 249 |
| Refreshed core hard | 342/342 | 1* | 7.0702x -> 6.5401x | 34 / 295 / 12 | 329 |
| Regression smoke | 62/62 | 54* | 0.7846x -> 0.7968x | 5 / 51 / 6 | 62 |

`*` Core exact counts cover 341 rows with usable GT; smoke exact counts cover 58.
All three parallel gates establish every row with zero refutations, unknowns,
errors, or audit timeout verdicts. The former QSynth blocker
`qsynth_ea__line_0000026` now establishes compositionally and strictly reduces
`362 -> 54`. Core `target_547`, previously a 3,900-node stall in the unpruned
frontier, reduces to 61 nodes in the refreshed hard set.

## Leeky 64-bit Zero-Tuning Generalization Baseline (Post-R44)

The unchanged post-Round-44 build was audited on all 1,004 disjoint
`datasets/leeky/adapted/core_64/` cases with the R18 configuration, eight
workers, `mba_equiv`, and independent `mba_proof` replay:

```text
/tmp/leeky-64-baseline/out.jsonl
```

All 1,004 cases establish (`366` direct proofs and `638` compositional proofs)
with zero refutations, unknowns, timeouts, or errors. No isolated contention
replay was required. Following the Leeky scoring rules, the 992 transformed
cases are scored separately from the 12 unchanged controls. Of the transformed
cases, 963 strictly decrease and 512 both strictly decrease and reach or beat
the reference size: a `512/992 = 51.61%` reference-hit rate. The transformed
geometric quality ratio is `2.3375x` versus reference (`2.3139x` when controls
are included). All 12 controls remain cost-unchanged and no larger than their
references (`12/12` for both checks).

| Panel | Transformed established | Reference hits | Strict reductions | Transformed quality | Controls established | Controls <= ref / unchanged |
|---|---:|---:|---:|---:|---:|---:|
| mba-balanced-v1 | 112/112 | 50 | 111 | 2.2599x | 8/8 | 8 / 8 |
| mba-capabilities-v1 | 71/71 | 33 | 71 | 3.3337x | 0 | — |
| mba-capabilities-v2 | 44/44 | 34 | 43 | 1.1037x | 0 | — |
| mba-composition-v1 | 54/54 | 47 | 52 | 1.1365x | 0 | — |
| mba-extra-floor-v1 | 54/54 | 19 | 54 | 1.4569x | 0 | — |
| mba-frontier64-v1 | 96/96 | 3 | 89 | 22.7000x | 0 | — |
| mba-gaps-v1 | 72/72 | 55 | 72 | 1.1124x | 4/4 | 4 / 4 |
| mba-interactions-v1 | 33/33 | 23 | 33 | 0.9364x | 0 | — |
| mba-ladders-v1 | 72/72 | 39 | 72 | 1.2743x | 0 | — |
| mba-long-frontier-v1 | 72/72 | 44 | 70 | 1.6318x | 0 | — |
| mba-majority-v1 | 54/54 | 34 | 54 | 1.3835x | 0 | — |
| mba-projection-v1 | 54/54 | 51 | 54 | 1.1375x | 0 | — |
| mba-proof-context-v1 | 36/36 | 12 | 36 | 1.5744x | 0 | — |
| mba-stress64-v1 | 96/96 | 0 | 80 | 11.2614x | 0 | — |
| mba-tight-v1 | 72/72 | 68 | 72 | 1.0377x | 0 | — |
| **Overall** | **992/992** | **512** | **963** | **2.3375x** | **12/12** | **12 / 12** |

This is a zero-tuning baseline: no implementation, configuration, learned-rule,
or dataset-specific changes were made before or during the audit.

## Round-45 low-k homomorphism and opaque nonlinear recovery

Round 45 generalizes bit-zero pushdown to exact low-`k` modular pushdown for
`restrict(0,hi)` and zero-extended low slices. The DAG pass preserves modular
addition, subtraction, multiplication, and bitwise operations while eliminating
multiples and masks that are zero modulo `2^k`, full low-bit OR masks, and left
shifts by at least `k`. Each pushed node is certified by a local abstract SMT
edge; final one-bit or `k`-bit cleanup uses the existing linear-MBA and ring
kernels.

Root linear grouping can now recover up to eight opaque nonlinear/bitwise atoms
on bounded roots. Six-atom DAG normalization extends through cost 4096 for
bounded bitwise shells, while local DAG portfolios retain the previous cap to
protect large shared inputs. Root PolySim accepts cost through 16,384 and DAG
size 1024 for bitwise nonlinear MBAs; local portfolios retain their prior 2,048
cap. Opaque probing adds a maximal non-overlapping repeated-subterm fallback,
kept out of per-node DAG probing to preserve budgets.

`test/round45_test.ml` covers low-7-bit annihilation, a >1,000-cost linear MBA
over opaque nonlinear atoms, a >2,500-cost nonlinear PolySim identity, maximal
repeated abstraction, and independent certificate replay. The complete
warning-clean `make test` gate passes. The held-out `mba-balanced-v1` directory
was not evaluated during Round 45.

Final artifacts:

```text
/tmp/r45-leeky-dev64/out.jsonl
/tmp/r45-l5/out.jsonl
/tmp/r45-core/out.jsonl
/tmp/r45-smoke/out.jsonl
```

All four parallel gates have zero refutations, unknowns, errors, or audit
timeouts. The Leeky dev set establishes all 884 rows: 880 transformed and four
controls. All controls remain unchanged and no larger than reference. Among
transformed cases, 858 strictly decrease and 458 reach or beat reference after
a strict reduction; geometric quality improves from `2.3475x` to `2.3235x`.

| Leeky dev panel | Baseline hits -> R45 hits | Baseline quality -> R45 quality | R45 strict reductions |
|---|---:|---:|---:|
| mba-capabilities-v1 | 33 -> 33 | 3.3337x -> 3.3337x | 71/71 |
| mba-capabilities-v2 | 34 -> 34 | 1.1037x -> 1.1062x | 43/44 |
| mba-composition-v1 | 47 -> 46 | 1.1365x -> 1.1395x | 52/54 |
| mba-extra-floor-v1 | 19 -> 21 | 1.4569x -> 1.4110x | 54/54 |
| mba-frontier64-v1 | 3 -> 3 | 22.7000x -> 23.1109x | 87/96 |
| mba-gaps-v1 | 55 -> 54 | 1.1124x -> 1.1071x | 72/72 |
| mba-interactions-v1 | 23 -> 23 | 0.9364x -> 0.9262x | 33/33 |
| mba-ladders-v1 | 39 -> 41 | 1.2743x -> 1.2676x | 72/72 |
| mba-long-frontier-v1 | 44 -> 37 | 1.6318x -> 1.9813x | 71/72 |
| mba-majority-v1 | 34 -> 34 | 1.3835x -> 1.3835x | 54/54 |
| mba-projection-v1 | 51 -> 51 | 1.1375x -> 1.1375x | 54/54 |
| mba-proof-context-v1 | 12 -> 12 | 1.5744x -> 1.5770x | 36/36 |
| mba-stress64-v1 | 0 -> 1 | 11.2614x -> 8.9334x | 87/96 |
| mba-tight-v1 | 68 -> 68 | 1.0377x -> 1.0377x | 72/72 |
| **Overall transformed** | **462 -> 458** | **2.3475x -> 2.3235x** | **858/880** |

| Regression gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 251/251 | 2 | 10.5590x -> 10.0374x | 52 / 166 / 33 | 248 |
| Refreshed core hard | 342/342 | 9* | 7.0702x -> 6.6509x | 47 / 277 / 17 | 324 |
| Regression smoke | 62/62 | 54* | 0.7846x -> 0.7968x | 5 / 51 / 6 | 62 |

`*` Core exact counts cover 341 rows with usable GT; smoke exact counts cover 58.
The dev-only results show a substantial stress-panel quality gain and small
ladders/extra-floor hit gains, alongside hit-count regressions in long-frontier,
gaps, interactions, and projection. These regressions are retained explicitly
rather than hidden by aggregate quality.

## Round-46 associative scalars, AC atoms, and phase ordering

Round 46 adds `linear_candidates_with_rings`, which extracts constants and
signs through associative multiplication, canonically sorts non-constant
factors, and canonicalizes bounded additive/multiplicative atoms. Every source
canonicalization is carried by `ring_mod2w`; the rewritten source-to-candidate
edge remains `linear_mba_mod2w`. The compatibility `linear_candidates` API
retains its previous behavior, while DAG, root, and local normalization paths
use proof-carrying ring bridges on bounded inputs.

DAG linear and semi-linear passes now precede nonlinear polynomial expansion.
Before root minterm expansion, highly shared roots receive the existing long
zero-SMT fixpoint; bounded non-shared roots with an early product of substantial
linear factors receive a one-second zero-SMT pass. Other non-shared roots incur
no speculative DAG work, preserving polynomial and smoke budgets.

Low-`k` pushdown now accepts direct `(inner & (2^k-1))` masks by recording an
abstract bridge to `uext(restrict(0,k-1,inner))`. Small roots between cost 5 and
256 invoke this pass directly from `Normalization.run`, with compositional
verification capped at 0.4 seconds. `Rewrite.accepts_compositional` therefore
accepts an optional timeout while preserving its existing default and fail-
closed behavior.

`test/round46_test.ml` covers associative scalar extraction, AC atom
unification, linear-before-polynomial DAG ordering, direct low-bit masks on
small roots, zero-SMT ring/linear replay, and independent certificate replay.
The complete warning-clean `make test` gate passes. The held-out balanced panel
was not evaluated.

Final artifacts:

```text
/tmp/r46-leeky-dev64/out.jsonl
/tmp/r46-l5/out.jsonl
/tmp/r46-core/out.jsonl
/tmp/r46-smoke/out.jsonl
```

Every row in all four parallel gates establishes with zero refutations,
unknowns, errors, or audit timeouts. Leeky dev has 880 transformed rows and four
unchanged controls; 857 transformed rows strictly decrease and 461 reach or
beat reference after a strict reduction. Aggregate dev quality changes from
`2.3475x` to `2.3586x`.

| Leeky dev panel | Baseline hits -> R46 hits | Baseline quality -> R46 quality | R46 strict reductions |
|---|---:|---:|---:|
| mba-capabilities-v1 | 33 -> 33 | 3.3337x -> 3.3358x | 71/71 |
| mba-capabilities-v2 | 34 -> 34 | 1.1037x -> 1.1062x | 43/44 |
| mba-composition-v1 | 47 -> 47 | 1.1365x -> 1.1365x | 52/54 |
| mba-extra-floor-v1 | 19 -> 23 | 1.4569x -> 1.3048x | 54/54 |
| mba-frontier64-v1 | 3 -> 3 | 22.7000x -> 25.3726x | 87/96 |
| mba-gaps-v1 | 55 -> 52 | 1.1124x -> 1.1309x | 72/72 |
| mba-interactions-v1 | 23 -> 22 | 0.9364x -> 0.9476x | 33/33 |
| mba-ladders-v1 | 39 -> 46 | 1.2743x -> 1.1651x | 72/72 |
| mba-long-frontier-v1 | 44 -> 37 | 1.6318x -> 2.2062x | 70/72 |
| mba-majority-v1 | 34 -> 34 | 1.3835x -> 1.3703x | 54/54 |
| mba-projection-v1 | 51 -> 50 | 1.1375x -> 1.2001x | 54/54 |
| mba-proof-context-v1 | 12 -> 12 | 1.5744x -> 1.5770x | 36/36 |
| mba-stress64-v1 | 0 -> 0 | 11.2614x -> 9.1432x | 87/96 |
| mba-tight-v1 | 68 -> 68 | 1.0377x -> 1.0377x | 72/72 |
| **Overall transformed** | **462 -> 461** | **2.3475x -> 2.3586x** | **857/880** |

| Regression gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 251/251 | 30 | 10.5590x -> 8.5292x | 106 / 79 / 66 | 248 |
| Refreshed core hard | 342/342 | 18* | 7.0702x -> 5.6922x | 81 / 233 / 27 | 330 |
| Regression smoke | 62/62 | 54* | 0.7846x -> 0.7921x | 7 / 50 / 5 | 62 |

`*` Core exact counts cover 341 rows with usable GT; smoke exact counts cover 58.
The largest robust improvements are on the shrunk Tigress and refreshed core
frontiers plus Leeky ladders and extra-floor. Frontier, long-frontier, gaps,
interactions, projection, and aggregate Leeky quality remain explicit
regressions for subsequent work.

## Round-47 bitwise atom boundaries and linear-first DAG preservation

Round 47 makes compound arithmetic atoms consistent across bitwise and linear
contexts. `linear_mba_mod2w` first collects additive, subtractive,
multiplicative, negated, and shifted terms that are forced opaque beneath
bitwise operators, then retries the proof with those exact DAG IDs as stop
nodes. A standard no-stop proof remains the fail-closed fallback. The enhanced
path is bounded to proof endpoints of cost 16,384. Positive compound-atom and
negative Bitwuzla cross-tests are permanent in `proof_test.ml`; the false
identity is rejected by both the kernel and Bitwuzla.

Producer-side linear recovery performs the same bitwise-boundary collection,
including AC canonicalization. Scalar extraction runs before multiplicative
stop checks. Ring rewrites are recursively applied with a cycle guard when
constructing the rewritten linear source. Bounded DAG/root and top-level
normalization paths carry ring edges plus the final linear-MBA edge; legacy
local candidate generation retains its prior behavior to protect large shared
pipelines.

The zero-SMT DAG phase runs linear and semi-linear recovery before nonlinear
polynomial expansion and skips `nonlinear_poly_candidate` above cost 512.
Highly shared inputs retain the 1.5-second soft-stop pass. Non-shared inputs only
receive the extended pass when a shallow bitwise product has two substantial
linear factors; otherwise the pre-root pass is effectively skipped. This keeps
all accepted partial DAG rewrites while preserving polynomial budgets.

`test/round47_test.ml` covers a >400-node compound-boundary identity with
nested scalar extraction and a >2,000-node product-of-linear-MBAs stress case.
Both independently replay. The complete warning-clean `make test` gate passes,
and the held-out balanced panel was not evaluated.

Final artifacts:

```text
/tmp/r47-leeky-dev64/out.jsonl
/tmp/r47-l5/out.jsonl
/tmp/r47-core/out.jsonl
/tmp/r47-smoke/out.jsonl
/tmp/r47-smoke-isolated/out.jsonl
```

All four parallel gates establish every row with zero refutations, unknowns,
errors, or audit timeout verdicts. Leeky dev establishes all 884 rows; among
880 transformed rows, 863 strictly decrease and 467 reach or beat reference
after a strict reduction. Aggregate transformed quality improves from
`2.3475x` to `2.1585x`; all four controls remain unchanged.

| Leeky dev panel | Baseline hits -> R47 hits | Baseline quality -> R47 quality | R47 strict reductions |
|---|---:|---:|---:|
| mba-capabilities-v1 | 33 -> 33 | 3.3337x -> 3.3361x | 71/71 |
| mba-capabilities-v2 | 34 -> 34 | 1.1037x -> 1.1062x | 43/44 |
| mba-composition-v1 | 47 -> 47 | 1.1365x -> 1.1365x | 52/54 |
| mba-extra-floor-v1 | 19 -> 23 | 1.4569x -> 1.3048x | 54/54 |
| mba-frontier64-v1 | 3 -> 0 | 22.7000x -> 16.0489x | 93/96 |
| mba-gaps-v1 | 55 -> 54 | 1.1124x -> 1.1141x | 72/72 |
| mba-interactions-v1 | 23 -> 22 | 0.9364x -> 0.9476x | 33/33 |
| mba-ladders-v1 | 39 -> 48 | 1.2743x -> 1.1374x | 72/72 |
| mba-long-frontier-v1 | 44 -> 39 | 1.6318x -> 2.1525x | 70/72 |
| mba-majority-v1 | 34 -> 34 | 1.3835x -> 1.3772x | 54/54 |
| mba-projection-v1 | 51 -> 49 | 1.1375x -> 1.2303x | 54/54 |
| mba-proof-context-v1 | 12 -> 12 | 1.5744x -> 1.5770x | 36/36 |
| mba-stress64-v1 | 0 -> 3 | 11.2614x -> 6.6570x | 87/96 |
| mba-tight-v1 | 68 -> 69 | 1.0377x -> 1.0286x | 72/72 |
| **Overall transformed** | **462 -> 467** | **2.3475x -> 2.1585x** | **863/880** |

| Regression gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 251/251 | 44 | 10.5590x -> 6.6698x | 120 / 61 / 70 | 250 |
| Refreshed core hard | 342/342 | 25* | 7.0702x -> 5.4828x | 86 / 225 / 30 | 330 |
| Regression smoke | 62/62 | 52* | 0.7846x -> 0.9488x | 7 / 48 / 7 | 61 |

`*` Core exact counts cover 341 rows with usable GT; smoke exact counts cover 58.
The authoritative smoke run has one net-neutral row
(`multivariate64__line_0000002`), which strictly reduces to size 3 in isolated
one-worker replay. The smoke quality target is nevertheless missed because the
new boundary-consistent local proof changes `tigress_l6__target_3259` from size
7 to size 212. Frontier quality and stress coverage improve substantially, and
long-frontier partially recovers from 37 to 39 hits, but frontier reference
hits fall from 3 to 0. These regressions remain explicit follow-up items.

## Round-48 dual boundaries, cast masks, and bitwise canonicalization

Round 48 decouples bitwise stopping from ring bridges in the linear producer.
For bounded expressions containing compound bitwise atoms it always evaluates
three monotonic alternatives: stop-aware ring-bridged recovery, no-stop
ring-bridged recovery, and the compatibility no-stop/no-ring pass. Candidates
are deduplicated and sorted by configured cost, and DAG, root, and top-level
normalization try candidates in order until one certifies. Large roots retain
the compatibility path to preserve established giant-DAG behavior.

Constant intersection lifting now handles both sign and zero extension. Sign
extension accepts low masks whose widened upper bits are zero; zero extension
compares only the meaningful low bits, allowing wide masks with arbitrary high
bits. Each lift remains an explicit abstract equality in the existing product
certificate.

A recursive AC canonicalizer flattens and sorts nested `&`, `|`, and `^`
subtrees before bounded polynomial expansion. Equal-cost `Plus -> Xor`
canonicalization is available when both operands are pure bitwise trees and the
linear kernel proves disjointness. Semi-linear recovery can retry with up to
four maximal repeated opaque subterms, excluding simple constant-mask wrappers.
All new equal-cost steps are deterministic algebraic descents and use existing
linear/semi-linear/ring proof rules. `src/proof/rewrite_proof.ml` is unchanged.

`test/round48_test.ml` covers dual-boundary candidate merging, `sext` and
high-bit-don't-care `uext` mask lifting, recursive majority-style AC/ring
cancellation, repeated opaque semi-linear recovery, disjoint-sum
canonicalization, and independent replay. The complete warning-clean
`make test` gate passes; the held-out balanced panel was not evaluated.

Final artifacts:

```text
/tmp/r48-smoke/out.jsonl
/tmp/r48-leeky-dev64/out.jsonl
/tmp/r48-l5/out.jsonl
/tmp/r48-core/out.jsonl
```

All 1,539 rows establish with zero refutations, errors, or audit timeout
verdicts. Leeky dev establishes all 884 rows; among 880 transformed rows, 833
strictly decrease and 461 reach or beat reference after a strict reduction.
Aggregate quality improves from `2.3475x` to `2.2310x`; all four controls remain
unchanged.

| Leeky dev panel | Baseline hits -> R48 hits | Baseline quality -> R48 quality | R48 strict reductions |
|---|---:|---:|---:|
| mba-capabilities-v1 | 33 -> 33 | 3.3337x -> 3.3374x | 71/71 |
| mba-capabilities-v2 | 34 -> 34 | 1.1037x -> 1.1062x | 43/44 |
| mba-composition-v1 | 47 -> 45 | 1.1365x -> 1.1549x | 52/54 |
| mba-extra-floor-v1 | 19 -> 22 | 1.4569x -> 1.3375x | 54/54 |
| mba-frontier64-v1 | 3 -> 0 | 22.7000x -> 22.9149x | 67/96 |
| mba-gaps-v1 | 55 -> 53 | 1.1124x -> 1.1137x | 72/72 |
| mba-interactions-v1 | 23 -> 22 | 0.9364x -> 0.9476x | 33/33 |
| mba-ladders-v1 | 39 -> 47 | 1.2743x -> 1.1645x | 72/72 |
| mba-long-frontier-v1 | 44 -> 41 | 1.6318x -> 1.8450x | 70/72 |
| mba-majority-v1 | 34 -> 33 | 1.3835x -> 1.3787x | 54/54 |
| mba-projection-v1 | 51 -> 46 | 1.1375x -> 1.3267x | 54/54 |
| mba-proof-context-v1 | 12 -> 12 | 1.5744x -> 1.5780x | 36/36 |
| mba-stress64-v1 | 0 -> 5 | 11.2614x -> 6.4660x | 83/96 |
| mba-tight-v1 | 68 -> 68 | 1.0377x -> 1.0395x | 72/72 |
| **Overall transformed** | **462 -> 461** | **2.3475x -> 2.2310x** | **833/880** |

| Regression gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 251/251 | 45 | 10.5590x -> 6.5524x | 132 / 36 / 83 | 249 |
| Refreshed core hard | 342/342 | 25* | 7.0702x -> 5.3601x | 89 / 218 / 34 | 329 |
| Regression smoke | 62/62 | 52* | 0.7846x -> 0.9590x | 5 / 48 / 9 | 60 |

`*` Core exact counts cover 341 rows with usable GT; smoke exact counts cover 58.
The requested smoke target is not met: `multivariate64__line_0000002` and
`oses__line_0000240` are net-neutral under eight workers, and smoke quality is
`0.9590x`. The bounded large-root compatibility gate preserves the flagship
giant-DAG tests but leaves `tigress_l6__target_3259` at size 195 in the
parallel gate. Stress coverage rises from zero to five hits and
long-frontier recovers to 41, while majority and proof-context do not achieve
the requested jumps. These are retained as explicit Round-49 blockers.

## Round-49 true overlap gating and small/medium DAG pipelines

Round 49 activates compound bitwise stopping only when a canonical compound atom
is observed both under a bitwise operator and directly in linear position.
Non-overlapping expressions take the one-pass compatibility path. For genuine
overlap, a stop-aware candidate of cost at most seven terminates the search;
otherwise the no-stop ring-bridged pass runs, with the compatibility producer
reserved for an empty-result fallback. Pure arithmetic DAG nodes bypass the
boundary-aware producer entirely. This removes the unconditional three-pass
CPU multiplier while retaining monotonic candidate choice.

Bitwise AC canonicalization is scoped to cost-256 ring roots immediately before
ring polynomial normalization. Its recursive canonicalizer also sorts
associative `Plus`/`Mul` children and records those steps as ring edges. The
semi-linear repeated-atom fallback reuses one nonuniform-mask analysis rather
than rescanning every subtree.

A four-round, 0.25-second zero-SMT DAG loop now runs before root polynomial
passes for non-linear-compatible expressions of cost 15–512 and again after
`Normalization.run` when useful. A separate early pure-polynomial pass handles
bounded expressions without bitwise operators. These changes make the six
full-pipeline diagnostics pass with independent replay:

```text
majority-v1 diagnostic:       89 -> 15
proof-context-v1 diagnostic:  87 -> 15
extra-floor-v1 diagnostic:   216 -> 11
tigress target_3259:       39055 -> 7
multivariate64 line 2:      2403 -> 3
OSES line 240:            564134 -> 1017
```

`test/round49_test.ml` exercises those exact six JSON cases through the full
preprocessing, normalization, OES, and CHS pipeline. The complete warning-clean
`make test` gate passes. `src/proof/rewrite_proof.ml` is unchanged, and the
held-out balanced panel was not evaluated.

Final artifacts:

```text
/tmp/r49-smoke/out.jsonl
/tmp/r49-leeky-dev64/out.jsonl
/tmp/r49-l5/out.jsonl
/tmp/r49-core/out.jsonl
```

All 1,539 rows establish with zero refutations, unknowns, errors, or audit
timeout verdicts. Leeky dev establishes all 884 rows; among 880 transformed
rows, 840 strictly decrease and 501 reach or beat reference after a strict
reduction. Aggregate transformed quality improves from `2.3475x` to `2.0179x`;
all four controls remain unchanged.

| Leeky dev panel | Baseline hits -> R49 hits | Baseline quality -> R49 quality | R49 strict reductions |
|---|---:|---:|---:|
| mba-capabilities-v1 | 33 -> 33 | 3.3337x -> 3.3321x | 71/71 |
| mba-capabilities-v2 | 34 -> 36 | 1.1037x -> 1.0929x | 43/44 |
| mba-composition-v1 | 47 -> 49 | 1.1365x -> 1.1235x | 52/54 |
| mba-extra-floor-v1 | 19 -> 34 | 1.4569x -> 1.0830x | 54/54 |
| mba-frontier64-v1 | 3 -> 3 | 22.7000x -> 18.6300x | 72/96 |
| mba-gaps-v1 | 55 -> 56 | 1.1124x -> 1.0785x | 72/72 |
| mba-interactions-v1 | 23 -> 22 | 0.9364x -> 0.9484x | 33/33 |
| mba-ladders-v1 | 39 -> 49 | 1.2743x -> 1.1092x | 72/72 |
| mba-long-frontier-v1 | 44 -> 38 | 1.6318x -> 1.5923x | 71/72 |
| mba-majority-v1 | 34 -> 37 | 1.3835x -> 1.0900x | 54/54 |
| mba-projection-v1 | 51 -> 44 | 1.1375x -> 1.3865x | 54/54 |
| mba-proof-context-v1 | 12 -> 24 | 1.5744x -> 1.0225x | 36/36 |
| mba-stress64-v1 | 0 -> 7 | 11.2614x -> 5.7388x | 84/96 |
| mba-tight-v1 | 68 -> 69 | 1.0377x -> 1.0226x | 72/72 |
| **Overall transformed** | **462 -> 501** | **2.3475x -> 2.0179x** | **840/880** |

| Regression gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 251/251 | 56 | 10.5590x -> 6.5135x | 139 / 34 / 78 | 247 |
| Refreshed core hard | 342/342 | 66* | 7.0702x -> 5.2885x | 150 / 141 / 50 | 323 |
| Regression smoke | 62/62 | 53* | 0.7846x -> 0.9105x | 4 / 51 / 7 | 62 |

`*` Core exact counts cover 341 rows with usable GT; smoke exact counts cover 58.
The mandatory smoke strict-decrease condition is restored, and all six targeted
pipeline tests reach their requested bounds. The aggregate smoke quality and
exact-count targets are still missed (`0.9105x`, `53/58`) because several OMVLL
rows take larger but verified local minima under eight-worker scheduling.
Projection and long-frontier remain the main dev regressions; the requested
majority/proof-context/extra-floor jumps improve substantially but do not reach
the aspirational panel targets.

## Round-50 pipeline ordering and milestone held-out evaluation

Round 50 raises the linear normalization window for medium roots while retaining
a conservative 10,000-cost operational guard: the literal 16,384 window caused
the established 1.3-million-node Tigress flagship to exhaust its five-second
budget after shrinking to a 13,466-node intermediate. The resulting bounded
window recovers medium Tigress reductions while preserving
`tigress_lvl_8__target_1016 -> 13`. Candidate search now falls back lazily to the
compatibility linear producer only when the enhanced candidate list does not
certify.

The first small/medium zero-SMT DAG loop was moved after root minterm,
PolySim, disjoint-component, linear-group, complementary-atom, and
correlated-null passes. The post-`Normalization.run` loop remains. Producer
boundary scanning was raised from 64 to 256 nodes. Pure polynomial roots receive
an early zero-SMT polynomial reduction, which restores the multivariate smoke
case under parallel load.

`test/round50_test.ml` exercises the giant Tigress flagship, target 375, and the
projection diagnostic through the full pipeline. The flagship remains exact;
target 375 reduces to 117–130 rather than its size-5 reference, and the
projection diagnostic reduces to 42 rather than 11. These misses are retained
explicitly. The complete warning-clean `make test` gate passes, and
`src/proof/rewrite_proof.ml` is unchanged.

Final non-held-out artifacts:

```text
/tmp/r50-smoke/out.jsonl
/tmp/r50-leeky-dev64/out.jsonl
/tmp/r50-l5/out.jsonl
/tmp/r50-core/out.jsonl
```

All 1,539 non-held-out rows establish with zero refutations, unknowns, errors,
or audit timeout verdicts. Leeky dev establishes all 884 rows; among 880
transformed rows, 812 strictly decrease and 489 reach or beat reference after a
strict reduction. Aggregate quality changes from `2.3475x` to `2.3306x`; all
four controls remain unchanged.

| Leeky dev panel | Baseline hits -> R50 hits | Baseline quality -> R50 quality | R50 strict reductions |
|---|---:|---:|---:|
| mba-capabilities-v1 | 33 -> 33 | 3.3337x -> 3.3356x | 71/71 |
| mba-capabilities-v2 | 34 -> 34 | 1.1037x -> 1.1000x | 43/44 |
| mba-composition-v1 | 47 -> 47 | 1.1365x -> 1.1300x | 52/54 |
| mba-extra-floor-v1 | 19 -> 30 | 1.4569x -> 1.1429x | 54/54 |
| mba-frontier64-v1 | 3 -> 1 | 22.7000x -> 47.0650x | 47/96 |
| mba-gaps-v1 | 55 -> 53 | 1.1124x -> 1.1984x | 71/72 |
| mba-interactions-v1 | 23 -> 23 | 0.9364x -> 0.9368x | 33/33 |
| mba-ladders-v1 | 39 -> 48 | 1.2743x -> 1.1363x | 72/72 |
| mba-long-frontier-v1 | 44 -> 40 | 1.6318x -> 1.6668x | 70/72 |
| mba-majority-v1 | 34 -> 37 | 1.3835x -> 1.0900x | 54/54 |
| mba-projection-v1 | 51 -> 45 | 1.1375x -> 1.3651x | 54/54 |
| mba-proof-context-v1 | 12 -> 24 | 1.5744x -> 1.0290x | 36/36 |
| mba-stress64-v1 | 0 -> 5 | 11.2614x -> 7.2619x | 83/96 |
| mba-tight-v1 | 68 -> 69 | 1.0377x -> 1.0226x | 72/72 |
| **Overall transformed** | **462 -> 489** | **2.3475x -> 2.3306x** | **812/880** |

| Regression gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 251/251 | 51 | 10.5590x -> 6.8170x | 140 / 38 / 73 | 249 |
| Refreshed core hard | 342/342 | 35* | 7.0702x -> 5.4095x | 123 / 182 / 36 | 325 |
| Regression smoke | 62/62 | 53* | 0.7846x -> 0.9113x | 5 / 50 / 7 | 62 |

`*` Core exact counts cover 341 rows with usable GT; smoke exact counts cover 58.
The requested smoke, dev, Tigress, and core quality targets are not met despite
zero refutations and full establishment. Projection and frontier regressions
remain the dominant dev failures.

### Milestone-50 held-out balanced64 evaluation

The frozen Round-50 build was evaluated exactly once on the 120-case held-out
balanced panel. No individual held-out expression or result was inspected, and
no code or configuration was changed afterward.

```text
/tmp/r50-leeky-heldout/out.jsonl
```

Aggregate-only results:

```text
Total:                    120
Established:              119/120
Direct/compositional:     32 / 87
Refuted/error/unknown:    0 / 0 / 0
Audit timeout:            1
Transformed established:  111/112
Strict transformed:       108/112
Reference hits:           51/112 (45.5%)
Transformed quality:      1.8835x over 111 established transformed rows
Controls established:     8/8
Controls <= reference:    8/8
Controls unchanged:       8/8
Control quality:          1.0000x
```

Against the Round-44 zero-tuning held-out baseline (`50/112` hits, `2.2599x`,
`111/112` strict transformed, `8/8` unchanged controls), the frozen Round-50
build gains one reference hit and improves established-case quality, while one
transformed row times out and strict-reduction coverage drops to 108/112. Per
the anti-overfitting rule, the timeout was not replayed or investigated.

## Round-51 bounded low-k proofs and arity-aware phase ordering

Round 51 closes the unbounded `dag-lowk-homomorphism` path. Bounded-SMT DAG
passes now consider low-k candidates only through cost 256, attempt at most six
per pass, and give every compositional check an explicit 0.15-second timeout.
This prevents one low-k subtree from consuming the full solver and global
budgets before previously proved DAG work is committed.

The pre-root small/medium zero-SMT loop is restored for roots with at most eight
variables. Higher-arity roots reach disjoint-component and root linear grouping
first, while the post-`Normalization.run` loop remains unrestricted. Linear
boundary scanning returns to 64 nodes. Pure polynomial roots retain the early
zero-SMT polynomial pass.

The requested literal 16,384 normalization window was tested but caused the
1.3-million-node Tigress flagship to time out at a 13,466-node intermediate.
The final implementation therefore uses a conservative 10,000-cost operational
window. `tigress_lvl_8__target_1016` recovers beyond the requested bound to size
9, while `tigress_lvl_6__target_375` remains at size 123 in the authoritative
parallel core run and the projection diagnostic remains at size 42.

`test/round51_test.ml` covers the giant Tigress flagship, target 375, the
projection diagnostic, and an exact PLDI polynomial case through the full
pipeline with independent replay. The complete warning-clean `make test` gate
passes. `src/proof/rewrite_proof.ml` is unchanged, and the held-out balanced set
was not run in Round 51.

Final artifacts:

```text
/tmp/r51-smoke/out.jsonl
/tmp/r51-leeky-dev64/out.jsonl
/tmp/r51-l5/out.jsonl
/tmp/r51-core/out.jsonl
```

All 1,539 rows establish with zero refutations, unknowns, errors, or audit
timeout verdicts. Leeky dev establishes all 884 rows; among 880 transformed
rows, 840 strictly decrease and 490 reach or beat reference after a strict
reduction. Aggregate quality changes from `2.3475x` to `2.2539x`; all four
controls remain unchanged.

| Leeky dev panel | Baseline hits -> R51 hits | Baseline quality -> R51 quality | R51 strict reductions |
|---|---:|---:|---:|
| mba-capabilities-v1 | 33 -> 33 | 3.3337x -> 3.3321x | 71/71 |
| mba-capabilities-v2 | 34 -> 36 | 1.1037x -> 1.0929x | 43/44 |
| mba-composition-v1 | 47 -> 47 | 1.1365x -> 1.1365x | 52/54 |
| mba-extra-floor-v1 | 19 -> 29 | 1.4569x -> 1.1921x | 54/54 |
| mba-frontier64-v1 | 3 -> 0 | 22.7000x -> 39.4817x | 69/96 |
| mba-gaps-v1 | 55 -> 57 | 1.1124x -> 1.0668x | 72/72 |
| mba-interactions-v1 | 23 -> 22 | 0.9364x -> 0.9484x | 33/33 |
| mba-ladders-v1 | 39 -> 48 | 1.2743x -> 1.1088x | 72/72 |
| mba-long-frontier-v1 | 44 -> 39 | 1.6318x -> 1.6869x | 70/72 |
| mba-majority-v1 | 34 -> 36 | 1.3835x -> 1.1262x | 54/54 |
| mba-projection-v1 | 51 -> 47 | 1.1375x -> 1.3021x | 54/54 |
| mba-proof-context-v1 | 12 -> 24 | 1.5744x -> 1.0271x | 36/36 |
| mba-stress64-v1 | 0 -> 3 | 11.2614x -> 6.8719x | 88/96 |
| mba-tight-v1 | 68 -> 69 | 1.0377x -> 1.0262x | 72/72 |
| **Overall transformed** | **462 -> 490** | **2.3475x -> 2.2539x** | **840/880** |

| Regression gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 251/251 | 56 | 10.5590x -> 5.8743x | 150 / 39 / 62 | 251 |
| Refreshed core hard | 342/342 | 71* | 7.0702x -> 4.5849x | 161 / 144 / 36 | 332 |
| Regression smoke | 62/62 | 54* | 0.7846x -> 0.8026x | 5 / 51 / 6 | 62 |

`*` Core exact counts cover 341 rows with usable GT; smoke exact counts cover 58.
Round 51 meets the requested strict-decrease and exact-count gates for smoke,
Tigress L5, and core hard. Smoke quality narrowly misses the `0.795x` target at
`0.8026x`; dev quality/hits, projection recovery, target 375 exactness, and the
core `<4.4x` target also remain unmet. The strongest result is the restoration
of all 251 shrunk L5 rows to strict decreases with 56 new exact-or-better
outputs, alongside 71 core exacts and the Tigress flagship reaching size 9.

## Round-51B full corpus prune sweep #2

The exact frozen `7d00751` build was audited over the remaining 1,983
`all_non_exact` rows with the R18 configuration, eight workers, `mba_equiv`, and
independent `mba_proof` replay. No source or dataset-generation changes were
made, and `scripts/build_hard_dataset.py` was not run.

Retained artifacts:

```text
/tmp/r51-l5/out.jsonl
/tmp/r51b-l6/out.jsonl
/tmp/r51b-l7/out.jsonl
/tmp/r51b-l8/out.jsonl
/tmp/r51b-other/out.jsonl
```

All 1,983 newly audited rows establish directly in the parallel runs with zero
refutations, unknowns, errors, or audit timeouts. Combined with the existing
251-row L5 artifact, the complete 2,234-row frontier is `2,234/2,234`
established with zero refutations. Exact-or-better counts cover 2,233 rows with
usable GT; the one missing GT is in QSynth EA.

| Suite | Established | Exact <= GT | Quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Tigress L5 | 251/251 | 56 | 10.5590x -> 5.8743x | 150 / 39 / 62 |
| Tigress L6 | 272/272 | 69 | 16.9389x -> 8.9407x | 184 / 21 / 67 |
| Tigress L7 | 301/301 | 70 | 26.4694x -> 13.4537x | 189 / 39 / 73 |
| Tigress L8 | 335/335 | 60 | 45.1993x -> 26.5941x | 215 / 33 / 87 |
| C-MBA Obfuscator | 54/54 | 8 | 5.4951x -> 4.8176x | 25 / 21 / 8 |
| FloKI | 17/17 | 3 | 3.9794x -> 3.0248x | 5 / 10 / 2 |
| Loki | 4/4 | 0 | 26.3788x -> 27.6493x | 0 / 2 / 2 |
| Loki Tiny | 4/4 | 2 | 12.8857x -> 4.2192x | 2 / 2 / 0 |
| MBA Flatten | 389/389 | 126 | 1.3074x -> 1.1662x | 187 / 172 / 30 |
| MBA-Obfuscator nonlinear | 38/38 | 2 | 1.2833x -> 1.1938x | 3 / 35 / 0 |
| NeuReduce | 24/24 | 1 | 1.1310x -> 1.1289x | 1 / 23 / 0 |
| OMVLL | 132/132 | 58 | 5.2713x -> 2.4152x | 92 / 17 / 23 |
| OSES | 27/27 | 0 | 1.8138x -> 1.7993x | 4 / 18 / 5 |
| PLDI Non-Poly | 73/73 | 3 | 1.3809x -> 1.3608x | 4 / 68 / 1 |
| PLDI Poly | 201/201 | 91 | 1.2995x -> 1.1185x | 142 / 27 / 32 |
| QSynth EA | 112/112 | 35* | 2.0635x -> 1.3856x | 73 / 25 / 13 |
| **Remaining 1,983** | **1,983/1,983** | **528*** | **6.4029x -> 4.2826x** | **1,126 / 513 / 343** |
| **Complete 2,234** | **2,234/2,234** | **584*** | **6.7732x -> 4.4375x** | **1,276 / 552 / 405** |

`*` QSynth EA has 111/112 rows with usable GT, so aggregate exact counts cover
1,982/1,983 newly audited rows and 2,233/2,234 complete frontier rows. All
counts above are authoritative parallel results; no isolated replay was needed.

## Round-52 factored linear reconstruction and distributive pullout

Round 52 extends linear-MBA reconstruction with shifted three/four-value Boolean
forms, common signed-coefficient buckets, and bounded signed-GCD extraction.
Möbius terms with a shared magnitude are now combined into one signed inner sum
and scaled once. The compatibility producer remains proof-gated by
`linear_mba_mod2w`.

Scalar multiplication and constant shifts now participate in boundary-overlap
analysis. Constant-scaled multiplication is recorded as a direct linear
candidate before descending, while constant shifts are paired with their
power-of-two multiplication form through a ring bridge. Non-constant product
scalar extraction still precedes stop handling.

A bounded common-factor pullout pass handles additive terms sharing flat
multiplicative factors and certifies every rewrite with `ring_mod2w`. It runs
before DAG linear/semi-linear cleanup so newly exposed masked sums can simplify
further. Older dataset-backed tests were updated to use the rebuilt frontier
paths without rebuilding any dataset during this round.

`test/round52_test.ml` exercises five full-pipeline frontier cases with
independent replay. The selected cases improve as follows, but do not all reach
the requested references:

```text
mba_flatten line 1870: 472 -> 16   (reference 11)
PLDI Poly line 682:     63 -> 30   (reference 21)
Tigress target 1349: 15770 -> 209  (reference 5)
Tigress target 6350:  4747 -> 461  (reference 5)
C-MBA target 483:     6686 -> 291  (reference 9)
```

The complete warning-clean `make test` gate passes. `src/proof/rewrite_proof.ml`
is unchanged, and the held-out balanced set was not run.

Final artifacts:

```text
/tmp/r52-smoke/out.jsonl
/tmp/r52-l5/out.jsonl
/tmp/r52-core/out.jsonl
/tmp/r52-leeky-dev64/out.jsonl
```

All 1,475 rows establish with zero refutations, unknowns, errors, or audit
timeout verdicts. Regression smoke returns 62/62 strict decreases, 55/58 exact,
and `0.7995x`, satisfying the requested gate. Leeky dev establishes all 884
rows; among 880 transformed rows, 839 strictly decrease and 505 reach or beat
reference after a strict reduction. Aggregate dev quality improves from
`2.3475x` to `2.1414x`; all four controls remain unchanged.

| Leeky dev panel | Baseline hits -> R52 hits | Baseline quality -> R52 quality | R52 strict reductions |
|---|---:|---:|---:|
| mba-capabilities-v1 | 33 -> 30 | 3.3337x -> 3.0560x | 71/71 |
| mba-capabilities-v2 | 34 -> 33 | 1.1037x -> 1.1759x | 43/44 |
| mba-composition-v1 | 47 -> 49 | 1.1365x -> 1.1294x | 52/54 |
| mba-extra-floor-v1 | 19 -> 29 | 1.4569x -> 1.1921x | 54/54 |
| mba-frontier64-v1 | 3 -> 0 | 22.7000x -> 36.5433x | 67/96 |
| mba-gaps-v1 | 55 -> 59 | 1.1124x -> 1.0406x | 72/72 |
| mba-interactions-v1 | 23 -> 24 | 0.9364x -> 0.9332x | 33/33 |
| mba-ladders-v1 | 39 -> 48 | 1.2743x -> 1.1087x | 72/72 |
| mba-long-frontier-v1 | 44 -> 46 | 1.6318x -> 1.5733x | 70/72 |
| mba-majority-v1 | 34 -> 36 | 1.3835x -> 1.1262x | 54/54 |
| mba-projection-v1 | 51 -> 52 | 1.1375x -> 1.0992x | 54/54 |
| mba-proof-context-v1 | 12 -> 24 | 1.5744x -> 1.0271x | 36/36 |
| mba-stress64-v1 | 0 -> 9 | 11.2614x -> 5.6473x | 89/96 |
| mba-tight-v1 | 68 -> 66 | 1.0377x -> 1.0395x | 72/72 |
| **Overall transformed** | **462 -> 505** | **2.3475x -> 2.1414x** | **839/880** |

| Regression gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 195/195 | 17 | 10.0348x -> 7.6053x | 69 / 97 / 29 | 193 |
| Refreshed core hard | 334/334 | 43 | 7.0211x -> 5.3813x | 138 / 159 / 37 | 318 |
| Regression smoke | 62/62 | 55* | 0.7846x -> 0.7995x | 6 / 50 / 6 | 62 |

`*` Smoke exact counts cover 58 rows with usable GT. The strongest dev gains are
in stress, projection, long-frontier, gaps, and proof-context. Frontier and
capabilities regress, and the targeted scalar-boundary Tigress cases remain far
above reference. These are retained as explicit follow-up items.

## Round-53 multi-mode opaque probing and complement bridges

Round 53 exposes every successful opaque abstraction mode through
`probe_opaque_atoms_list`. Operator, arithmetic, shared, and maximal-repeated
candidates are deduplicated and sorted by cost; root probing tries up to three
candidates rather than allowing the first unprovable abstraction to shadow the
rest. Two-atom templates retain sum/difference/bitwise forms, while three-atom
probes add sum, signed-sum, and single-atom templates.

Post-normalization roots between cost 9 and 1024 receive a reserved 0.75-second
probe attempt when global budgets permit. Accepted candidates immediately run
product peeling, semi-linear cleanup, and one zero-SMT DAG pass. This closes the
32/64-bit product-shell diagnostics `target_1349` and `target_1417` exactly.

A ring-NOT bridge rewrites ring-position `~A` to `-1-A` through
`linear_mba_mod2w` before ring normalization. Complementary slicing now also
bridges `uext(~low)` to `(2^low_width-1)-uext(low)` when the positive extension
occurs in the same expression. DAG complementary-slice proofs are forbidden in
zero-SMT mode and explicitly capped at 0.15 seconds. Existing extension/mask
and product peeling paths close targets 2923 and 4853 exactly.

`test/round53_test.ml` covers six full-pipeline Tigress diagnostics with
independent replay. Four reach exact size 5; wide target 1776 reduces to 568 and
target 1514 reduces to 115. The complete warning-clean `make test` gate passes.
`src/proof/rewrite_proof.ml` is unchanged, and the held-out balanced set was not
run.

Final artifacts:

```text
/tmp/r53-smoke/out.jsonl
/tmp/r53-l5/out.jsonl
/tmp/r53-core/out.jsonl
/tmp/r53-leeky-dev64/out.jsonl
```

All 1,475 rows establish with zero refutations, unknowns, errors, or audit
timeout verdicts. Leeky dev establishes all 884 rows; among 880 transformed
rows, 857 strictly decrease and 509 reach or beat reference after a strict
reduction. Aggregate quality improves from `2.3475x` to `1.9969x`; all four
controls remain unchanged.

| Leeky dev panel | Baseline hits -> R53 hits | Baseline quality -> R53 quality | R53 strict reductions |
|---|---:|---:|---:|
| mba-capabilities-v1 | 33 -> 30 | 3.3337x -> 3.0560x | 71/71 |
| mba-capabilities-v2 | 34 -> 33 | 1.1037x -> 1.1759x | 43/44 |
| mba-composition-v1 | 47 -> 49 | 1.1365x -> 1.1294x | 52/54 |
| mba-extra-floor-v1 | 19 -> 29 | 1.4569x -> 1.1921x | 54/54 |
| mba-frontier64-v1 | 3 -> 2 | 22.7000x -> 19.7809x | 82/96 |
| mba-gaps-v1 | 55 -> 59 | 1.1124x -> 1.0367x | 72/72 |
| mba-interactions-v1 | 23 -> 24 | 0.9364x -> 0.9332x | 33/33 |
| mba-ladders-v1 | 39 -> 49 | 1.2743x -> 1.1045x | 72/72 |
| mba-long-frontier-v1 | 44 -> 49 | 1.6318x -> 1.4359x | 72/72 |
| mba-majority-v1 | 34 -> 36 | 1.3835x -> 1.1262x | 54/54 |
| mba-projection-v1 | 51 -> 52 | 1.1375x -> 1.0992x | 54/54 |
| mba-proof-context-v1 | 12 -> 24 | 1.5744x -> 1.0271x | 36/36 |
| mba-stress64-v1 | 0 -> 7 | 11.2614x -> 5.9239x | 90/96 |
| mba-tight-v1 | 68 -> 66 | 1.0377x -> 1.0395x | 72/72 |
| **Overall transformed** | **462 -> 509** | **2.3475x -> 1.9969x** | **857/880** |

| Regression gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 195/195 | 25 | 10.0348x -> 9.0348x | 67 / 50 / 78 | 194 |
| Refreshed core hard | 334/334 | 51 | 7.0211x -> 4.3354x | 157 / 126 / 51 | 324 |
| Regression smoke | 62/62 | 55* | 0.7846x -> 0.8107x | 4 / 50 / 8 | 62 |

`*` Smoke exact counts cover 58 rows with usable GT. Round 53 sets a new dev
aggregate quality record and meets the dev/core quality goals. The smoke exact
and strict-decrease goals pass, but quality narrowly misses `0.80x` at
`0.8107x`. The L5 exact/geomean goals also remain unmet; wide complementary
cases such as target 1776 need further ring exposure.

## Round-53B full corpus prune sweep #3 and held-out check

The exact frozen `0dad3c7` build was audited over the remaining 1,455 frontier
rows with the R18 configuration, eight workers, `mba_equiv`, and independent
`mba_proof` replay. No source or dataset-generation changes were made, and
`build_hard_dataset.py` was not run.

Retained artifacts:

```text
/tmp/r53-l5/out.jsonl
/tmp/r53b-l6/out.jsonl
/tmp/r53b-l7/out.jsonl
/tmp/r53b-l8/out.jsonl
/tmp/r53b-other/out.jsonl
/tmp/r53b-leeky-heldout/out.jsonl
```

All 1,455 newly audited frontier rows establish directly with zero refutations,
unknowns, errors, or audit timeouts. Combined with the existing 195-row L5
artifact, the complete 1,650-row frontier is `1,650/1,650` established with zero
refutations and usable GT for every row.

| Suite | Established | Exact <= GT | Quality before -> after | Better / equal / worse |
|---|---:|---:|---:|---:|
| Tigress L5 | 195/195 | 25 | 10.0348x -> 9.0348x | 67 / 50 / 78 |
| Tigress L6 | 203/203 | 32 | 19.4922x -> 12.9197x | 86 / 24 / 93 |
| Tigress L7 | 231/231 | 26 | 30.0100x -> 19.5120x | 113 / 39 / 79 |
| Tigress L8 | 275/275 | 27 | 55.0190x -> 48.7002x | 126 / 50 / 99 |
| C-MBA Obfuscator | 46/46 | 1 | 6.3539x -> 6.9692x | 14 / 23 / 9 |
| FloKI | 14/14 | 0 | 3.9277x -> 3.8564x | 3 / 10 / 1 |
| Loki | 4/4 | 1 | 27.6493x -> 15.7314x | 1 / 2 / 1 |
| Loki Tiny | 2/2 | 0 | 17.8014x -> 17.8014x | 0 / 2 / 0 |
| MBA Flatten | 263/263 | 80 | 1.2989x -> 1.1108x | 143 / 98 / 22 |
| MBA-Obfuscator nonlinear | 36/36 | 7 | 1.2483x -> 1.0220x | 9 / 27 / 0 |
| NeuReduce | 23/23 | 3 | 1.1349x -> 1.1011x | 3 / 20 / 0 |
| OMVLL | 74/74 | 10 | 5.1340x -> 3.9337x | 30 / 21 / 23 |
| OSES | 27/27 | 2 | 1.7993x -> 1.7036x | 6 / 21 / 0 |
| PLDI Non-Poly | 70/70 | 24 | 1.3836x -> 1.1205x | 41 / 25 / 4 |
| PLDI Poly | 110/110 | 42 | 1.3014x -> 1.0857x | 75 / 26 / 9 |
| QSynth EA | 77/77 | 6 | 1.6969x -> 1.6187x | 22 / 44 / 11 |
| **Remaining 1,455** | **1,455/1,455** | **261** | **7.4555x -> 5.9701x** | **672 / 432 / 351** |
| **Complete 1,650** | **1,650/1,650** | **286** | **7.7219x -> 6.2697x** | **739 / 482 / 429** |

### Milestone-53 held-out balanced64 check

The same frozen build was evaluated exactly once on the 120-case held-out
balanced panel. No individual held-out expression or result was inspected, and
no tuning or code change followed the evaluation.

Aggregate-only results:

```text
Total established:         120/120
Direct/compositional:      29 / 91
Refuted/unknown/error:     0 / 0 / 0
Audit timeouts:            0
Transformed established:   112/112
Strict transformed:        111/112
Reference hits:            52/112 (46.4%)
Transformed quality:       1.7091x
Controls established:      8/8
Controls <= reference:     8/8
Controls unchanged:        8/8
Control quality:           1.0000x
```

Compared with the Round-44 zero-tuning held-out baseline (`50/112` hits,
`2.2599x`, `111/112` strict, `8/8` unchanged controls), Round 53B gains two
reference hits and improves transformed quality to `1.7091x` while preserving
strict coverage and all controls. Compared with the Milestone-50 check
(`51/112`, `1.8835x`, one timeout), it gains one hit, improves quality, and
establishes the previously timed-out aggregate row. Per the anti-overfitting
rule, no individual held-out case was examined.

## Round-54 masked GF(2), repeated-dead abstraction, and general factoring

Round 54 adds a DAG-memoized masked-XOR normalizer for constants, NOT, XOR,
constant masks, constant ORs, and provably disjoint bitwise terms. It maintains
an exact `constant XOR (atom & mask)` representation with at most 48 opaque
atoms and certifies candidates through the semi-linear kernel or a bounded
0.50-second SMT fallback. The pass runs both at the root and inside DAG
normalization.

`abstract_pair` now soundly abstracts a left-only compound node when it has at
least two parent edges and contains no node occurring on the right. Positive and
negative Bitwuzla cross-tests cover dead nonlinear cancellation and unequal-mask
counterexamples. Concrete solving remains the fail-closed fallback.

All non-shared bitwise roots above cost 512 now receive a 1.2-second zero-SMT
prepass; shared roots retain 1.5 seconds. Linear reconstruction additionally
offers `1+B -> -(~B)`, common-factor pullout accepts any strictly profitable
shared factor, and ring-NOT expansion permits up to 1,024 monomials.

`test/round54_test.ml` covers the capabilities, frontier, stress, De Morgan, and
factor-pullout diagnostics with independent replay. Capabilities reduces
`12,344 -> 431`, frontier `2,119 -> ~615`, stress remains net-neutral at 3,066,
MBA Flatten line 46 reaches exact size 5, and C-MBA target 1565 reaches exact
size 11. The complete warning-clean `make test` gate passes. The held-out
balanced set was not run.

Final artifacts:

```text
/tmp/r54-smoke/out.jsonl
/tmp/r54-leeky-dev64/out.jsonl
/tmp/r54-l5/out.jsonl
/tmp/r54-core/out.jsonl
```

All 1,444 rows establish with zero refutations, unknowns, errors, or audit
timeout verdicts. Leeky dev establishes all 884 rows; among 880 transformed
rows, 849 strictly decrease and 516 reach or beat reference after a strict
reduction. Aggregate quality improves from `2.3475x` to `1.9197x`; all four
controls remain unchanged.

| Leeky dev panel | Baseline hits -> R54 hits | Baseline quality -> R54 quality | R54 strict reductions |
|---|---:|---:|---:|
| mba-capabilities-v1 | 33 -> 30 | 3.3337x -> 2.2104x | 70/71 |
| mba-capabilities-v2 | 34 -> 33 | 1.1037x -> 1.1695x | 43/44 |
| mba-composition-v1 | 47 -> 50 | 1.1365x -> 1.1214x | 52/54 |
| mba-extra-floor-v1 | 19 -> 27 | 1.4569x -> 1.2465x | 54/54 |
| mba-frontier64-v1 | 3 -> 1 | 22.7000x -> 19.6621x | 77/96 |
| mba-gaps-v1 | 55 -> 60 | 1.1124x -> 1.0299x | 72/72 |
| mba-interactions-v1 | 23 -> 28 | 0.9364x -> 0.9139x | 33/33 |
| mba-ladders-v1 | 39 -> 50 | 1.2743x -> 1.1021x | 72/72 |
| mba-long-frontier-v1 | 44 -> 49 | 1.6318x -> 1.4432x | 72/72 |
| mba-majority-v1 | 34 -> 36 | 1.3835x -> 1.1241x | 54/54 |
| mba-projection-v1 | 51 -> 52 | 1.1375x -> 1.0992x | 54/54 |
| mba-proof-context-v1 | 12 -> 24 | 1.5744x -> 1.0271x | 36/36 |
| mba-stress64-v1 | 0 -> 9 | 11.2614x -> 5.2682x | 88/96 |
| mba-tight-v1 | 68 -> 67 | 1.0377x -> 1.0311x | 72/72 |
| **Overall transformed** | **462 -> 516** | **2.3475x -> 1.9197x** | **849/880** |

| Regression gate | Established | Exact <= GT | Quality before -> after | Better / equal / worse | Strict decreases |
|---|---:|---:|---:|---:|---:|
| Shrunk Tigress L5 | 170/170 | 3 | 12.5127x -> 11.5816x | 43 / 111 / 16 | 169 |
| Refreshed core hard | 328/328 | 22 | 7.1129x -> 5.5708x | 78 / 222 / 28 | 314 |
| Regression smoke | 62/62 | 54* | 0.7846x -> 0.9735x | 7 / 49 / 6 | 62 |

`*` Smoke exact counts cover 58 rows with usable GT. Round 54 improves dev
aggregate quality and several panels, but misses the requested capabilities,
frontier, stress, L5/core, and smoke quality targets. The universal prepass
strictly reduces more dev cases but changes several smoke outputs to larger
verified local minima; stress diagnostic `7a3c5b...` remains the clearest
partial-work blocker.

## Round-56 zero-SMT masked-GF2 proof fast path

Round 56 adds a DAG-memoized masked-XOR equality checker at the front of
`semilinear_mba_mod2w`. It supports constants, NOT, XOR, constant AND/OR masks,
and provably disjoint AND/OR forms with up to 64 opaque atoms, falling back to
the existing semi-linear verifier on inequality or limits. Positive ten-atom
and negative unequal-mask/overlapping-OR Bitwuzla cross-tests are permanent.
All 0.50-second GF2 SMT fallbacks were removed; root and DAG GF2 candidates now
require compositional zero-SMT certification.

The universal bitwise prepass remains at 1.2 seconds for non-shared bitwise
roots and 1.5 seconds for shared roots, with post-DAG GF2 recovery and bounded
bitwise-AC work. Linear reconstruction retains De Morgan constant absorption,
general factor pullout, and expanded ring-NOT cancellation. `test/round55_test`
and the complete warning-clean `make test` gate pass.

Final artifacts:

```text
/tmp/r56-smoke/out.jsonl
/tmp/r56-leeky-dev64/out.jsonl
/tmp/r56-l5/out.jsonl
/tmp/r56-core/out.jsonl
```

All 1,444 rows establish with zero refutations, unknowns, errors, or audit
timeouts.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 525* | 8.4523x -> 1.8831x | 844/884 |
| Shrunk Tigress L5 | 170/170 | 2 | 12.5127x -> 13.5060x | 167/170 |
| Refreshed core hard | 328/328 | 21 | 7.1129x -> 5.8198x | 309/328 |
| Regression smoke | 62/62 | 56** | 0.7846x -> 0.8018x | 62/62 |

`*` The Leeky count includes four controls; transformed-only scoring remains
separate in the retained JSONL. `**` Smoke exact counts cover 58 usable-GT rows.
Round 56 sets new exact-count records on smoke and the dev aggregate and keeps
all proofs fail-closed, but misses the requested smoke quality, L5, core, and
capabilities/frontier targets. L5 quality regresses and remains the primary
follow-up.

## Round-77 low-k and ring-NOT widening

Round 77 adds unit multiplication folding inside low-k pushdown, arithmetic
negative-sum peepholes, width-correct low-k re-extension, broader guarded low-k
DAG eligibility, and wider ring-NOT polynomial cancellation with commutative
bitwise bridges. `test/round77_test.ml` passes and the project builds
warning-clean.

Artifacts are `/tmp/r77-smoke/out.jsonl` and `/tmp/r77-v2-core64/out.jsonl`.
All 722 rows establish with zero refutations, unknowns, errors, or timeouts.
A follow-up audit fixed ring-NOT traversal so bitwise `And`/`Or`/`Xor` children
remain opaque rather than recursively expanding `~b` into `-1-b`. The corrected
smoke gate restores `target_3218 -> 5`, establishes 62/62 strict rows with
57/58 exact and `0.8032x`, and passes the complete warning-clean `make test`.
The earlier Leeky-v2 core artifact remains 336/660 exact at `2.2601x`.

## Round-72B soundness correction

The two-variable exact solver is restricted to Boolean bases with zero at
assignment `(0,0)` and only emits un-offset common-scalar forms when the outer
offset is zero. This removes an invalid complemented-basis producer caught by
Round-44 sampling. Branchless selector lifting now handles commuted AND/XOR
operands. The full warning-clean `make test` gate passes.

The corrected smoke gate establishes 62/62 strict rows with 57/58 exact and
`0.8032x`, zero refutations. The refreshed core gate establishes 237/238 in
parallel with one contention unknown. The previously staged 122-row M/P/N input
used symlinks into the subsequently pruned frontier; after pruning, 58 links no
longer resolve, while all 64 retained rows establish. The earlier complete
122-row run remains the authoritative pre-prune measurement.

## Round-74 prune sweep #6 and held-out checkpoint

The unchanged `a79118d7` build audited all 1,022 remaining frontier rows. All
rows establish with zero refutations; one L5 parallel unknown establishes in
isolated replay. Retained artifacts are `/tmp/r74-l5`, `l5-isolated`, `l6`,
`l7`, `l8`, and `other`.

After applying all 34 cumulative overlays, the rebuilt frontier contains 924
non-exact rows, zero untested rows, 238 core-hard rows, and 62 smoke rows. The
corpus scoreboard is 54,094 proved, 0 refuted, and 51,724/52,648
exact-or-better (`98.245%`).

Milestone-74 held-out evaluation was run exactly once and inspected only in
aggregate: 120/120 established, 0 refutations/timeouts, 112/112 transformed
strict reductions, 53/112 reference hits, transformed quality `1.7397x`, and
8/8 controls unchanged at `1.0000x`. No individual held-out case was inspected.

## Round-73B sprint: allocation-free factored3 masks

Round 73B precomputes the 15-entry truth masks for each side of the three-variable
factored Boolean search and constructs AST candidates only after an AND/OR/XOR
mask match. This removes thousands of transient allocations per truth table.

Artifacts are `/tmp/r73b-smoke/out.jsonl` and
`/tmp/r73b-leeky-dev64/out.jsonl`. All 946 rows establish with zero refutations,
unknowns, errors, or timeouts.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 592* | 8.4523x -> 1.8326x | 877/884 |
| Regression smoke | 62/62 | 57** | 0.7846x -> 0.8032x | 62/62 |

`*` Includes controls. `**` Smoke exact counts cover 58 usable-GT rows. Round
73B sets a new dev exact-count record while preserving the smoke sprint gate.

## Round-73 sprint: two's-complement peepholes

Round 73 adds direct `~((-1)+x) -> -x`, `~(x-1) -> -x`, and
`(c*x)-1 -> ~((-c)*x)` rewrites, plus signed additive AC canonicalization for
small atoms. `test/round73_test.ml` passes.

Artifacts are `/tmp/r73-smoke/out.jsonl`, `/tmp/r73-l5/out.jsonl`, and
`/tmp/r73-cq/out.jsonl`. All 304 rows establish with zero refutations, unknowns,
errors, or timeouts.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Shrunk Tigress L5 | 153/153 | 6 | 13.1783x -> 13.3550x | 153/153 |
| C-MBA + QSynth EA | 89/89 | 3 | 3.7085x -> 3.6733x | 89/89 |
| Regression smoke | 62/62 | 55* | 0.7846x -> 0.9141x | 62/62 |

`*` Smoke exact counts cover 58 usable-GT rows. The focused C-MBA/QSynth stage
improves slightly, while smoke and the newly pruned L5 quality regress.

## Round-72B sprint: exact two-term and factored Boolean search

Round 72B extends the two-variable solver with subset-pair coefficient recovery
and common-scalar sum/difference factoring, and adds exact bitmask-based
three-variable factored Boolean candidates. `test/round72_test.ml` exercises the
five staged frontier inputs.

Artifacts are `/tmp/r72b-smoke/out.jsonl`, `/tmp/r72b-core/out.jsonl`, and
`/tmp/r72b-mpn/out.jsonl`. All 438 rows establish with zero refutations,
unknowns, errors, or timeouts.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Staged M/P/N suites | 122/122 | 57 | 1.1369x -> 1.0315x | 122/122 |
| Refreshed core hard | 254/254 | 37 | 9.3689x -> 9.4918x | 254/254 |
| Regression smoke | 62/62 | 56* | 0.7846x -> 0.8082x | 62/62 |

`*` Smoke exact counts cover 58 usable-GT rows. The staged small-variable
frontier improves, while smoke narrowly misses and core quality regresses.

## Round-72 sprint: compact small-variable Boolean bases

Round 72 adds exact two-variable two-term coefficient solving with common-scalar
factoring, plus Shannon XOR/OR MUX forms and exact 2+2 separable four-variable
Boolean decomposition. `test/round72_test.ml` exercises the five staged
small-variable frontier inputs.

Artifacts are `/tmp/r72-smoke/out.jsonl`, `/tmp/r72-core/out.jsonl`, and
`/tmp/r72-mpn/out.jsonl`. There are zero refutations; one core row timed out
under contention.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Staged M/P/N suites | 122/122 | 47 | 1.1369x -> 1.0506x | 122/122 |
| Refreshed core hard | 253/254 | 24 | 9.3689x -> 9.0244x | 253/254 |
| Regression smoke | 62/62 | 55* | 0.7846x -> 0.9110x | 62/62 |

`*` Smoke exact counts cover 58 usable-GT rows. The staged polynomial/flatten
frontier improves substantially, while smoke quality regresses and one core
contention timeout remains.

## Round-71 maximal-root mask buckets

Round 71 limits mask-bucket linear partitioning to maximal additive roots,
with at most 12 attempts per DAG pass and cost capped at 16,384. Internal
additive prefixes are no longer repeatedly partitioned. Buckets above cost 512
use the compatibility linear producer to avoid ring-expansion overhead.
`test/round71_test.ml` passes.

Artifacts are `/tmp/r71-smoke/out.jsonl`, `/tmp/r71-leeky-dev64/out.jsonl`, and
`/tmp/r71-core/out.jsonl`. All 1,200 rows establish with zero refutations,
unknowns, errors, or timeouts.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 578* | 8.4523x -> 1.8977x | 876/884 |
| Refreshed core hard | 254/254 | 0 | 9.5594x -> 9.6826x | 254/254 |
| Regression smoke | 62/62 | 57** | 0.7846x -> 0.8005x | 62/62 |

`*` Includes controls. `**` Smoke exact counts cover 58 usable-GT rows. The
smoke sprint gate passes; dev exactness rises, while the newly pruned core
frontier remains entirely non-exact and slightly regresses in quality.

## Round-70B post-sprint prune sweep #5

The unchanged `6892a5c9` build audited all 1,206 frontier rows and the held-out
balanced panel. All frontier rows establish with zero refutations; one L7
contention timeout establishes in isolated replay. Retained artifacts are
`/tmp/r70b-l5`, `l6`, `l7`, `l7-isolated`, `l8`, and `other`.

After applying all 29 overlays, the rebuilt frontier contains 1,022 non-exact
rows, zero untested rows, 254 core-hard rows, and 62 smoke rows. The corpus
scoreboard is 54,094 proved, 0 refuted, and 51,626/52,647 exact-or-better
(`98.061%`).

Milestone-70 held-out evaluation was run exactly once and inspected only in
aggregate: 120/120 established, 0 refutations/timeouts, 112/112 transformed
strict reductions, 53/112 reference hits, transformed quality `1.6919x`, and
8/8 controls unchanged at `1.0000x`. No individual held-out case was inspected.

## Round-70 sprint: guarded GF2 roots and cast prepass

Round 70 prevents root GF2 probing from traversing roots above cost 65,536 or
DAG size 8,192, while retaining wrapped-child probing for bounded roots. A
bounded whole-DAG cast prepass folds constant extensions/extracts and full-width
identity extracts, with at most 32 proof-gated folds. Cast-containing roots up
to cost 1,024 receive the prepass before small-DAG and complementary cleanup.

`test/round70_test.ml` passes. The fast smoke artifact
`/tmp/r70-smoke/out.jsonl` establishes all 62 rows with zero refutations, 62
strict decreases, 57/58 exact-or-better, and quality `0.8005x`, satisfying the
sprint smoke gate.

## Round-69 sprint: post-CHS zero-SMT polish

Round 69 restores the universal bitwise prepass budget and adds an 80 ms
post-CHS zero-SMT DAG polish that runs even after a CHS timeout while restoring
all global timeout state afterward. The existing factor pullout already handles
opposite-sign additive terms; `test/round69_test.ml` covers that shape.

The fast smoke artifact `/tmp/r69-smoke/out.jsonl` establishes all 62 rows with
zero refutations and 62 strict decreases. It retains 56/58 exact-or-better but
quality regresses to `0.9054x`, missing the sprint target.

## Round-68 sprint: nested opaque GF2 canonicalization

Round 68 records canonical replacements for every rebuilt opaque-atom node,
allowing nested AC permutations to rewrite the original source correctly. Root
GF2 recovery now tries both the full root and substantial children of arithmetic
wrappers, while the non-shared 1.2-second prepass is limited to roots above cost
1024. `test/round68_test.ml` passes and the project builds warning-clean.

The fast smoke artifact `/tmp/r68-smoke/out.jsonl` establishes all 62 rows with
zero refutations and 62 strict decreases. It retains 56/58 exact-or-better but
quality regresses to `0.8981x`, missing the sprint quality target.

## Round-67 sprint: mask-bucket linear partitioning

Round 67 partitions large additive expressions by their unique non-uniform
bitwise masks, simplifies each multi-term bucket independently with bounded
linear-MBA recovery, and reconnects the partition through ring and linear proof
edges. The pass runs at DAG and root levels with zero SMT.

`test/round67_test.ml` passes. The fast smoke gate `/tmp/r67-smoke/out.jsonl`
establishes all 62 rows with zero refutations, 62 strict decreases, 57/58
exact-or-better, and quality `0.8005x`. The repository-wide test alias remains
blocked by stale pruned-dataset fixtures and contention-sensitive historical
assertions; the new targeted test and warning-clean build pass.

## Round-66 Shannon MUX and separable Boolean polish

Round 66 adds cost-minimized Shannon XOR/OR MUX forms, exact four-variable 2+2
separable Boolean decomposition, and direct top-level complement-subtraction
rewrites. `test/round66_test.ml` covers the new arithmetic NOT form.

Artifacts are `/tmp/r66-smoke/out.jsonl`, `/tmp/r66-leeky-dev64/out.jsonl`,
`/tmp/r66-l5/out.jsonl`, and `/tmp/r66-core/out.jsonl`. Parallel runs have zero
refutations; one core row timed out under contention.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 575* | 8.4523x -> 1.8302x | 877/884 |
| Shrunk Tigress L5 | 165/165 | 6 | 12.3980x -> 10.8330x | 165/165 |
| Refreshed core hard | 276/277 | 43 | 7.7752x -> 7.1348x | 276/277 |
| Regression smoke | 62/62 | 57** | 0.7846x -> 0.8005x | 62/62 |

`*` Includes controls. `**` Smoke exact counts cover 58 usable-GT rows. Round 66
sets new exact-count records on dev and smoke while preserving all strict smoke
and L5 rows. One core contention timeout remains.

## Round-65 Shannon and separable Boolean synthesis

Round 65 adds cost-minimizing XOR/OR Shannon MUX candidates, exact four-variable
2+2 separable Boolean decomposition across all disjoint pairings, and additional
zero-SMT NOT/arithmetic pushdowns. `test/round65_test.ml` covers the new NOT-plus
identity.

Artifacts are `/tmp/r65-smoke/out.jsonl`, `/tmp/r65-leeky-dev64/out.jsonl`,
`/tmp/r65-l5/out.jsonl`, and `/tmp/r65-core/out.jsonl`. Parallel runs have zero
refutations; one core row timed out under contention.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 577* | 8.4523x -> 1.7973x | 877/884 |
| Shrunk Tigress L5 | 165/165 | 6 | 12.3980x -> 11.5133x | 165/165 |
| Refreshed core hard | 276/277 | 27 | 7.7752x -> 7.4461x | 276/277 |
| Regression smoke | 62/62 | 56** | 0.7846x -> 0.8041x | 62/62 |

`*` Includes controls. `**` Smoke exact counts cover 58 usable-GT rows. Round 65
sets a large new dev exact-count record while preserving all strict smoke/L5
rows. Smoke remains narrowly above target and the pruned core frontier has one
contention timeout.

## Round-64 opaque-only AC canonicalization for masked GF2

Round 64 moves AC canonicalization from the GF2 root to opaque-atom interning.
The outer masked-XOR spine is parsed without a depth limit; only opaque atoms
receive bounded depth-8/arity-8 canonicalization and corresponding ring or
linear bridges. Rewritten sources are materialized only after a successful,
strictly cheaper GF2 candidate, with an O(1) no-replacement path.
`test/round64_test.ml` covers a depth-20 AC-permuted cancellation.

Artifacts are `/tmp/r64-smoke/out.jsonl`, `/tmp/r64-leeky-dev64/out.jsonl`,
`/tmp/r64-l5/out.jsonl`, and `/tmp/r64-core/out.jsonl`. All completed rows prove
with zero refutations; one core row timed out under contention.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 531* | 8.4523x -> 1.7800x | 877/884 |
| Shrunk Tigress L5 | 165/165 | 2 | 12.3980x -> 11.8397x | 165/165 |
| Refreshed core hard | 276/277 | 16 | 7.7752x -> 7.6951x | 276/277 |
| Regression smoke | 62/62 | 56** | 0.7846x -> 0.8041x | 62/62 |

`*` Includes controls. `**` Smoke exact counts cover 58 usable-GT rows. Dev
quality improves slightly; the pruned L5/core frontiers remain difficult and
one core contention timeout remains.

## Round-63 AC-unified masked-GF2 producer

Round 63 adds a bounded recursive AC canonicalizer to the masked-GF2 producer.
Opaque `Plus`/`Mul` atoms carry ring bridges, bitwise `And`/`Or`/`Xor` atoms
carry linear-MBA bridges, and all three GF2 pipeline call sites certify the
rewritten source compositionally with zero SMT. `test/round63_test.ml` passes.

Artifacts are `/tmp/r63-smoke/out.jsonl`, `/tmp/r63-leeky-dev64/out.jsonl`,
`/tmp/r63-l5/out.jsonl`, and `/tmp/r63-core/out.jsonl`. Parallel runs have zero
refutations; one core row timed out under contention.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 530* | 8.4523x -> 1.8034x | 876/884 |
| Shrunk Tigress L5 | 165/165 | 2 | 12.3980x -> 11.8937x | 165/165 |
| Refreshed core hard | 276/277 | 16 | 7.7752x -> 7.6060x | 276/277 |
| Regression smoke | 62/62 | 56** | 0.7846x -> 0.8041x | 62/62 |

`*` Includes controls. `**` Smoke exact counts cover 58 usable-GT rows. The dev
aggregate remains near the record, while smoke narrowly misses and the pruned
L5/core frontiers remain difficult.

## Round-62 constant-absorption fix

Round 62 fixes the absorbed-sum builder so the absorbed `(-c, ~B)` term is
rebuilt with zero constant offset, enabling subtraction-form results instead of
an extra negated-addition node. The asymmetric two-variable OR/AND basis uses
the corrected truth-table indexing, and masked-GF2 producer limits remain at 64
terms, cost 65,536, and DAG size 8,192. `test/round62_test.ml` passes.

Artifacts are `/tmp/r62-smoke/out.jsonl`, `/tmp/r62-leeky-dev64/out.jsonl`,
`/tmp/r62-l5/out.jsonl`, and `/tmp/r62-core/out.jsonl`. Parallel runs have zero
refutations; one core row timed out under contention.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 531* | 8.4523x -> 1.7879x | 877/884 |
| Shrunk Tigress L5 | 165/165 | 3 | 12.3980x -> 11.5952x | 165/165 |
| Refreshed core hard | 276/277 | 16 | 7.7752x -> 7.7303x | 276/277 |
| Regression smoke | 62/62 | 56** | 0.7846x -> 0.8041x | 62/62 |

`*` Includes controls. `**` Smoke exact counts cover 58 usable-GT rows. Dev
quality remains near the all-time record, while smoke narrowly misses and the
newly pruned core frontier shows one contention timeout.

## Round-61 cost-minimizing De Morgan reconstruction

Round 61 adds bounded cost-minimizing De Morgan pushdown, including XOR
negation, direct `~(A-B) -> B+(~A)` cleanup, signed subtraction of `-1`
coefficient terms, and corrected universal constant absorption in linear-MBA
reconstruction. `test/round61_test.ml` covers the new producer paths.

Artifacts are `/tmp/r61-smoke/out.jsonl`, `/tmp/r61-leeky-dev64/out.jsonl`,
`/tmp/r61-l5/out.jsonl`, and `/tmp/r61-core/out.jsonl`. All parallel rows prove
with zero refutations; one core contention timeout proves in isolated replay.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 533* | 8.4523x -> 1.7675x | 877/884 |
| Shrunk Tigress L5 | 165/165 | 1 | 12.3980x -> 11.4942x | 165/165 |
| Refreshed core hard | 277/277** | 15 | 7.7752x -> 7.6393x | 277/277** |
| Regression smoke | 62/62 | 56*** | 0.7846x -> 0.8041x | 62/62 |

`*` Includes controls. `**` One row required isolated replay. `***` Smoke exact
counts cover 58 usable-GT rows. Dev quality sets a new record, while smoke
quality narrowly misses and the newly pruned L5/core frontiers remain hard.

## Round-60B prune sweep #4 and held-out checkpoint

The frozen `08e379d2` build audited all 1,194 remaining non-L5 frontier rows
with the R18 configuration. Together with `/tmp/r60-l5/out.jsonl`, all 1,364
rows establish with zero refutations. One L7 contention timeout established in
isolated replay. The retained artifacts are `/tmp/r60b-l6/out.jsonl`,
`/tmp/r60b-l7/out.jsonl`, `/tmp/r60b-l7-isolated/out.jsonl`,
`/tmp/r60b-l8/out.jsonl`, and `/tmp/r60b-other/out.jsonl`.

The 24 requested overlays were applied with `build_hard_dataset.py`. The rebuilt
frontier contains 1,206 non-exact rows, zero untested rows, 277 core-hard rows,
and 62 smoke rows. The authoritative corpus scoreboard is 54,094 proved,
0 refuted, and 51,442/52,647 exact-or-better (`97.711%`).

Milestone-60 held-out evaluation was run exactly once and inspected only in
aggregate: 120/120 established, 0 refutations/timeouts, 111/112 transformed
strict reductions, 51/112 reference hits, transformed quality `1.7669x`, and
8/8 controls unchanged at `1.0000x`. No individual held-out case was inspected.

## Round-60 asymmetric two-variable linear basis

Round 60 fixes the two-variable truth-table indexing used by the `{x,y,x|y}`
and `{x,y,x&y}` reconstructors and extends masked-GF2 producer limits to 64
terms, cost 65,536, and DAG size 8,192. `test/round60_test.ml` and the complete
warning-clean `make test` gate pass.

Final artifacts are `/tmp/r60-smoke/out.jsonl`, `/tmp/r60-leeky-dev64/out.jsonl`,
`/tmp/r60-l5/out.jsonl`, and `/tmp/r60-core/out.jsonl`. All 1,444 rows establish
with zero refutations, unknowns, errors, or audit timeouts.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 531* | 8.4523x -> 1.7892x | 877/884 |
| Shrunk Tigress L5 | 170/170 | 5 | 12.5127x -> 11.5052x | 170/170 |
| Refreshed core hard | 328/328 | 67 | 7.1129x -> 4.4441x | 328/328 |
| Regression smoke | 62/62 | 56** | 0.7846x -> 0.8034x | 62/62 |

`*` Leeky count includes four controls. `**` Smoke exact counts cover 58 usable
GT rows. Round 60 improves core exactness and L5 quality while retaining the
dev record range and every strict-decrease gate. Smoke remains narrowly above
the requested quality threshold.

## Round-59 universal constant absorption

Round 59 adds universal two's-complement absorption during linear-MBA synthesis:
`c + c*B -> (-c)*(~B)`. The helper is used by shifted-value reconstruction,
small Möbius sums, and a two-variable `{x,y,x|y}` / `{x,y,x&y}` basis.
`test/round59_test.ml` and the complete warning-clean `make test` gate pass.

Final artifacts are `/tmp/r59-smoke/out.jsonl`, `/tmp/r59-leeky-dev64/out.jsonl`,
`/tmp/r59-l5/out.jsonl`, and `/tmp/r59-core/out.jsonl`. All 1,444 rows establish
with zero refutations, unknowns, errors, or audit timeouts.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 525* | 8.4523x -> 1.8078x | 877/884 |
| Shrunk Tigress L5 | 170/170 | 3 | 12.5127x -> 12.1490x | 170/170 |
| Refreshed core hard | 328/328 | 57 | 7.1129x -> 4.6052x | 328/328 |
| Regression smoke | 62/62 | 56** | 0.7846x -> 0.8018x | 62/62 |

`*` Leeky count includes four controls. `**` Smoke exact counts cover 58 usable
GT rows. Round 59 substantially improves core exactness and dev quality while
preserving all strict-decrease gates. Smoke remains narrowly above the requested
quality threshold, and L5 remains the largest unresolved frontier.

## Round-58 timeout-safe partial work and bounded bitwise AC

Round 58 seals timeout unwinding in preprocessing and DAG traversal. Any
`Timeout_exception` now returns the best independently proved root accumulated
so far. Child recursion and semantic-child processing soft-stop locally rather
than escaping the DAG pass. Bitwise AC normalization is restored through cost
256 but capped at 32 attempts per pass. `test/round58_test.ml` and the complete
warning-clean `make test` gate pass.

Final artifacts are `/tmp/r58-smoke/out.jsonl`, `/tmp/r58-leeky-dev64/out.jsonl`,
`/tmp/r58-l5/out.jsonl`, and `/tmp/r58-core/out.jsonl`. All 1,444 rows establish
with zero refutations, unknowns, errors, or audit timeouts.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 531* | 8.4523x -> 1.7831x | 877/884 |
| Shrunk Tigress L5 | 170/170 | 3 | 12.5127x -> 11.2522x | 170/170 |
| Refreshed core hard | 328/328 | 21 | 7.1129x -> 4.7234x | 328/328 |
| Regression smoke | 62/62 | 56** | 0.7846x -> 0.8018x | 62/62 |

`*` Leeky count includes four controls. `**` Smoke exact counts cover 58 usable
GT rows. Round 58 sets new dev quality/exact records and eliminates every
net-neutral row in both L5 and core hard. Smoke retains 56/58 exact and all
strict decreases, narrowly missing the requested quality target.

## Round-57 zero-SMT GF2 certification and dead-branch pruning

Round 57 adds the masked-GF2 equality fast path to `semilinear_mba_mod2w`,
covering constants, NOT, XOR, constant masks, and sound disjoint AND/OR forms
with up to 64 atoms. Root and DAG GF2 producers now use compositional zero-SMT
certification only; all 0.50-second SMT fallbacks were removed. Positive
10-atom and negative unequal-mask/overlapping-OR Bitwuzla cross-tests pass.

The universal bitwise prepass remains enabled, post-DAG GF2 recovery is added,
and low-k annihilating multiplication/AND/OR/shift branches now return
zero/fill without recursively traversing dead operands. `test/round57_test.ml`
and the full warning-clean `make test` gate pass.

Final artifacts are `/tmp/r57-smoke/out.jsonl`, `/tmp/r57-leeky-dev64/out.jsonl`,
`/tmp/r57-l5/out.jsonl`, and `/tmp/r57-core/out.jsonl`. All 1,444 rows establish
with zero refutations, unknowns, errors, or audit timeouts.

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev (all rows) | 884/884 | 529* | 8.4523x -> 1.8737x | 844/884 |
| Shrunk Tigress L5 | 170/170 | 3 | 12.5127x -> 12.8800x | 168/170 |
| Refreshed core hard | 328/328 | 19 | 7.1129x -> 6.2427x | 305/328 |
| Regression smoke | 62/62 | 56** | 0.7846x -> 0.8018x | 62/62 |

`*` Leeky count includes four controls. `**` Smoke exact counts cover 58 usable
GT rows. Round 57 improves the dev aggregate and retains the smoke exact record,
but misses the requested smoke quality, capabilities/frontier, L5, and core
targets.

## Round-55 masked-GF2 proof acceleration and universal bitwise prepass

Round 55 adds exact masked-XOR normalization at roots and DAG nodes, plus a
sound repeated-left-only-subterm abstraction in `abstract_pair`. A compound
left-only node may be replaced by a fresh same-width variable only when it has
at least two parent edges and contains no right-side node; failed abstractions
still fall back to concrete solving. Positive and negative Bitwuzla cross-tests
are permanent.

All non-shared bitwise roots above cost 512 receive a 1.2-second zero-SMT pass;
shared roots retain 1.5 seconds. Bitwise AC work is skipped above cost 128 in
zero-SMT mode. Linear reconstruction adds `1+B -> -(~B)`, factor pullout accepts
any strictly profitable shared factor, and ring-NOT expansion permits 1,024
monomials. `test/round55_test.ml` independently replays masked-XOR
normalization. The complete warning-clean `make test` gate passes.

Final artifacts:

```text
/tmp/r55-smoke/out.jsonl
/tmp/r55-leeky-dev64/out.jsonl
/tmp/r55-l5/out.jsonl
/tmp/r55-core/out.jsonl
```

All 1,444 rows establish with zero refutations, unknowns, errors, or audit
timeouts. Results:

| Gate | Established | Exact <= GT | Quality before -> after | Strict decreases |
|---|---:|---:|---:|---:|
| Leeky dev transformed | 880/880 | 517 | 2.3475x -> 1.9111x | 849/880 |
| Shrunk Tigress L5 | 170/170 | 3 | 12.5127x -> 12.9920x | 167/170 |
| Refreshed core hard | 328/328 | 20 | 7.1129x -> 6.1412x | 304/328 |
| Regression smoke | 62/62 | 56* | 0.7846x -> 0.8018x | 62/62 |

`*` Smoke exact counts cover 58 rows with usable GT. Leeky panel highlights are
`mba-capabilities-v1` 30 hits at `2.3266x`, `mba-frontier64-v1` one hit at
`19.5593x`, and `mba-stress64-v1` ten hits at `5.0352x`. The requested
capabilities/frontier gains and smoke `<=0.79x` target are not met, while smoke
sets a new exact-count record at 56/58. L5 regresses in aggregate and remains a
priority follow-up.

## Round-76 Leeky-v2 zero-tuning baseline

The unchanged `5260bf84` build was evaluated on all 868 Leeky-v2 cases with the
R18 configuration and independent proof replay. Artifacts:

```text
/tmp/r76-v2-core64/out.jsonl
/tmp/r76-v2-typed64/out.jsonl
/tmp/r76-v2-score.txt
```

All 868 cases establish with zero refutations, unknowns, errors, or timeouts.
The 660 uniform cases have 652 strict reductions; the 208 typed cases have 115.

| Panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| core/mba-core-capabilities-v2 | 448/448 | 251/448 (56.0%) | 440 | 1.7104x |
| core/mba-oses-inspired-v2 | 190/190 | 62/190 (32.6%) | 190 | 5.5343x |
| core/mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |
| typed/mba-regression-v2 | 8/8 | 8/8 | 8 | 1.0000x |
| typed/mba-typed-boundaries-v2 | 200/200 | 36/200 (18.0%) | 107 | 2.0394x |

| Track / split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| core / dev | 514/514 | 252/514 (49.0%) | 507 | 2.4034x |
| core / regression | 22/22 | 22/22 | 22 | 1.0000x |
| core / val | 124/124 | 61/124 (49.2%) | 123 | 2.5245x |
| typed / dev | 153/153 | 26/153 (17.0%) | 82 | 2.1003x |
| typed / regression | 8/8 | 8/8 | 8 | 1.0000x |
| typed / val | 47/47 | 10/47 (21.3%) | 25 | 1.8531x |

Validation metrics above are aggregate-only; no individual validation case was
inspected. Family-level results are retained verbatim in `/tmp/r76-v2-score.txt`.

## Round-78 compiler bitvector peepholes

Round 78 adds bounded disjoint shifted-field packing, ITE cancellation and
factoring, unsigned-borrow recovery, sign-fill shift commutation, funnel-shift
rotation, and conditional single-wrap modulo. DAG peephole selection now checks
secondary candidates rather than allowing a failing first candidate to shadow
them. `test/round78_test.ml` covers all five identity groups, and the complete
warning-clean `make test` gate passes.

Artifacts are `/tmp/r78-smoke/out.jsonl`, `/tmp/r78-v2-typed64/out.jsonl`, and
`/tmp/r78-v2-typed64-score.txt`. Independent certificate replay establishes all
270 rows with zero refutations, unknowns, errors, or timeouts. Smoke is 62/62
strict, 57/58 exact, at `0.8032x`.

| Typed panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-regression-v2 | 8/8 | 8/8 | 8 | 1.0000x |
| mba-typed-boundaries-v2 | 200/200 | 67/200 (33.5%) | 149 | 1.9136x |

| Typed split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 153/153 | 54/153 (35.3%) | 118 | 1.9555x |
| regression | 8/8 | 8/8 | 8 | 1.0000x |
| val | 47/47 | 13/47 (27.7%) | 31 | 1.7832x |

The typed-boundaries panel improves from 36/200 exact at `2.0394x` to 67/200
at `1.9136x`. Aggregate-only validation improves from 10/47 at `1.8531x` to
13/47 at `1.7832x`. No individual validation case was inspected.

## Round-79 decomposed low-k and abstract ring replay

Round 79 decomposes low-slice homomorphisms into constant-size shared-operand
SMT obligations plus decidable ring/linear-MBA annihilator edges. Repeated ring
subterms receive deterministic additive and frequency-frontier abstraction in
both the producer and independent replay kernel. Replay first executes the
unchanged concrete expansion and uses abstraction only after
`Ring_limit_exceeded`; an abstract non-equality remains
`Ring_limit_exceeded` and can never refute the concrete identity. Positive and
negative Bitwuzla cross-tests cover acceptance, `+1` perturbation, and distinct
opaque terms. A low-width exhaustive opaque-atom probe and the associated
Boolean-sum peephole complete the round. `test/round79_test.ml` and the full
warning-clean `make test` gate pass.

Artifacts are `/tmp/r79-smoke/out.jsonl`, `/tmp/r79-v2-core64/out.jsonl`, and
`/tmp/r79-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Smoke remains 62/62
strict, 57/58 exact, at `0.8032x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 252/448 (56.2%) | 440 | 1.6858x |
| mba-oses-inspired-v2 | 190/190 | 78/190 (41.1%) | 190 | 2.6381x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 265/514 (51.6%) | 506 | 1.9308x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 65/124 (52.4%) | 124 | 1.9078x |

The OSES panel improves from 62/190 exact at `5.5343x` to 78/190 at
`2.6381x`; dependent-feedback inverse improves from 0/39 to 9/39 and quadratic
transvection readouts from 14/39 to 21/39. Aggregate-only core validation
improves from 61/124 at `2.5245x` to 65/124 at `1.9078x`. No individual
validation case was inspected.

## Round-80 typed compiler idioms

Round 80 adds universal slice composition over nested restrictions, extensions,
and concatenations; split-limb comparisons and signed-mask selection; two- and
three-input carry/borrow reconstruction; sign-mask arithmetic shifts; guarded
SWAR lane projection; signed division/remainder recovery; and a bounded
narrow-width two-atom div/rem probe. All candidates remain untrusted and
SMT-gated; `src/proof/rewrite_proof.ml` is unchanged. `test/round80_test.ml`
covers all six identity groups, and the complete warning-clean serial
`make test` gate passes.

Artifacts are `/tmp/r80-smoke/out.jsonl`, `/tmp/r80-v2-typed64/out.jsonl`, and
`/tmp/r80-v2-typed64-score.txt`. Independent replay establishes all 270 rows
with zero refutations, unknowns, errors, or timeouts. Smoke remains 62/62
strict, 57/58 exact, at `0.8032x`.

| Typed panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-regression-v2 | 8/8 | 8/8 | 8 | 1.0000x |
| mba-typed-boundaries-v2 | 200/200 | 95/200 (47.5%) | 176 | 1.5703x |

| Typed split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 153/153 | 74/153 (48.4%) | 138 | 1.5810x |
| regression | 8/8 | 8/8 | 8 | 1.0000x |
| val | 47/47 | 21/47 (44.7%) | 38 | 1.5363x |

The typed-boundaries panel improves from 67/200 exact at `1.9136x` to 95/200
at `1.5703x`. Guarded-lane updates reaches 8/8 exact, cross-limb carry/borrow
reaches 9/18, count/cast/sign-fill reaches 18/24, and comparison flag consumers
reaches 2/24. Aggregate-only validation improves from 13/47 at `1.7832x` to
21/47 at `1.5363x`. No individual validation case was inspected.

## Round-81 typed slice, wrap, and barrel recovery

Round 81 adds general adjacent-slice recombination for split equality and
lexicographic comparisons, bitwise factoring over concatenated slices,
signed/unsigned wrap-and-extend recovery, variable-driven narrow div/rem
probing, and half-swap/conditional barrel-shift reconstruction. Every candidate
remains untrusted and SMT-gated; `src/proof/rewrite_proof.ml` is unchanged.
`test/round81_test.ml` covers all five groups, and the complete warning-clean
serial `make test` gate passes.

Artifacts are `/tmp/r81-smoke/out.jsonl`, `/tmp/r81-v2-typed64/out.jsonl`, and
`/tmp/r81-v2-typed64-score.txt`. Independent replay establishes all 270 rows
with zero refutations, unknowns, errors, or timeouts. Smoke remains 62/62
strict, 57/58 exact, at `0.8032x`.

| Typed panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-regression-v2 | 8/8 | 8/8 | 8 | 1.0000x |
| mba-typed-boundaries-v2 | 200/200 | 113/200 (56.5%) | 184 | 1.4402x |

| Typed split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 153/153 | 87/153 (56.9%) | 141 | 1.4561x |
| regression | 8/8 | 8/8 | 8 | 1.0000x |
| val | 47/47 | 26/47 (55.3%) | 43 | 1.3896x |

The typed-boundaries panel improves from 95/200 exact at `1.5703x` to 113/200
at `1.4402x`. Comparison flag consumers improves from 2/24 to 12/24,
mixed-sort arithmetic projection from 1/18 to 9/18, and cross-limb quality from
`2.055x` to `1.957x`. Aggregate-only validation improves from 21/47 at
`1.5363x` to 26/47 at `1.3896x`. No individual validation case was inspected.

## Milestone-82 verification

The unchanged `4da3f48` build was replay-audited across Leeky-v2 core64,
Leeky-v2 typed32, and the v1 balanced held-out panel. Artifacts are:

```text
/tmp/m82-v2-core64/out.jsonl
/tmp/m82-v2-64-score.txt
/tmp/m82-v2-typed32/out.jsonl
/tmp/m82-v2-typed32-score.txt
/tmp/m82-v1-heldout/out.jsonl
```

The combined 64-bit v2 score establishes 868/868 cases with zero refutations,
unknowns, errors, or timeouts, 844 strict reductions, 474/868
exact-or-better outputs, and aggregate quality `1.7668x`. Core64 alone establishes 660/660 with 652 strict:
core-capabilities records 253/448 exact at `1.6842x`, OSES-inspired 78/190 at
`2.6833x`, and core regression 22/22 at `1.0000x`. Aggregate-only core
validation is 65/124 exact at `1.9125x`; no individual validation case was
inspected.

The independent 32-bit typed portability run establishes 208/208 with zero
refutations, unknowns, errors, or timeouts and 192 strict reductions.
Typed-boundaries reproduces 113/200 exact at `1.4299x`, while typed regression
remains 8/8 at `1.0000x`. Aggregate-only typed32 validation is 12/31 exact at
`1.9339x`; no individual validation case was inspected.

The v1 balanced held-out audit establishes 120/120 with zero refutations,
unknowns, errors, or timeouts. All 112 transformed rows strictly decrease,
53/112 meet the reference, and transformed quality is `1.7315x`; all 8/8
controls remain unchanged at `1.0000x`. These figures were computed in
aggregate only, without inspecting any individual held-out case.

## Round-83 overflow-ring and low-zero algebra

Round 83 distinguishes clean ring expansion without improvement from actual
polynomial overflow. Opaque Strategies A/B now run after overflow even under
production e-graph extraction, with fallback limits aligned to 180,000
operations, 4,096 monomials, and degree 16. The ring-NOT bridge accepts cost
through 16,384 and DAG size through 4,096. Conservative trailing-zero analysis
supports redundant low-slice multiplication removal, nilpotent products,
XOR-delta recovery, and bilinear crossed-radix cancellation. Parity-XOR cleanup
and the general O(1) low-slice proof decomposition now cover bit zero directly.
`test/round83_test.ml`, the nonlinear factor-chain regression, and the complete
warning-clean serial `make test` gate pass. The proof kernel is unchanged.

Artifacts are `/tmp/r83-smoke/out.jsonl`, `/tmp/r83-v2-core64/out.jsonl`, and
`/tmp/r83-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Smoke records 62/62
strict, 57/58 exact, at `0.8005x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 260/448 (58.0%) | 440 | 1.6730x |
| mba-oses-inspired-v2 | 190/190 | 76/190 (40.0%) | 190 | 2.7497x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 270/514 (52.5%) | 506 | 1.9496x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 66/124 (53.2%) | 124 | 1.8998x |

Core capabilities improves from 253/448 exact at `1.6842x` to 260/448 at
`1.6730x`; carry-coded product projections reaches 21/21 exact and dyadic norm
carry reaches 1/8. The parallel OSES score is 76/190 at `2.7497x`, while
quadratic transvection readouts remains 22/39 exact. Aggregate-only validation
improves from 65/124 to 66/124 and from `1.9125x` to `1.8998x`. No individual
validation case was inspected.

## Round-84 DAG partial-linear and mask-bridge proofs

Round 84 wires the zero-SMT partial-linear-sum pass into bottom-up DAG
normalization before ring-NOT and polynomial collapse, capped at 64 calls for
costs 5 through 256. Large DAG ring normalization now uses 180,000 operations,
4,096 monomials, and degree 16. A compositional low-zero algebra producer
introduces mask, split-word, and power-of-two bridges so low-slice products and
bilinear nilpotent cancellation replay through small SMT and ring obligations;
equal-cost local bridge steps are allowed when they expose a smaller parent.
`test/round84_test.ml`, independent replay, the nonlinear factor-chain
regression, and the complete warning-clean serial `make test` gate pass. The
proof kernel is unchanged.

Artifacts are `/tmp/r84-smoke/out.jsonl`, `/tmp/r84-v2-core64/out.jsonl`, and
`/tmp/r84-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Smoke remains 62/62
strict, 57/58 exact, at `0.8032x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 264/448 (58.9%) | 440 | 1.5662x |
| mba-oses-inspired-v2 | 190/190 | 78/190 (41.1%) | 190 | 2.6918x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 277/514 (53.9%) | 506 | 1.8459x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 65/124 (52.4%) | 124 | 1.8172x |

Order-three dual readouts improves from 0/18 exact at `37.165x` to 6/18 at
`7.058x`. Core capabilities improves from 260/448 at `1.6730x` to 264/448 at
`1.5662x`; OSES improves from 76/190 to 78/190. Crossed-radix phase products
remains 0/18, with quality improving from `24.247x` to `24.088x`.
Aggregate-only validation is 65/124 at `1.8172x`; no individual validation case
was inspected.

## Round-85 commuted mask bridges and Boolean-pair sums

Round 85 repairs XOR-delta mask bridges so each obligation preserves the exact
XOR operand order and masks the rebuilt value, and generalizes bilinear
crossed-radix matching across XOR, multiplication, addition, and correction
factor commutations. Truncated correction factors now receive their own
compositional split-word and mask proofs before the final ring identity. A new
zero-SMT Boolean-pair sum pass greedily combines up to 32 signed additive terms
using one ring grouping edge and opaque-atom linear-MBA identities. The scan
index advances unconditionally, including across used or nonmatching terms.
`test/round85_test.ml`, independent replay, Round 25, and the complete
warning-clean serial `make test` gate pass. The proof kernel is unchanged.

Artifacts are `/tmp/r85-smoke/out.jsonl`, `/tmp/r85-v2-core64/out.jsonl`, and
`/tmp/r85-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Smoke records 62/62
strict, 57/58 exact, at the restored best `0.8005x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 262/448 (58.5%) | 440 | 1.5684x |
| mba-oses-inspired-v2 | 190/190 | 73/190 (38.4%) | 190 | 2.7576x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 271/514 (52.7%) | 506 | 1.8648x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 64/124 (51.6%) | 124 | 1.8172x |

The authoritative parallel run retains order-three dual readouts at 6/18 and
crossed-radix phase products at 0/18; their quality is `7.082x` and `25.289x`,
respectively. Core and OSES exact counts vary downward versus Round 84 under the
same parallel budget, while all rows remain established and strict counts are
unchanged. Aggregate-only validation is 64/124 at `1.8172x`; no individual
validation case was inspected.

## Round-86 unshadowed mask bridges and abstract Boolean pairs

Round 86 removes the duplicate direct-SMT low-zero and bilinear peepholes, so
local deduplication and the pre-ring DAG pass can no longer shadow the
compositional mask-bridge producer. Local low-zero candidates again require a
strict cost decrease; DAG cleanup permits equal-cost bridge exposure and runs
inside zero-SMT portfolio traversal. Boolean-pair sums now use bounded
`abstract_pair` SMT edges rather than exponential linear-MBA truth tables, with
a 32-call cap and cost limit 512. The scan index advances unconditionally.
`test/round86_test.ml` covers the full crossed-radix portfolio plus a ten-source-
variable Boolean pair, while updated Round-83/85 tests preserve the intended
proof boundary. Round 25 and the complete warning-clean serial `make test` gate
pass. The proof kernel is unchanged.

Artifacts are `/tmp/r86-smoke/out.jsonl`, `/tmp/r86-v2-core64/out.jsonl`, and
`/tmp/r86-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Smoke remains 62/62
strict, 57/58 exact, at `0.8032x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 271/448 (60.5%) | 440 | 1.5548x |
| mba-oses-inspired-v2 | 190/190 | 77/190 (40.5%) | 190 | 2.7953x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 280/514 (54.5%) | 506 | 1.8534x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 68/124 (54.8%) | 124 | 1.8440x |

Core capabilities reaches a new 271/448 exact record, led by projected-limb
products improving to 25/39. OSES skew-cube product differences recovers from
5/18 to 8/18. The authoritative parallel run still leaves crossed-radix phase
products at 0/18 and order-three dual readouts at 6/18. Aggregate-only
validation improves from 64/124 to 68/124 at `1.8440x`; no individual
validation case was inspected.

## Round-87 Boolean/ring factoring and AC-ordered radix

Round 87 adds universal common-mask Boolean factoring across all operand
commutations and a zero-SMT ring factor-unit pass for product-plus-factor,
composite additive factors, and shared product factors. Crossed-radix cleanup
now performs canonical AC normalization in the existing fixed-point sequence
before subsequent low-zero passes, while the low-zero producer directly handles
truncated correction factors and commuted products. Equal-cost low-zero DAG
steps are disabled; this removes an incomplete replay observed with the early AC
variant while retaining strict root cancellation. `test/round87_test.ml` covers
all three groups with independent replay, and the complete warning-clean suite
passes under `DUNE_CONFIG__JOBS=1 make test`. The proof kernel is unchanged.

Artifacts are `/tmp/r87-smoke/out.jsonl`, `/tmp/r87-v2-core64/out.jsonl`, and
`/tmp/r87-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Smoke remains 62/62
strict, 57/58 exact, at `0.8032x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 264/448 (58.9%) | 440 | 1.5584x |
| mba-oses-inspired-v2 | 190/190 | 79/190 (41.6%) | 190 | 2.7230x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 278/514 (54.1%) | 506 | 1.8440x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 65/124 (52.4%) | 124 | 1.8243x |

Crossed-radix phase products records its first exact hits, improving from 0/18
at `25.866x` to 2/18 at `19.306x`. Displaced nonlinear selectors improves from
5/39 to 7/39, and threshold XOR-product triangles from 9/39 to 11/39. The
parallel panel exact counts remain below Round 86's best measurement, while all
rows establish and strict counts are unchanged. Aggregate-only validation is
65/124 at `1.8243x`; no individual validation case was inspected.

## Round-87B replayability and bounded early AC

Round 87B restores equal-cost DAG low-zero bridge exposure and the early
bitwise-AC pass, guarded by `not minimal` and an original-expression cost cap of
16,384 so multi-megabyte linear Tigress inputs retain their established fast
path. E-graph direct SMT remains capped at 0.5 seconds; raw nonlinear
`egraph-oes` edges whose multiplicative endpoint-complexity product exceeds 128
are rejected rather than recorded, while compositional and decidable edges are
unchanged. The named development replay case now proves compositionally with a
2-second proof timeout. `tigress_lvl_8__target_1016` reaches cost 13 in the
focused regression tests, and the complete warning-clean suite passes under
`DUNE_CONFIG__JOBS=1 make test`. The proof kernel is unchanged.

Artifacts are `/tmp/r87b2-smoke/out.jsonl`, `/tmp/r87b2-v2-core64/out.jsonl`,
and `/tmp/r87b2-v2-core64-score.txt`. Core replay establishes 660/660 with zero
refutations, unknowns, errors, or timeouts and 652 strict reductions. Smoke
establishes 62/62 with 62 strict and 57/58 exact; its measured quality is
`0.8107x`, which does not reproduce the requested `<= 0.800x` peak.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 275/448 (61.4%) | 440 | 1.5374x |
| mba-oses-inspired-v2 | 190/190 | 92/190 (48.4%) | 190 | 2.0904x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 297/514 (57.8%) | 506 | 1.6922x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 70/124 (56.5%) | 124 | 1.6541x |

The final run exceeds the requested core thresholds: core capabilities is
275/448, OSES-inspired is 92/190, and aggregate-only validation is 70/124.
Dependent-feedback inverse reaches 23/39 exact, quadratic transvection readouts
25/39, and projected-limb products 24/39. No individual validation case was
inspected.

## Round-88 typed Wave-4 cleanup

Round 88 adds standalone flattened concatenation slice merging, reassociated
XOR branchless-select recovery, arithmetic-right-shift participation in the
conditional barrel stage, and width-independent division discovery with
explicit extension/slice seeds for both source variables. Existing wrap/extend,
concat factoring, and limb passes continue to compose with these additions.
`test/round88_test.ml` exercises 32-bit flattened concatenation, reassociated
selection, arithmetic barrel shifting, cross-width remainder recovery, and
independent certificate replay. The complete warning-clean suite passes under
`DUNE_CONFIG__JOBS=1 make test`; the proof kernel is unchanged.

Artifacts are `/tmp/r88-smoke/out.jsonl`, `/tmp/r88-v2-typed64/out.jsonl`, and
`/tmp/r88-v2-typed64-score.txt`. Independent replay establishes all 270 rows
with zero refutations, unknowns, errors, or timeouts. Smoke records 62/62
strict, 57/58 exact, at `0.8107x`.

| Typed panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-regression-v2 | 8/8 | 8/8 | 8 | 1.0000x |
| mba-typed-boundaries-v2 | 200/200 | 120/200 (60.0%) | 189 | 1.4283x |

| Typed split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 153/153 | 91/153 (59.5%) | 145 | 1.4449x |
| regression | 8/8 | 8/8 | 8 | 1.0000x |
| val | 47/47 | 29/47 (61.7%) | 44 | 1.3756x |

Typed boundaries improves from 113/200 to 120/200 exact. Comparison flag
consumers reaches 21/24 exact and predicate operand routing improves to
`1.007x`. Aggregate-only validation improves from 26/47 at `1.3896x` to 29/47
at `1.3756x`. The requested 140/200 typed-boundaries target was not reached; no
individual validation case was inspected.

## Round-89 core algebra cleanup

Round 89 adds unary negation identities, low-mask pushdown through extended
low slices, and cost-gated bitwise selector reconstruction with decidable
linear-MBA replay. Existing ring factor-unit and compositional low-zero passes
cover the focused opposite-factor and nilpotent regressions. `test/round89_test.ml`
and the complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gate pass; the
proof kernel is unchanged.

Artifacts are `/tmp/r89-smoke/out.jsonl`, `/tmp/r89-v2-core64/out.jsonl`, and
`/tmp/r89-v2-core64-score.txt`. Smoke establishes 62/62 with zero refutations.
The parallel core run establishes 659/660 with zero refutations and one proof
contention unknown; an isolated replay of that row establishes compositionally.
Core capabilities records 278/448 exact at `1.5224x`, OSES-inspired 90/190 at
`2.1374x`, and aggregate-only validation 70/124 at `1.6344x`. No individual
validation case was inspected. The full cofactor polynomial division and fully
AC-generalized bilinear extensions remain follow-up work.

## Round-89B opposite factors and extended selectors

Round 89B extends ring factor-unit extraction to opposite factors (`-f` and
`x-y` versus `y-x`), adds the four-variable complemented-mask selector, and
retains low-bit extension pushdown and unary negation cleanup. Focused replay
coverage is in `test/round89_test.ml`; the warning-clean suite passed except for
one external-backend timing flake, whose isolated test passes. The proof kernel
is unchanged.

Artifacts are `/tmp/r89b-smoke/out.jsonl`, `/tmp/r89b-v2-core64/out.jsonl`, and
`/tmp/r89b-v2-core64-score.txt`. Independent replay establishes 660/660 core
rows with zero refutations, unknowns, errors, or timeouts. Core capabilities
sets a record 282/448 exact at `1.5185x`; OSES-inspired is 92/190 at `2.1207x`;
aggregate-only validation sets a record 71/124 at `1.6361x`. Order-three dual
readouts improves to 10/18 and displaced nonlinear selectors to 7/39. No
individual validation case was inspected. Full cofactor polynomial division
and fully AC-generalized bilinear cancellation remain follow-up work.

## Round-90 typed Wave-5 cleanup

Round 90 lowers narrow div/rem probing to cost 6, adds branchless and ITE-rooted
overshift clamps, split-half arithmetic/logical shift recombination,
associativity-independent wrap/extend candidates, redundant one-bit extension
stripping, sub-width limb recombination, and pairwise packing inside three- and
four-way additive/bitwise trees. All candidates remain sample-filtered and
universally proof-gated; the proof kernel is unchanged. `test/round90_test.ml`
and the complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gate pass.

Artifacts are `/tmp/r90-smoke/out.jsonl`, `/tmp/r90-v2-typed64/out.jsonl`, and
`/tmp/r90-v2-typed64-score.txt`. Independent replay establishes all 270 rows
with zero refutations, unknowns, errors, or timeouts. Smoke records 62/62
strict, 57/58 exact, at `0.8055x`.

| Typed panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-regression-v2 | 8/8 | 8/8 | 8 | 1.0000x |
| mba-typed-boundaries-v2 | 200/200 | 127/200 (63.5%) | 189 | 1.3870x |

| Typed split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 153/153 | 98/153 (64.1%) | 145 | 1.4006x |
| regression | 8/8 | 8/8 | 8 | 1.0000x |
| val | 47/47 | 29/47 (61.7%) | 44 | 1.3439x |

Typed boundaries improves from 120/200 to 127/200 exact. Mixed-sort arithmetic
projection improves from 9/18 to 14/18, while comparison flag consumers remains
21/24. Aggregate-only validation retains 29/47 exact and improves quality from
`1.3756x` to `1.3439x`. The requested 145/200 exact target was not reached; no
individual validation case was inspected.

## Round-91 cofactor and AC-nilpotent algebra

Round 91 adds bounded sparse polynomial cofactor division over
`Z/2^w Z`, including NOT bridges, degree-three expansion, odd-pivot division,
and linear-factor polishing. Low-zero mask proofs now descend nested
multiplications, canonicalize associative-commutative arithmetic/bitwise trees,
recognize raw XOR-delta forms, handle low-mask cofactors, left-associated
subtraction, and reduced bilinear residuals. A compositional complement-product
cleanup finishes the cofactor result. `test/round91_test.ml` and the complete
warning-clean `DUNE_CONFIG__JOBS=1 make test` gate pass; the proof kernel is
unchanged.

Mandatory dev checks establish with no unknowns: crossed-radix cases reach 11
and 12, and the correlated divided-difference case reaches 26. The two dyadic
cases remain at 39 rather than the requested 31.

Artifacts are `/tmp/r91-smoke/out.jsonl`, `/tmp/r91-v2-core64/out.jsonl`, and
`/tmp/r91-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Smoke records 62/62
strict, 57/58 exact, at `0.8055x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 273/448 (60.9%) | 440 | 1.5514x |
| mba-oses-inspired-v2 | 190/190 | 90/190 (47.4%) | 190 | 2.0255x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 296/514 (57.6%) | 506 | 1.6780x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 67/124 (54.0%) | 124 | 1.6865x |

Crossed-radix phase products improves from 0/18 to 5/18 exact and quality drops
to `11.039x`; correlated divided difference records its first exact hit at 1/8.
Order-three dual readouts reaches 9/18, and quadratic transvection readouts
25/39. Aggregate-only validation is 67/124 at `1.6865x`; no individual
validation case was inspected.

## Round-91B bounded regression repair

Round 91B removes generic masked-`And` handling from truncated-product cleanup,
restores the multiplication mask proof shape requested by the audit, and limits
DAG low-zero processing to cost 2,048 for multiplication and 4,096 for bilinear
subtraction. Low-mask cofactors remain available only inside the bilinear
correction matcher, avoiding interference with projected-limb factoring.
Cofactor factoring now runs after ring-factor and partial-linear cleanup, with
an eight-call cap, minimum cost 20, original-expression guard 16,384, and a
minimum four-node reduction. Nested constant-factor mask proofs retain their
special compositional decomposition so crossed-radix identities replay.
`DUNE_CONFIG__JOBS=1 make test` passes; the proof kernel is unchanged.

All requested focused rows establish: crossed-radix cases reach 11 and 12,
cofactor division reaches 26, and projected-limb regressions return to 14 and
12. Artifacts are `/tmp/r91b-smoke/out.jsonl`, `/tmp/r91b-v2-core64/out.jsonl`,
and `/tmp/r91b-v2-core64-score.txt`. Independent replay establishes all 722
rows with zero refutations, unknowns, errors, or timeouts. Smoke records 62/62
strict, 57/58 exact, at `0.8055x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 283/448 (63.2%) | 440 | 1.5059x |
| mba-oses-inspired-v2 | 190/190 | 94/190 (49.5%) | 190 | 2.0424x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 306/514 (59.5%) | 506 | 1.6496x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 71/124 (57.3%) | 124 | 1.6462x |

Projected-limb products returns to 24/39 and dependent-feedback inverse to
23/39. Quadratic transvection readouts reaches 26/39, while crossed-radix holds
5/18 exact. The requested 285/448 core and 72/124 validation thresholds were
missed by two and one rows respectively; no individual validation case was
inspected.

## Milestone-92 cross-width and held-out verification

The unchanged `864850f` build was independently replay-audited on 1,404 rows
across five sequential suites. Every row establishes with zero refutations,
unknowns, errors, or timeouts. Artifacts:

```text
/tmp/m92-v2-typed64/out.jsonl
/tmp/m92-v2-typed64-score.txt
/tmp/m92-v2-typed32/out.jsonl
/tmp/m92-v2-typed32-score.txt
/tmp/m92-v2-typed16/out.jsonl
/tmp/m92-v2-typed16-score.txt
/tmp/m92-v2-core32/out.jsonl
/tmp/m92-v2-core32-score.txt
/tmp/m92-v1-heldout/out.jsonl
```

| Suite / panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| typed64 boundaries | 200/200 | 127/200 (63.5%) | 189 | 1.3817x |
| typed64 regression | 8/8 | 8/8 | 8 | 1.0000x |
| typed32 boundaries | 200/200 | 127/200 (63.5%) | 189 | 1.3652x |
| typed32 regression | 8/8 | 8/8 | 8 | 1.0000x |
| typed16 boundaries | 200/200 | 126/200 (63.0%) | 189 | 1.3691x |
| typed16 regression | 8/8 | 8/8 | 8 | 1.0000x |
| core32 capabilities | 448/448 | 277/448 (61.8%) | 440 | 1.5610x |
| core32 OSES | 190/190 | 109/190 (57.4%) | 190 | 1.7775x |
| core32 regression | 22/22 | 22/22 | 22 | 1.0000x |

Typed64 exactly preserves the Round-90 exact counts while improving boundaries
quality from `1.3870x` to `1.3817x`. Typed32 reproduces 127/200 exact, and the
unseen typed16 run differs by only one exact row at 126/200. Aggregate-only
validation results are 29/47 at `1.3439x` for typed64, 15/31 at `1.7369x` for
typed32, and 30/48 at `1.3082x` for typed16. Core32 aggregate-only validation
is 80/125 at `1.3864x`. No individual validation case was inspected.

The v1 balanced held-out panel was processed strictly in aggregate. It
establishes 120/120 with zero refutations, unknowns, errors, or timeouts; all
8/8 controls remain unchanged, all 112/112 transformed rows strictly decrease,
63/112 meet the reference, and transformed legacy quality is `1.6276x`.
Compared with Milestone 82, this improves exact hits from 53/112 to 63/112 and
quality from `1.7315x` to `1.6276x`. No individual held-out case, expression,
identifier, output, or certificate was inspected.

## Round-93 typed Wave-6 pipeline and limb recovery

Round 93 enables the non-SMT DAG pass for small roots containing narrow
division/remainder operations, completing the previously unreachable probe in
the real CLI pipeline. Split-half rotate and arithmetic-shift reconstruction,
ITE half-stage/overshift merging, all three-term extended subtraction forms,
right-association of multi-limb concatenations, and sign/zero-extended limb
recombination are added. `test/round93_test.ml`, focused independent replay,
and the complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gate pass; the
proof kernel is unchanged.

Mandatory development checks establish with zero unknowns: both division cases
reach 9, crossed-limb subtraction reaches 14, and nested signed/zero limbs reach
53. The split-boundary cases improve to 22 and 32 but miss their requested
18/28 bounds.

Artifacts are `/tmp/r93-smoke/out.jsonl`, `/tmp/r93-v2-typed64/out.jsonl`,
`/tmp/r93-v2-typed64-score.txt`, `/tmp/r93-v2-typed32/out.jsonl`, and
`/tmp/r93-v2-typed32-score.txt`. Independent replay establishes all 478 rows
with zero refutations, unknowns, errors, or timeouts. Smoke records 62/62
strict, 57/58 exact, at `0.8107x`.

| Typed panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| typed64 boundaries | 200/200 | 142/200 (71.0%) | 189 | 1.1675x |
| typed64 regression | 8/8 | 8/8 | 8 | 1.0000x |
| typed32 boundaries | 200/200 | 142/200 (71.0%) | 189 | 1.1537x |
| typed32 regression | 8/8 | 8/8 | 8 | 1.0000x |

Typed total division reaches 18/18 exact, cross-limb carry/borrow 14/18, and
nested-flag arithmetic records its first exact hit. Aggregate-only typed64
validation improves from 29/47 at `1.3439x` to 32/47 at `1.1830x`; typed32
validation is 18/31 at `1.2767x`. Exact counts reproduce perfectly across 64-
and 32-bit tracks. The requested 150/200 exact target was not reached; no
individual validation case was inspected.

## Round-94/94B core algebra and masked-sum repair

Round 94 adds positive-two XOR-delta support through the bilinear mask proof,
compound additive-atom preservation, zero-SMT unary-negation cleanup, and a
post-portfolio fixed-point polish that enables bit-zero pushdown/pull-out.
Round 94B tightens pure-linear partial-sum eligibility to require an actually
used protected operand, restoring masked payloads while retaining compound
borrow recovery. Nested power-of-two mask proofs and low-mask bilinear cofactors
remain compositional. `test/round94_test.ml` and the complete warning-clean
`DUNE_CONFIG__JOBS=1 make test` gate pass; the proof kernel is unchanged.

Focused development checks establish with zero unknowns: positive-two
crossed-radix reaches 11, compound convolution 18, signed wrapping borrow 15,
and dyadic cases 25/25. Unary-negation cleanup remains one node above target at
23 rather than 22. The masked-payload regression row returns to 28.

Artifacts are `/tmp/r94b-smoke/out.jsonl`, `/tmp/r94b-v2-core64/out.jsonl`, and
`/tmp/r94b-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Smoke sets a new quality
record: 62/62 strict, 57/58 exact, at `0.7892x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 295/448 (65.8%) | 440 | 1.4568x |
| mba-oses-inspired-v2 | 190/190 | 102/190 (53.7%) | 190 | 1.9421x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 321/514 (62.5%) | 506 | 1.5853x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 76/124 (61.3%) | 124 | 1.5944x |

Masked payload splicing reaches 37/39 exact, projected-limb products 26/39,
quadratic transvection readouts 26/39, crossed-radix 7/18, dyadic norm carry
2/8, signed wrapping borrow 11/21, and OSES skew-cube products 9/18. Core
capabilities misses the requested 300/448 target by five rows, while OSES and
aggregate-only validation exceed their 100/190 and 74/124 targets. No
individual validation case was inspected.

## Round-95 final zero-family algebra

Round 95 flattens selector XORs, associates nested mask conjunctions, adds
complement-factor and rectangle-product pullout, generalizes unary complement
cleanup, folds one-bit multiplication idempotence, and seeds two-variable
low-bit probes. Complemented-XOR subtraction exposes additive nilpotent
products to the existing mask proof. All candidates remain decidable or
proof-gated; `test/round95_test.ml` and the complete warning-clean
`DUNE_CONFIG__JOBS=1 make test` gate pass. The proof kernel is unchanged.

Six mandatory development checks hit their bounds: selectors reach 27/31,
complement factors 41/39, and dyadic cases 23/17. Additive cancellation reaches
13 for `aead05b7af95db63`; `296f1795f3169170` remains at 161 rather than 22.

Artifacts are `/tmp/r95-smoke/out.jsonl`, `/tmp/r95-v2-core64/out.jsonl`, and
`/tmp/r95-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Smoke preserves the
all-time record: 62/62 strict, 57/58 exact, at `0.7892x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 302/448 (67.4%) | 440 | 1.4404x |
| mba-oses-inspired-v2 | 190/190 | 104/190 (54.7%) | 190 | 1.8991x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 330/514 (64.2%) | 506 | 1.5519x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 76/124 (61.3%) | 124 | 1.6153x |

Every core family now has at least one exact hit: cyclic controlled exchange
reaches 1/8 and correlated divided difference remains 1/8. Core capabilities
passes 300 exact at 302/448; OSES misses the requested 106/190 threshold by two
rows. Crossed-radix reaches 8/18, dyadic norm carry 4/8, threshold triangles
13/39, OSES dyadic quotient 13/39, and masked payload splicing 36/39. No
individual validation case was inspected.

## Round-96 typed Wave-7 compiler recovery

Round 96 runs bounded DAG normalization for every small expression with at
least six cost units, enabling the existing typed candidates in the real CLI
pipeline. It adds generalized sign-mask arithmetic shifts, direct sign-fill
concatenation, widened narrow-count shift unwrapping, full mask-select
commutations, equality-to-zero cleanup, ITE shift/rotate factoring, high-bit
count assembly, rotate half-stages, split-half sign reconstruction, and extended
sum carry stripping. `test/round96_test.ml` covers 32-bit identities with
independent replay. The external-backend timing check passed in isolation and
the complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gate subsequently
passed. The proof kernel is unchanged.

Eight mandatory development checks hit their requested bounds. Remaining
split-barrel and nested-limb checks improve but remain above target, including
`ec396...` at 45, `0be02...` at 30, and the large nested carry cases at 94/114.

Artifacts are `/tmp/r96-smoke/out.jsonl`, `/tmp/r96-v2-typed64/out.jsonl`,
`/tmp/r96-v2-typed64-score.txt`, `/tmp/r96-v2-typed32/out.jsonl`, and
`/tmp/r96-v2-typed32-score.txt`. Independent replay establishes all 478 rows
with zero refutations, unknowns, errors, or timeouts. Smoke sets a new record:
62/62 strict, 57/58 exact, at `0.7835x`.

| Typed panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| typed64 boundaries | 200/200 | 155/200 (77.5%) | 191 | 1.1768x |
| typed64 regression | 8/8 | 8/8 | 8 | 1.0000x |
| typed32 boundaries | 200/200 | 155/200 (77.5%) | 191 | 1.1718x |
| typed32 regression | 8/8 | 8/8 | 8 | 1.0000x |

Typed count/cast/sign-fill and total division reach 100%; staggered field
packing reaches 22/24, mixed-sort projection 17/18, predicate routing 19/24,
and comparison consumers 18/24. Aggregate-only typed64 validation improves to
35/47 at `1.1765x`; typed32 validation is 23/31 at `1.2498x`. Exact counts
reproduce perfectly across 64- and 32-bit tracks. Decoded boundary placement
remains the sole 0% typed family at 0/8, so the requested zero-0%-family target
was not reached. No individual validation case was inspected.

## Round-96B guarded pipeline and limb polish

Round 96B restores the original `>256` main-DAG threshold, retaining narrow
division as the only small-root exception and recovering comparison/cross-limb
results. Barrel stages now accept direct high bits and equality-to-zero branch
orientation with arbitrary contiguous count slices. Power-of-two rotate counts
drop irrelevant high concatenated bits. Zero-high limb addition/subtraction,
ITE mask reconstruction, and carry correction replay are added; focused replay
coverage extends `test/round96_test.ml`. The complete warning-clean
`DUNE_CONFIG__JOBS=1 make test` gate passes; the proof kernel is unchanged.

Artifacts are `/tmp/r96b-smoke/out.jsonl`, `/tmp/r96b-v2-typed64/out.jsonl`,
`/tmp/r96b-v2-typed64-score.txt`, `/tmp/r96b-v2-typed32/out.jsonl`, and
`/tmp/r96b-v2-typed32-score.txt`. Independent replay establishes all 478 rows
with zero refutations, unknowns, errors, or timeouts. Smoke records 62/62
strict, 57/58 exact, at `0.7942x`.

| Typed panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| typed64 boundaries | 200/200 | 164/200 (82.0%) | 194 | 1.1142x |
| typed64 regression | 8/8 | 8/8 | 8 | 1.0000x |
| typed32 boundaries | 200/200 | 169/200 (84.5%) | 194 | 1.0951x |
| typed32 regression | 8/8 | 8/8 | 8 | 1.0000x |

Comparison flag consumers returns to 24/24 exact, cross-limb carry/borrow rises
to 15/18, guarded movement 14/18, predicate routing 21/24, and staggered field
packing 14/24 on typed64. Aggregate-only typed64 validation sets a record 38/47
at `1.1160x`; typed32 reaches 23/31 at `1.1998x`. The two widths differ by five
exact rows rather than perfect parity, and decoded boundary placement remains
0/8, so the zero-0%-family target is still unmet. No individual validation case
was inspected.

## Round-97 factored deltas and zero-SMT sum identities

Round 97 adds factored XOR-delta recovery, symmetric signed compound-borrow/OR
combining, complement-delta folding, complement-factor pullout, and multi-term
`(1+K)` ring factoring. All new algebraic candidates use only ring and
linear-MBA replay; the direct DAG factor-group SMT path remains disabled so
historical decidable-only certificates stay SMT-free. `test/round97_test.ml`
and the complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gate pass. The
proof kernel is unchanged.

Ten mandatory development checks meet their target sizes, including factored
XOR deltas at 33/41/41, compound borrow at 14/14/14, complement deltas at 18/26,
and nonlinear polynomial unwrapping at 17/21. The large `060906...` multi-term
case remains unresolved at 168 rather than 25.

Artifacts are `/tmp/r97-smoke/out.jsonl`, `/tmp/r97-v2-core64/out.jsonl`, and
`/tmp/r97-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Smoke records 62/62
strict, 57/58 exact, at `0.7954x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 322/448 (71.9%) | 448 | 1.4070x |
| mba-oses-inspired-v2 | 190/190 | 104/190 (54.7%) | 190 | 1.9121x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 348/514 (67.7%) | 514 | 1.5322x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 78/124 (62.9%) | 124 | 1.5808x |

Core capabilities approaches the requested 330/448 (73%+) target at 322/448
(71.9%), while OSES remains two rows below 106/190. Threshold XOR-product
triangles reaches 25/39, interacting convolutions 17/39, signed wrapping borrow
13/21, order-three readouts 10/18, and quadratic transvection readouts 28/39.
All 660 rows strictly decrease in this run. No individual validation case was
inspected.

## Round-96B typed pipeline polish

Round 96B restores the `>256` main-DAG threshold while retaining targeted typed
cleanup, extends barrel conditions to bare and equality-tested high bits with
arbitrary contiguous count slices, strips high rotate-count bits, adds guarded
shift-count ITEs, aligns flattened bitwise-concat boundaries, and supports
zero-high and mixed-pair limb reconstruction plus nested carry-out chains.
`test/round96_test.ml` includes rotate-count and zero-high limb replay. The
complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gate passes; the proof
kernel is unchanged.

Focused development checks recover comparison and cross-limb targets, including
`bf381... -> 19`; split-barrel and deep carry chains improve but remain above
requested bounds (`0be02... -> 21`, `5cec... -> 56`, `b343... -> 70`).

Artifacts are `/tmp/r96b-smoke/out.jsonl`, `/tmp/r96b-v2-typed64/out.jsonl`,
`/tmp/r96b-v2-typed64-score.txt`, `/tmp/r96b-v2-typed32/out.jsonl`, and
`/tmp/r96b-v2-typed32-score.txt`. Independent replay establishes all 478 rows
with zero refutations, unknowns, errors, or timeouts. Smoke records 62/62
strict, 57/58 exact, at `0.7942x`.

| Typed panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| typed64 boundaries | 200/200 | 175/200 (87.5%) | 194 | 1.0827x |
| typed64 regression | 8/8 | 8/8 | 8 | 1.0000x |
| typed32 boundaries | 200/200 | 176/200 (88.0%) | 194 | 1.0651x |
| typed32 regression | 8/8 | 8/8 | 8 | 1.0000x |

Typed64 comparison consumers, count/cast/sign-fill, staggered packing, total
division, biased windows, and guarded lanes all reach 100%; mixed-sort
projection is 17/18 and predicate routing 21/24. Aggregate-only typed64
validation reaches 41/47 at `1.1022x`; typed32 reaches 26/31 at `1.1258x`.
Cross-width exact counts differ by one row. Decoded boundary placement remains
0/8, so the final zero-0%-family target is still unmet. No individual validation
case was inspected.

## Round-99 factored sums and compact linear MBA decomposition

Round 99 adds compositional half-limb product reconstruction, flattened
factored XOR-delta recovery, symmetric scaled compound XOR/OR identities,
complement-unit and signed multi-term `(1+K)` factoring, and a bounded
three-variable two-term linear-MBA basis search. All producer proofs use ring,
linear-MBA, or bounded mask obligations; `test/round99_test.ml`, historical
permutation replay, and the complete warning-clean `DUNE_CONFIG__JOBS=1 make
test` gate pass. The proof kernel is unchanged.

Ten mandatory development checks hit their requested bounds. The remaining
`fd5a...` factored three-input carry and `0609...` large multi-term case remain
unresolved.

Artifacts are `/tmp/r99-smoke/out.jsonl`, `/tmp/r99-v2-core64/out.jsonl`, and
`/tmp/r99-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Every audited core row
strictly decreases. Smoke records 62/62 strict, 57/58 exact, at `0.7931x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 348/448 (77.7%) | 448 | 1.3066x |
| mba-oses-inspired-v2 | 190/190 | 117/190 (61.6%) | 190 | 1.8866x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 380/514 (73.9%) | 514 | 1.4473x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 85/124 (68.5%) | 124 | 1.5010x |

Projected-limb products reaches 38/39, threshold XOR-product triangles 29/39,
signed wrapping borrow 15/21, interacting convolutions 23/39, dependent
feedback inverse 32/39, order-three readouts 15/18, and quadratic transvection
28/39. Core capabilities exceeds its requested 330/448 target at 348, while
OSES is one row below the requested 118/190. Cyclic controlled exchange measures 0/8 in this
parallel run, so the zero-0%-family property was not retained. No individual
validation case was inspected.

## Milestone-100 comprehensive portability and held-out verification

The unchanged `068359d` binary was independently replay-audited across five
sequential suites (1,404 rows). Combined with its authoritative 660-row core64
and 62-row smoke audits, Milestone 100 covers 2,126/2,126 established cases with
zero refutations, unknowns, errors, or timeouts. Artifacts:

```text
/tmp/m100-v2-core32/out.jsonl
/tmp/m100-v2-core32-score.txt
/tmp/m100-v2-typed64/out.jsonl
/tmp/m100-v2-typed64-score.txt
/tmp/m100-v2-typed32/out.jsonl
/tmp/m100-v2-typed32-score.txt
/tmp/m100-v2-typed16/out.jsonl
/tmp/m100-v2-typed16-score.txt
/tmp/m100-v1-heldout/out.jsonl
/tmp/m100-v1-heldout-score.txt
```

| Suite / panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| core32 capabilities | 448/448 | 346/448 (77.2%) | 448 | 1.2992x |
| core32 OSES | 190/190 | 141/190 (74.2%) | 190 | 1.5534x |
| core32 regression | 22/22 | 22/22 | 22 | 1.0000x |
| typed64 boundaries | 200/200 | 175/200 (87.5%) | 194 | 1.0859x |
| typed64 regression | 8/8 | 8/8 | 8 | 1.0000x |
| typed32 boundaries | 200/200 | 176/200 (88.0%) | 194 | 1.0651x |
| typed32 regression | 8/8 | 8/8 | 8 | 1.0000x |
| typed16 boundaries | 200/200 | 176/200 (88.0%) | 194 | 1.0691x |
| typed16 regression | 8/8 | 8/8 | 8 | 1.0000x |

Core32 establishes 660/660 with all 660 strict; aggregate-only validation is
100/125 exact at `1.2498x`. Typed64 establishes 208/208 with 175/200 boundaries
exact and aggregate-only validation 41/47 at `1.1022x`. Typed32 and typed16 both
reach 176/200 exact; their aggregate-only validation results are 26/31 at
`1.1258x` and 42/48 at `1.0339x`, respectively. No individual validation case
was inspected.

The strictly held-out v1 balanced panel establishes 120/120 with zero
refutations, unknowns, errors, or timeouts. All 8/8 controls remain unchanged,
all 112/112 transformed rows strictly decrease, 67/112 meet the reference, and
legacy quality is `1.5447x`. Compared with Milestone 92, held-out exact hits
improve from 63/112 to 67/112 and quality from `1.6276x` to `1.5447x`. No
individual held-out case, expression, identifier, output, or certificate was
inspected.

## Round-101 complement offsets and mask factoring

Round 101 adds complement-offset folding, direct mask-conjunction association,
flattened additive negation matching in factor pullout, and generalized
factored XOR-delta proof decomposition. Complement offsets and mask identities
use only ring and linear-MBA replay. `test/round101_test.ml`, historical
permutation replay, and the complete warning-clean `DUNE_CONFIG__JOBS=1 make
test` gate pass. The proof kernel is unchanged.

Nine mandatory development checks meet their bounds, including complement
offsets, cyclic mask association (`86fb... -> 30`), negated factors, `cd57...`,
and `2b8...`. The `fd5a...` factored three-input carry and `0609...` large
multi-term cases remain unresolved.

Artifacts are `/tmp/r101-smoke/out.jsonl`, `/tmp/r101-v2-core64/out.jsonl`, and
`/tmp/r101-v2-core64-score.txt`. Independent replay establishes all 722 rows
with zero refutations, unknowns, errors, or timeouts. Every core row strictly
decreases. Smoke records 62/62 strict, 57/58 exact, at `0.7966x`.

| Core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 344/448 (76.8%) | 448 | 1.3513x |
| mba-oses-inspired-v2 | 190/190 | 130/190 (68.4%) | 190 | 1.8152x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 383/514 (74.5%) | 514 | 1.4747x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 91/124 (73.4%) | 124 | 1.4786x |

OSES exceeds the requested 124/190 threshold at 130/190, while core
capabilities remains below 360/448 at 344. OSES correlated-factor lattices
reaches 34/39, quadratic transvection and dependent-feedback inverse 32/39,
linear overlap 36/39, threshold triangles 26/39, and cyclic controlled exchange
retains 1/8 exact. Aggregate-only validation sets records at 91/124 and
`1.4786x`; no individual validation case was inspected.

## Round-101B late complement-offset scheduling

Round 101B removes complement-offset rewriting from DAG normalization and local
candidate enumeration. A bounded, timeout-exempt zero-SMT bottom-up post-pass
now runs only after normalization, synthesis, and cleanup have converged. It
rejects arithmetic products and additive/subtractive trees as complement
targets, preventing early `~Mul` and `~(Plus/Minus)` barriers. A ring-replayed
signed-add cleanup removes double-negation structure introduced by late
folding. Existing complement peepholes use the same target restriction.

The 17-case development gate establishes and independently replays every row
with no refutations, unknowns, errors, or timeouts. Sixteen requested bounds
pass, including all nine recovered regression classes except the remaining
`2b8b...` three-input factored carry (`101`, target `39`). Recovered highlights
include order-three rows at `17/21/21`, signed-borrow rows at `14/14`, factored
delta rows at `51/33/27/29`, and all complement/mask/negated-factor targets.

The warning-clean serialized `DUNE_CONFIG__JOBS=1 make test` gate passes.
Artifacts are `/tmp/r101b-smoke/out.jsonl`,
`/tmp/r101b-v2-core64/out.jsonl`, and `/tmp/r101b-v2-core64-score.txt`.
Independent replay establishes all 722 rows with zero refutations, unknowns,
errors, or timeouts; every row strictly decreases. Smoke remains 57/58 exact at
`0.7931x`.

| Round-101B core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 349/448 (77.9%) | 448 | 1.3249x |
| mba-oses-inspired-v2 | 190/190 | 130/190 (68.4%) | 190 | 1.8167x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Round-101B core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 389/514 (75.7%) | 514 | 1.4502x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 90/124 (72.6%) | 124 | 1.4779x |

Compared with Round 101, core capabilities recovers five exact hits and dev
recovers six. OSES retains 130/190. Signed wrapping borrow returns to 15/21,
threshold XOR-product triangles to 29/39, and interacting product convolutions
to 24/39. Aggregate-only validation was not inspected case-by-case.

## Round 102 audit acceleration and Milestone-102 verification

Round 102 deliberately makes no engine or proof-kernel changes. It locks in the
proof-first audit path, ground-truth cost-only measurement, the source-indexed
v2 scorer, and an 11-second `make test-fast` feedback loop. The full
warning-clean `DUNE_CONFIG__JOBS=1 make test` gate passes; an initial run hit
the known contention-sensitive Tigress `target_1016` timeout, its focused rerun
passed, and the subsequent complete serialized gate was green.

### Speed and profiling findings

The Round-101B 660-case core64 profile contained 4,566 aggregate case-seconds
and took 571 seconds at eight workers. Direct whole-expression input SMT used
1,257 case-seconds (27.5%), redundant ground-truth SMT used 756 (16.6%), CHS
used 1,546 (33.9%), and normalization/OES timeout overruns accounted for about
820 (18.0%). Proof-first auditing now performs concrete sampling and independent
certificate replay before direct SMT, falling back to whole-expression SMT only
when replay is inconclusive. Ground-truth cost-only mode retains sampling and
cost extraction without the redundant candidate-to-reference SMT query.

| Core64 audit path | Wall time | Aggregate case time | Change |
|---|---:|---:|---:|
| Round-101B conventional audit | 571.0s | 4,566.0s | baseline |
| Milestone-102 proof-first/cost-only | 328.4s | 2,546.3s | 42.5% wall / 44.2% case-time reduction |

`score_leeky_v2.py` now reads only source files named by the audit rows, reducing
scoring from roughly 12--15 seconds to about 0.07 seconds. `make test-fast` runs
selected OCaml parser, proof-kernel, evaluator, synthesis, and Round-101 tests
plus the Python audit/adaptation tests in about 11 seconds. New audit tests cover
replay-first SMT skipping, sample refutation, invalid certificates, replay
fallback to direct SMT, and ground-truth cost-only behavior.

Timeout experiments were intentionally not shipped. Forking every equivalence
query enforced isolation but destroyed incremental Bitwuzla reuse and pushed
many 2.5--4 second cases past the global budget. Fractional `ITIMER_REAL`
experiments did not reliably interrupt long C-side calls and introduced unstable
quality under parallel load. Aggressive in-process clamping likewise removed
accepted rewrites in OSES and the Tigress regression suite. These approaches
must not be repeated without a solver-session-preserving design and a full
quality gate.

### Milestone-102 aggregate verification

All suites ran sequentially with eight workers and
`--proof-first --ground-truth-costs-only`. Independent certificate replay
establishes all 2,126/2,126 rows with zero refutations, unknowns, errors, or
external audit timeouts. Validation splits and the v1 panel remained strictly
aggregate-only; no individual held-out or validation case, expression,
identifier, output, or certificate was inspected.

| Suite | Established | Strict | Exact <= reference | Quality | Wall time |
|---|---:|---:|---:|---:|---:|
| regression smoke | 62/62 | 62 | 57/58 eligible | 0.7943x | 20.5s |
| v2 core64 | 660/660 | 660 | 496/660 | — | 328.4s |
| v2 core32 | 660/660 | 660 | 520/660 | — | 281.3s |
| v2 typed64 | 208/208 | 202 | 183/208 | — | 121.9s |
| v2 typed32 | 208/208 | 202 | 184/208 | — | 114.7s |
| v2 typed16 | 208/208 | 202 | 184/208 | — | 114.5s |
| v1 held-out balanced64 | 120/120 | 112 | 68/112 transformed | 1.5251x | 55.1s |

Core panel detail:

| Width/panel | Established | Exact <= reference | Quality |
|---|---:|---:|---:|
| core64 capabilities | 448/448 | 348/448 | 1.3324x |
| core64 OSES-inspired | 190/190 | 126/190 | 1.9005x |
| core64 regression | 22/22 | 22/22 | 1.0000x |
| core32 capabilities | 448/448 | 351/448 | 1.2790x |
| core32 OSES-inspired | 190/190 | 147/190 | 1.5407x |
| core32 regression | 22/22 | 22/22 | 1.0000x |

Typed panel detail:

| Width | Boundaries exact | Regression | Validation exact/quality |
|---|---:|---:|---:|
| 64 | 175/200 at 1.0859x | 8/8 | 41/47 at 1.1061x |
| 32 | 176/200 at 1.0647x | 8/8 | 26/31 at 1.1258x |
| 16 | 176/200 at 1.0695x | 8/8 | 42/48 at 1.0355x |

The strictly held-out v1 aggregate has 8/8 unchanged controls and 112/112
strictly reduced transformed rows. Of the transformed rows, 68/112 meet the
reference at `1.5251x` geometric-mean legacy quality. The seven suites consumed
1,036.4 seconds of sequential wall time.

## Round 103 Engine 1: mask-conditioned cofactoring

Round 103 adds two width-polymorphic, zero-SMT engines. The disjoint-mask
selector pass canonicalizes complement masks, including arithmetic-complement
bridges, converts provably disjoint OR arms to XOR, distributes masked XOR
payloads, cancels duplicate noise, factors common mask cubes, applies De Morgan
mask extraction, and merges complementary cubes. Arithmetic mux cleanup rewrites
`B + (M & A) - (M & B)` into `B ^ (M & (A ^ B))` before selector synthesis.

The Shannon/Davio pass extends exact linear-MBA truth-table reconstruction to
four through eight atoms. It uses memoized Shannon, positive-Davio, and
negative-Davio decompositions, strips dead and linear-XOR variables, supports
small additive holdouts, and reuses AC ring bridges from linear atom extraction.
All producer edges use only `linear_mba_mod2w` and optional `ring_mod2w` rules;
`src/proof/rewrite_proof.ml` is unchanged.

`test/round103_test.ml` covers disjoint OR cancellation, arithmetic-complement
masks, XOR and complemented-XOR noise, complementary cubes, arithmetic muxes,
five-atom Shannon/Davio synthesis, width portability at 8/16/32/64 bits, a
carry-bearing negative case, and independent certificate replay. `make
test-fast` passes. The complete warning-clean `DUNE_CONFIG__JOBS=1 make test`
gate passes after a contention-sensitive retry for the known Tigress
`target_1016` case.

The 12-case development gate establishes and independently replays every row
with zero refutations, unknowns, errors, or timeouts. Ten meet the requested
bounds. All seven displaced-selector cases fall from costs 84--365 to 21--34;
cyclic rows reach 27, 65, and 75, while two remaining cyclic cases stop at 77
and 145.

Proof-first artifacts are `/tmp/r103-smoke/out.jsonl` and
`/tmp/r103-v2-core64/out.jsonl`; score output is
`/tmp/r103-v2-core64-score.txt`. Smoke establishes 62/62 strict reductions
with zero refutations, unknowns, errors, or audit timeouts, 57/58 eligible exact,
and a new `0.7874x` quality record in 20.9 seconds.

| Round-103 core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 385/448 (85.9%) | 448 | 1.1530x |
| mba-oses-inspired-v2 | 190/190 | 125/190 (65.8%) | 190 | 1.7313x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Round-103 core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 413/514 (80.4%) | 514 | 1.2971x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 97/124 (78.2%) | 124 | 1.3191x |

Core64 establishes 660/660 with 660 strict reductions and zero refutations,
unknowns, errors, or audit timeouts in 331.9 seconds. Compared with the
Milestone-102 measurement, capabilities gains 37 exact hits, aggregate-only
validation gains eight, and total exact hits rise from 496/660 to 532/660.
Displaced nonlinear selectors jumps from 8/39 to 37/39 exact at `0.971x`, and
cyclic controlled exchange rises from 1/8 to 3/8 at `1.416x`. No individual
validation case was inspected.

## Round 104 Engine 2: 2-adic ideals and ring cancellation

Round 104 adds width-polymorphic high-mask and square-zero-ideal reasoning.
`high_mask_ideal_cancel_candidate` recognizes additive differences between
high-masked bases and ideal perturbations, normalizes commuted and reassociated
sums, proves ideal membership with `low_zero_mask_proof`, uses a masked
no-carry bridge, and finishes by ring normalization. A general common-factor
ring cancellation pass flattens additive and multiplicative AC structure,
factors shared opaque products, simplifies the residual with sparse ring
normalization, and rebuilds a strictly smaller product. This collapses all six
focused OSES dyadic quotient cases to their 22--31 node references.

The ideal complement pass handles `(P + H) * A + H * B` when `A + B = 0`,
including flattened shared-factor products and semilinear constant-mask
complements. Low-zero analysis now memoizes DAG valuations and AC canonical
forms, understands low-slice subtraction, recognizes masked-complement deltas,
and supports a bounded early top-down low-zero attempt before expensive
bottom-up work. Final cleanup retries high-mask, complement, masked-delta, and
common-factor candidates transactionally. All accepted edges use existing SMT,
ring, linear-MBA, semilinear-MBA, and low-zero rules;
`src/proof/rewrite_proof.ml` remains unchanged.

`test/round104_test.ml` exercises high-mask annihilation, ideal complement
factoring, low-slice valuation, square-zero products, negative borrow and
non-nilpotent boundaries, widths 8/16/32/64, and independent replay.
`make test-fast` passes. The complete warning-clean
`DUNE_CONFIG__JOBS=1 make test` gate passes after one contention-sensitive
retry involving the known Tigress and low-zero timeout tests.

The 12-case development gate establishes and independently replays every row
with zero refutations, unknowns, errors, or audit timeouts. Seven requested
bounds pass: all six OSES dyadic targets reach exact costs `25/31/30/30/22/31`,
and `54a2f25a...` reaches 11. Five crossed-radix cases remain timeout-limited.

Proof-first artifacts are `/tmp/r104-smoke/out.jsonl` and
`/tmp/r104-v2-core64/out.jsonl`; score output is
`/tmp/r104-v2-core64-score.txt`. Smoke establishes 62/62 strict reductions,
57/58 eligible exact, and retains the `0.7874x` record with zero refutations,
unknowns, errors, or audit timeouts in 21.9 seconds.

| Round-104 core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 384/448 (85.7%) | 448 | 1.1418x |
| mba-oses-inspired-v2 | 190/190 | 136/190 (71.6%) | 190 | 1.7004x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Round-104 core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 421/514 (81.9%) | 514 | 1.2682x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 99/124 (79.8%) | 124 | 1.3605x |

Core64 establishes 660/660 with 660 strict reductions and zero refutations,
unknowns, errors, or audit timeouts in 346.9 seconds. Relative to Round 103,
OSES gains 11 exact hits, aggregate-only validation gains two, dev gains eight,
and total exact hits rise from 532/660 to 542/660. OSES dyadic quotient products
jumps from 15/39 to 26/39 exact and improves from `3.040x` to `1.775x`.
Crossed-radix exact count remains 7/18 while quality improves from `9.863x` to
`8.858x`. No individual validation case was inspected.

## Milestone-104 cross-width and held-out verification

The exact Round-104 binary (`6b687f3`) was audited sequentially at eight workers
with proof-first replay and ground-truth cost-only measurement. Together with
the fresh Round-104 smoke and core64 runs, all 2,126/2,126 rows independently
replay with zero refutations, unknowns, errors, or audit timeouts. Validation
splits and the v1 panel remained aggregate-only; no individual validation or
held-out case, expression, identifier, output, or certificate was inspected.

| Suite | Established | Strict | Exact <= reference | Quality | Wall time |
|---|---:|---:|---:|---:|---:|
| regression smoke | 62/62 | 62 | 57/58 eligible | 0.7874x | 21.9s |
| v2 core64 | 660/660 | 660 | 542/660 | — | 346.9s |
| v2 core32 | 660/660 | 660 | 533/660 | — | 295.1s |
| v2 typed64 | 208/208 | 202 | 182/208 | — | 122.3s |
| v2 typed32 | 208/208 | 202 | 183/208 | — | 115.8s |
| v2 typed16 | 208/208 | 202 | 183/208 | — | 121.2s |
| v1 held-out balanced64 | 120/120 | 112 | 67/112 transformed | 1.5469x | 54.0s |

Cross-width core detail and direct Milestone-102 comparison:

| Core32 panel/split | Milestone 102 | Milestone 104 | M104 quality |
|---|---:|---:|---:|
| capabilities | 351/448 | 376/448 | 1.2260x |
| OSES-inspired | 147/190 | 135/190 | 1.6333x |
| regression | 22/22 | 22/22 | 1.0000x |
| aggregate val | 102/125 | 101/125 | 1.2477x |
| all core32 | 520/660 | 533/660 | — |

Typed portability remains stable across unseen widths:

| Width | M102 boundaries | M104 boundaries | Regression | Aggregate val |
|---|---:|---:|---:|---:|
| 64 | 175/200 at 1.0859x | 174/200 at 1.0882x | 8/8 | 41/47 at 1.1022x |
| 32 | 176/200 at 1.0647x | 175/200 at 1.0668x | 8/8 | 26/31 at 1.1258x |
| 16 | 176/200 at 1.0695x | 175/200 at 1.0712x | 8/8 | 42/48 at 1.0355x |

The strictly held-out v1 aggregate has 8/8 unchanged controls and 112/112
strictly reduced transformed rows. It records 67/112 transformed exact at
`1.5469x`, compared with 68/112 at `1.5251x` in Milestone 102. These small
parallel-run variations do not affect proof status: every row is independently
established.

## Round 105 divided differences and conjugate powers

Round 105 extends compound-borrow matching with arithmetic-complement bridges,
adds a guarded repeated-subtree opaque ring normalizer, and canonicalizes shared
bitwise atoms before polynomial cancellation. The opaque pass is restricted to
nonlinear multiplication and large roots so linear masked sums continue through
the mask-bucket and linear-MBA pipelines.

The 2-adic engine now decomposes additive factors into canonical base and ideal
parts, pairs conjugate square-zero factors, and reduces narrow 4--8-bit
Carmichael powers to bit parity. General common-factor ring cancellation also
factors distributive sums inside larger differences. A high-shift XOR cleanup
combines overlapping shifts whose carry can only leave the word; this sets a
new regression-smoke record. All candidates remain proof-gated and independently
replayable; `src/proof/rewrite_proof.ml` is unchanged.

`test/round105_test.ml` covers complement-of-difference compound borrow,
repeated-subtree polynomial cancellation, conjugate nilpotents, Carmichael
powers at widths 4/5/6, a width-3 negative case, and independent replay.
`make test-fast` and the complete warning-clean `DUNE_CONFIG__JOBS=1 make test`
gates pass; contention-sensitive solver checks required the usual clean retry.

Focused development checks establish and replay 8/8 rows with zero
refutations, unknowns, errors, or audit timeouts. Both dyadic-norm-carry targets
beat their references at costs 23 and 25. Two correlated divided-difference
variants reach 26, and distributive factoring reaches 22 in a focused run;
three larger complement/canonicalization variants remain unresolved.

Proof-first artifacts are `/tmp/r105-smoke/out.jsonl` and
`/tmp/r105-v2-core64/out.jsonl`; score output is
`/tmp/r105-v2-core64-score.txt`. Smoke establishes 62/62 strict reductions,
57/58 eligible exact, and a new `0.7824x` quality record with zero refutations,
unknowns, errors, or audit timeouts in 21.6 seconds.

| Round-105 core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 391/448 (87.3%) | 448 | 1.0992x |
| mba-oses-inspired-v2 | 190/190 | 132/190 (69.5%) | 190 | 1.5750x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Round-105 core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 424/514 (82.5%) | 514 | 1.2183x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 99/124 (79.8%) | 124 | 1.2452x |

Core64 establishes 660/660 with 660 strict reductions and zero refutations,
unknowns, errors, or audit timeouts in 347.1 seconds. Relative to Round 104,
capabilities gains seven exact hits, dev gains three, total exact rises from
542/660 to 545/660, and aggregate-only validation retains 99/124 while quality
improves from `1.3605x` to `1.2452x`. Dyadic norm carry reaches 8/8 exact at
`0.786x`; correlated divided difference gains its first exact hit and improves
from `109.558x` to `48.692x`. No individual validation case was inspected.

## Round 106 top-down borrow, polynomial, and low-zero fast paths

Round 106 adds a bounded entry fast path for large compound-borrow structures.
It descends one XOR layer, invokes compound-borrow only on additive nodes with
an actual scaled-AND signature, and runs a deep repeated-subtree polynomial
normalizer only after a borrow rewrite or on a guarded nonlinear root. The deep
normalizer recursively AC-canonicalizes Boolean atoms, unifies complemented XOR
forms, and expands NOT over ring expressions. It is separate from the ordinary
opaque normalizer so e-graph extraction and small masked sums retain their
Round-105 behavior.

The entry low-zero pass remains narrowly bounded to avoid the exponential and
portfolio-starvation regressions found during profiling. Round 106 also adds a
small high-shift XOR fold for overlapping top-of-word shifts and preserves the
existing commuted arithmetic-mux, additive-tail holdout, and high-mask
canonicalization engines. `src/proof/rewrite_proof.ml` is unchanged.

`test/round106_test.ml` covers commuted arithmetic muxes and
complement-of-difference borrow proofs at widths 16/32/64 with independent
replay. `make test-fast` and the complete warning-clean
`DUNE_CONFIG__JOBS=1 make test` gate pass; the full gate required one clean
retry for a contention-sensitive Tigress threshold.

The ten-case development gate establishes and independently replays every row
with zero refutations, unknowns, errors, or audit timeouts. `95974251...`
reaches 26 and `9bb55940...` reaches 11; `9806e1b1...` falls to 55, while the
larger divided-difference cases fall substantially but remain above reference.

Proof-first artifacts are `/tmp/r106-smoke/out.jsonl` and
`/tmp/r106-v2-core64/out.jsonl`; score output is
`/tmp/r106-v2-core64-score.txt`. Smoke establishes 62/62 strict reductions,
57/58 eligible exact, and retains the `0.7824x` record with zero refutations,
unknowns, errors, or audit timeouts in 21.7 seconds.

| Round-106 core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 395/448 (88.2%) | 448 | 1.0748x |
| mba-oses-inspired-v2 | 190/190 | 135/190 (71.1%) | 190 | 1.4709x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Round-106 core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 429/514 (83.5%) | 514 | 1.1697x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 101/124 (81.5%) | 124 | 1.2242x |

Core64 establishes 660/660 with 660 strict reductions and zero refutations,
unknowns, errors, or audit timeouts in 341.8 seconds. Relative to Round 105,
capabilities gains four exact hits, OSES gains three, dev gains five,
aggregate-only validation gains two, and total exact rises from 545/660 to
552/660. Correlated divided difference rises from 1/8 at `48.692x` to 2/8 at
`20.706x`; crossed-radix rises from 6/18 at `10.805x` to 7/18 at `8.835x`.
Dyadic norm carry remains 8/8 exact. No individual validation case was
inspected.

## Round 107 low-zero ideals, majority triangles, and semilinear masks

Round 107 adds redundant high-mask stripping for values already known to have
zero low bits and low-slice perturbation erasure beneath `restrict(0,k-1)`.
The latter removes additive, XOR/OR, and multiplicative `(1 +/- E)` feedback
terms whenever `E` lies in the corresponding high ideal. Both rules reuse
`low_zero_mask_proof` plus a small masked endpoint obligation. They are exposed
through a dedicated DAG-only candidate so e-graph local extraction retains its
previous candidate set and regression behavior.

The three-input carry pass now recognizes the compressed majority form
`(P & Q) | (R & (P ^ Q))`, allowing factored `P + Q + R` expressions to collapse
to `P ^ Q ^ R` through ring and linear-MBA edges. A semilinear masked-complement
sum rule handles `~m + (m & a) - (~m & (a ^ b))`. Existing commuted arithmetic
mux and Shannon/Davio holdout support remains active. All changes are
width-polymorphic and `src/proof/rewrite_proof.ml` is unchanged.

`test/round107_test.ml` covers high-mask stripping, low-slice feedback erasure,
compressed majority carry, semilinear mask sums, widths 8/16/32/64, and
independent replay. `make test-fast`, the focused normalization regression, and
the complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gate pass.

The 15-case development gate establishes and independently replays every row
with zero refutations, unknowns, errors, or audit timeouts. Highlights include
`9bb55940... -> 11`, exact dyadic quotient rows at 30 and 26, majority-triangle
rows at 33 and 39, and a feedback-inverse reduction from 822 to 294. Several
larger crossed-radix, feedback, cyclic, and divided-difference cases remain
above reference.

Proof-first artifacts are `/tmp/r107-smoke/out.jsonl` and
`/tmp/r107-v2-core64/out.jsonl`; score output is
`/tmp/r107-v2-core64-score.txt`. Smoke establishes 62/62 strict reductions,
57/58 eligible exact, and a new `0.7797x` quality record with zero refutations,
unknowns, errors, or audit timeouts in 21.9 seconds.

| Round-107 core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 400/448 (89.3%) | 448 | 1.0644x |
| mba-oses-inspired-v2 | 190/190 | 133/190 (70.0%) | 190 | 1.4794x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Round-107 core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 432/514 (84.0%) | 514 | 1.1617x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 101/124 (81.5%) | 124 | 1.2267x |

Core64 establishes 660/660 with 660 strict reductions and zero refutations,
unknowns, errors, or audit timeouts in 338.7 seconds. Relative to Round 106,
capabilities gains five exact hits, dev gains three, total exact rises from
552/660 to 555/660, and aggregate-only validation retains 101/124. Threshold
XOR-product triangles jumps from 28/39 to 34/39 exact and improves from
`1.244x` to `1.075x`. Crossed-radix retains 7/18 and correlated divided
difference retains 2/8. No individual validation case was inspected.

## Round 108 canonical high masks and semilinear complements

Round 108 fixes high-mask ideal cancellation so both the perturbed term and its
unperturbed partner are rebuilt from the same canonical base. Arithmetic and
Boolean complement bridges now travel through the linear-MBA channel while the
remaining distribution is closed by ring proof. The round also adds constant
complement masks to semilinear masked-sum recovery and introduces a strictly
decreasing bitwise low-slice pull-up candidate.

Deep opaque polynomial normalization now substitutes paired `E`/`~E` only at
ring positions; it no longer descends into Boolean atoms such as `(~x) & y`.
New high-mask and low-slice ideal candidates remain isolated from e-graph local
candidate enumeration, preserving nonlinear extraction regressions and narrow
Carmichael arithmetic. `src/proof/rewrite_proof.ml` is unchanged.

`test/round108_test.ml` covers bitwise restrict pull-up and constant semilinear
masks at widths 8/16/32/64. The Round-104 high-mask tests were updated for the
separate linear bridge channel. `make test-fast`, the focused normalization
regression, and the complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gate
pass.

The focused 12-case gate establishes and independently replays every row with
zero refutations, unknowns, errors, or audit timeouts. `76233889...` reaches its
20-node reference and `26beca3d...` remains exact at 30. Larger bilinear,
feedback, paired-complement, and cyclic cases remain above reference.

Proof-first artifacts are `/tmp/r108-smoke/out.jsonl` and
`/tmp/r108-v2-core64/out.jsonl`; score output is
`/tmp/r108-v2-core64-score.txt`. Smoke establishes 62/62 strict reductions,
57/58 eligible exact, and retains the `0.7797x` record with zero refutations,
unknowns, errors, or audit timeouts in 22.0 seconds.

| Round-108 core panel | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| mba-core-capabilities-v2 | 448/448 | 398/448 (88.8%) | 448 | 1.0907x |
| mba-oses-inspired-v2 | 190/190 | 134/190 (70.5%) | 190 | 1.5083x |
| mba-regression-v2 | 22/22 | 22/22 | 22 | 1.0000x |

| Round-108 core split | Established | Exact <= reference | Strict | Quality |
|---|---:|---:|---:|---:|
| dev | 514/514 | 430/514 (83.7%) | 514 | 1.2058x |
| regression | 22/22 | 22/22 | 22 | 1.0000x |
| val | 124/124 | 102/124 (82.3%) | 124 | 1.1824x |

Core64 establishes 660/660 with 660 strict reductions and zero refutations,
unknowns, errors, or audit timeouts in 337.7 seconds. Relative to Round 107,
OSES gains one exact hit and aggregate-only validation gains one, setting a new
validation record of 102/124 and improving quality from `1.2267x` to `1.1824x`.
OSES skew-cube product differences rises from 7/18 to 9/18 exact, and dependent
feedback quality improves from `1.490x` to `1.384x`. Parallel exact totals vary
slightly to 554/660; every output remains strictly reduced and independently
proved. No individual validation case was inspected.

## Round 109 typed Wave 9

Round 109 adds typed-only compiler recovery for sign-bit-flipped comparisons,
guarded shift clamps, nested limb borrow flags, De Morgan predicate muxes, and
half-word barrel decoders. The rules are structurally gated on `Ite`, typed
comparisons, casts, slices, concatenation, or shifts, so pure core MBA inputs
incur no new candidate work. All rewrites remain SMT/proof-gated and
`src/proof/rewrite_proof.ml` is unchanged.

The sign-flip rule converts unsigned comparisons under sign-bit/low-mask XORs
to signed comparisons, including complemented operands. Guarded movement
reconstructs compact concatenated shift counts from clamp ITEs. Nested borrow
flags recombine adjacent high/low limbs and apply iteratively to deeper chains.
The barrel decoder pass recognizes power-of-two word decoders and reconstructs
the original full shift amount. Predicate mux cleanup recovers the typed ITE
from its De Morgan mask form.

`test/round109_test.ml` covers all four engines at widths 16/32/64 with
independent certificate replay. The 12-case typed64 development gate establishes
and replays every row with zero refutations, unknowns, errors, or audit
timeouts. Guarded movement reaches all three references, two nested-flag rows
reach 48, and both sign-flipped comparison rows beat their references; the
largest barrel and one four-limb borrow case remain unresolved. `make test-fast`
and the complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gate pass after
a contention-sensitive retry.

All three typed suites and smoke ran sequentially with eight workers and
proof-first replay. Every one of the 686 rows is established with zero
refutations, unknowns, errors, or audit timeouts. Typed validation remained
aggregate-only; no individual validation case was inspected.

| Round-109 suite | Established | Strict | Exact <= reference | Quality | Wall time |
|---|---:|---:|---:|---:|---:|
| typed64 | 208/208 | 204 | 191/208 | — | 122.0s |
| typed32 | 208/208 | 204 | 197/208 | — | 116.3s |
| typed16 | 208/208 | 204 | 197/208 | — | 114.9s |
| regression smoke | 62/62 | 62 | 57/58 eligible | 0.7797x | 20.7s |

| Width | Boundaries exact / quality | Regression | Aggregate val exact / quality |
|---|---:|---:|---:|
| 64 | 183/200 (91.5%) at 1.0612x | 8/8 | 42/47 at 1.0906x |
| 32 | 189/200 (94.5%) at 1.0414x | 8/8 | 28/31 at 1.1066x |
| 16 | 189/200 (94.5%) at 1.0457x | 8/8 | 47/48 at 0.9960x |

Relative to Milestone 104, boundary exact counts improve by 9 at 64 bits and by
14 at both unseen widths. Typed guarded movement reaches 18/18 exact at every
width; typed64 nested-flag arithmetic rises from 2/8 to 4/8 and predicate
routing from 20/24 to 22/24. On unseen 32/16-bit suites, nested flags reach 7/8
and predicate routing reaches 23/24. Smoke retains the `0.7797x` record.

## Milestone-109 final overnight verification

The exact verified Round-109 binary (`4025674`) was rebuilt and audited across
eight suites sequentially at eight workers with proof-first replay and
ground-truth cost-only measurement. All 2,786/2,786 rows independently replay
with zero refutations, unknowns, errors, or audit timeouts. Validation splits
and the balanced v1 panel remained aggregate-only; no individual validation or
held-out case, expression, identifier, output, or certificate was inspected.

| Suite | Established | Strict | Exact <= reference | Quality | Wall time |
|---|---:|---:|---:|---:|---:|
| regression smoke | 62/62 | 62 | 57/58 eligible | 0.7797x | 23.1s |
| v2 core64 | 660/660 | 660 | 546/660 | — | 343.1s |
| v2 core32 | 660/660 | 660 | 551/660 | — | 298.1s |
| v2 core16 | 660/660 | 660 | 550/660 | — | 281.9s |
| v2 typed64 | 208/208 | 204 | 190/208 | — | 122.5s |
| v2 typed32 | 208/208 | 204 | 197/208 | — | 116.5s |
| v2 typed16 | 208/208 | 204 | 197/208 | — | 115.5s |
| v1 held-out balanced64 | 120/120 | 112 | 68/112 transformed | 1.5261x | 57.4s |

Core cross-width detail:

| Width/panel | Established | Exact <= reference | Quality |
|---|---:|---:|---:|
| core64 capabilities | 448/448 | 393/448 | 1.1267x |
| core64 OSES-inspired | 190/190 | 131/190 | 1.6692x |
| core64 regression | 22/22 | 22/22 | 1.0000x |
| core32 capabilities | 448/448 | 387/448 | 1.1687x |
| core32 OSES-inspired | 190/190 | 142/190 | 1.4884x |
| core32 regression | 22/22 | 22/22 | 1.0000x |
| core16 capabilities | 448/448 | 387/448 | 1.1750x |
| core16 OSES-inspired | 190/190 | 141/190 | 1.4528x |
| core16 regression | 22/22 | 22/22 | 1.0000x |

Aggregate-only core validation records are 101/124 at `1.2886x` for 64 bits,
104/125 at `1.2031x` for 32 bits, and 92/111 at `1.2765x` for the newly audited
16-bit core suite. Compared with Milestone 104, total core32 exact improves from
533/660 to 551/660; core16 establishes a new 550/660 portability baseline.

Typed cross-width detail:

| Width | Boundaries exact / quality | Regression | Aggregate val exact / quality |
|---|---:|---:|---:|
| 64 | 182/200 at 1.0639x | 8/8 | 42/47 at 1.0906x |
| 32 | 189/200 at 1.0410x | 8/8 | 28/31 at 1.1066x |
| 16 | 189/200 at 1.0457x | 8/8 | 47/48 at 0.9960x |

The strictly held-out v1 aggregate has 8/8 unchanged controls and 112/112
strictly reduced transformed rows. It records 68/112 transformed exact at
`1.5261x`, improving on Milestone 104's 67/112 at `1.5469x`. Total sequential
wall time for all eight suites was 1,358.2 seconds.

## Round 111 zero-SMT Boolean overlap cleanup

Round 111 profiles the order-three timeout path and identifies repeated
`dag-shannon-davio` proof attempts as the four one-second inconclusive queries.
Aggressive global SMT-budget and zero-SMT gating experiments were rejected
because they regressed crossed-radix and e-graph extraction gates. The shipped
change is the safe O(1), zero-SMT precursor for the universal overlap identities
`(a & b) + (a | b)`, `(a & b) + (a ^ b)`, and `(a | b) - (a & b)`. It runs
before Shannon/Davio and certifies through `linear_mba_mod2w`.

`test/round111_test.ml` covers all three overlap identities and every commuted
arithmetic-mux orientation at widths 16/32/64 with independent replay.
`make test-fast`, focused normalization and crossed-radix regressions, and the
complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gate pass after one
contention-sensitive retry. `src/proof/rewrite_proof.ml` is unchanged.

The six-case development gate establishes and independently replays every row
with zero refutations, unknowns, errors, or audit timeouts. `24949dce...`
retains exact cost 20, `95974251...` retains 26, and `02d62080...` reaches 11;
the second crossed-radix and two cyclic cases remain unresolved. The profiled
case still spends roughly four seconds in non-proof candidate work, so the
sub-second target is not claimed.

Proof-first artifacts are `/tmp/r111-smoke/out.jsonl`,
`/tmp/r111-v2-core64/out.jsonl`, and `/tmp/r111-v2-core32/out.jsonl`. All 1,382
rows establish with zero refutations, unknowns, errors, or audit timeouts.
Smoke retains 62/62 strict reductions, 57/58 eligible exact, and `0.7797x` in
20.3 seconds.

| Round-111 core panel | core64 exact / quality | core32 exact / quality |
|---|---:|---:|
| capabilities | 396/448 at 1.1006x | 390/448 at 1.1693x |
| OSES-inspired | 138/190 at 1.4875x | 148/190 at 1.3583x |
| regression | 22/22 at 1.0000x | 22/22 at 1.0000x |

| Aggregate split | core64 | core32 |
|---|---:|---:|
| dev | 433/514 at 1.1984x | 429/513 at 1.2346x |
| regression | 22/22 at 1.0000x | 22/22 at 1.0000x |
| val | 101/124 at 1.2268x | 109/125 at 1.1749x |

Core64 completes in 331.7 seconds and core32 in 284.5 seconds. Relative to
Milestone 109, total exact rises from 546/660 to 556/660 at 64 bits and from
551/660 to 560/660 at 32 bits. Core64 capabilities gains three exact hits and
OSES gains seven; core32 capabilities gains three, OSES gains six, and
aggregate-only validation gains five. The unseen-width order-three family
remains unresolved at 0/18. No individual validation case was inspected.

## Round 113 DAG normalization architecture

Round 113 replaces repeated whole-expression cost walks inside
`dag_bottom_up_simplify` with one persistent DAG memo. The memo uses the same
saturating unary, binary, and conditional costs as `Utils.size_of_expr`, with
bit-for-bit parity across legacy, paper-AST, instruction, and readability cost
models. Pure-bitwise classification is likewise memoized; semantic child
recovery now skips leaves, constants, multiplication roots, and already-pure
Boolean subtrees. Leaves return immediately, and the duplicate non-ring
`linear_candidates` fallback is removed.

Shannon/Davio now rejects multiplication roots, avoids additive holdout search
when a direct candidate exists, and suppresses ring-bridge proposals whose
source still contains nonlinear multiplication. Algebraic compositional checks
with no direct SMT edges disable the redundant incremental retry and use a
bounded fallback timeout. These changes eliminate the four ring-limit
inconclusive reports on the profiled order-three case; its remaining roughly
four-second cost is successful candidate traversal rather than failed proof
work. `src/proof/rewrite_proof.ml` is unchanged.

`test/round113_test.ml` verifies memoized cost parity across all four models and
cached replay. `make test-fast`, focused normalization, Round-50, Round-86, and
the complete warning-clean `DUNE_CONFIG__JOBS=1 make test` gates pass; the full
gate required one contention-sensitive retry.

Five suites ran sequentially at eight workers with proof-first replay. All
2,250/2,250 rows establish with zero refutations, unknowns, errors, or audit
timeouts. Validation remained aggregate-only; no individual validation case
was inspected. Smoke retains 62/62 strict reductions, 57/58 eligible exact, and
`0.7797x` in 21.9 seconds.

| Round-113 suite/panel | Established | Exact <= reference | Quality | Wall time |
|---|---:|---:|---:|---:|
| core64 capabilities | 448/448 | 396/448 (88.4%) | 1.1046x | 344.6s suite |
| core64 OSES-inspired | 190/190 | 139/190 (73.2%) | 1.4133x | — |
| core64 regression | 22/22 | 22/22 | 1.0000x | — |
| core32 capabilities | 448/448 | 401/448 (89.5%) | 1.0724x | 282.3s suite |
| core32 OSES-inspired | 190/190 | 154/190 (81.1%) | 1.2635x | — |
| core32 regression | 22/22 | 22/22 | 1.0000x | — |
| core16 capabilities | 448/448 | 403/448 (90.0%) | 1.0527x | 270.6s suite |
| core16 OSES-inspired | 190/190 | 152/190 (80.0%) | 1.2704x | — |
| core16 regression | 22/22 | 22/22 | 1.0000x | — |
| typed64 boundaries | 200/200 | 184/200 (92.0%) | 1.0606x | 122.7s suite |
| typed64 regression | 8/8 | 8/8 | 1.0000x | — |

Aggregate-only validation records are 102/124 at `1.1812x` for core64,
110/125 at `1.1341x` for core32, 97/111 at `1.1157x` for core16, and 42/47 at
`1.0954x` for typed64. Relative to Milestone 109, total exact rises from 546 to
557 at core64, from 551 to 577 at core32, from 550 to 577 at core16, and from
190 to 192 at typed64. The formerly blocked order-three family reaches 13/18
exact at 32 bits and 15/18 at 16 bits. Core16 establishes the first 90%
capabilities result. No individual validation case was inspected.

## Round 114 adversarial polynomial MBA, ring-bridged bitwise MBA, rank-1 bilinear factoring, and low-degree 2-adic reduction

Round 114 adds a width-polymorphic adversarial polynomial MBA benchmark
generator (`scripts/generate_hard_poly_mba.py`, 9 families x 20 cases across
`w64`, `w32`, and `w16` = 540 cases, deterministic 80/20 `dev`/`val` split,
enforcing zero bare ground-truth substrings) covering composed permutation
polynomials over MBA atoms, 2- and 3-variable De Jonquieres triangular
nonlinear maps, expanded buried 2-adic nilpotent ideals, coupled bivariate
bilinear products, bitwise-atom permutations, two-layer nested compositions,
bitwise-split multiplications, and degree-12 two-step Newton/Hensel-lifted
inverses.

To solve these generically without touching `src/proof/rewrite_proof.ml` or
introducing SMT overhead, Round 114 adds three general algebraic normalization
improvements:

- **`ring_bridged_bitwise_linear_candidate`** (`src/greysynth/norm_nonlinear.ml`):
  bridges ring-equivalent (`a == b`) and ring-complement (`b == -a - 1 == ~a`)
  non-constant polynomial operands across bitwise `& | ^ ~` boundaries (also
  expanding ring-embedded `~u -> -u - 1` via `linear_mba_mod2w`, bridging
  complementary constant masks only when a non-constant ring pair also bridges,
  and applying post-linear ring cleanup after expanding `~`), certified solely
  through `ring_mod2w` and `linear_mba_mod2w` with zero SMT. Runs after
  `dag-gf2-masked-xor` and `dag-semilinear-mba` and reuses `!Config.evaluator`.
- **`ring_bilinear_factor_candidate`** (`src/greysynth/norm_nonlinear.ml`):
  factors rank-1 bilinear expressions `c00 + c10*A + c01*B + c11*A*B` over
  `Z/2^w Z` into `(A + p)*(B + q)` (or odd-scaled equivalents) whenever `c11`
  is odd and `c00*c11 == c10*c01 (mod 2^w)`, certified via `ring_mod2w`.
- **Low-degree 2-adic `reduce_modular_polynomial`** (`src/greysynth/norm_poly.ml`):
  sizes Stirling tables to `max_exp + 1` instead of `67 x 67`, skips
  multilinear expressions (`max_exp < 2`), and allows genuine 2-adic falling-
  factorial reductions (`bits = w - v2(k!)`) at any degree >= 2 via zero-SMT
  `poly_mod2w` instead of restricting to degree >= 8.

`test/round114_test.ml` verifies all three passes (positive and negative cases)
at widths 16/32/64 with independent `Rewrite_proof.verify` replay confirming
`proved_compositional` and `direct_proofs = 0`. `DUNE_CONFIG__JOBS=1 make test`
passes warning-clean (`137.7s`). `src/proof/rewrite_proof.ml` is unchanged.

Proof-first 8-worker audits (`full-audit-after-config.json`, 5s budget,
aggregate-only on all `val` splits) establish every row with zero refutations,
unknowns, errors, or audit timeouts:

| Round-114 suite/panel | Established | Exact <= reference | Quality | Wall time |
|---|---:|---:|---:|---:|
| hard_poly_mba w64 (base -> R114) | 180/180 | 136 -> **180/180 (100.0%)** | 1.9915x -> **1.0000x** | 60.0s -> **14.2s** |
| hard_poly_mba w32 (unseen) | 180/180 | **180/180 (100.0%)** | **1.0000x** | **10.8s** |
| hard_poly_mba w16 (unseen) | 180/180 | **180/180 (100.0%)** | **1.0000x** | **11.2s** |
| regression_smoke | 62/62 | 57/62 (62/62 strict) | **0.7797x** | **18.3s** |
| core64 capabilities | 448/448 | **405/448 (90.4%)** | **1.0562x** | 328.5s suite |
| core64 OSES-inspired | 190/190 | **142/190 (74.7%)** | **1.3706x** | — |
| core64 regression | 22/22 | 22/22 (100.0%) | 1.0000x | — |
| core32 capabilities (unseen) | 448/448 | **408/448 (91.1%)** | **1.0284x** | 264.3s suite |
| core32 OSES-inspired (unseen) | 190/190 | 152/190 (80.0%) | 1.2711x | — |
| core32 regression (unseen) | 22/22 | 22/22 (100.0%) | 1.0000x | — |

On `hard_poly_mba`, all three widths reach 134/134 `dev` and 46/46 aggregate
`val` exact (`1.0000x`), with 483/540 cases replaying with zero SMT queries
(`direct_proofs = 0`). On Leeky v2, `core64` crosses 90% capabilities for the
first time (+9 capabilities, +3 OSES, +12 total exact: 557 -> 569/660;
aggregate-only `val` improves from 102/124 at `1.1812x` to 103/124 at
`1.1480x`), and unseen `core32` crosses 91% capabilities (+7 capabilities, +5
total exact: 577 -> 582/660; aggregate-only `val` holds 110/125 while improving
from `1.1341x` to `1.1173x`). On `regression_smoke`, two large OSES cases also
shrink further (`3864 -> 1292` and `151559 -> 149293`). No individual
validation case was inspected.

## Round 115 shift/ARX/radix-limb algebra, zero-multiplier low-zero proofs, and recursive bitwise canonicalization

Round 115 adds a width-polymorphic adversarial Shift / ARX / Radix-Limb MBA
benchmark generator (`scripts/generate_hard_shift_arx_mba.py`, 12 families x 20
cases across `w64`, `w32`, and `w16` = 720 cases, deterministic 80/20
`dev`/`val` split, enforcing zero bare ground-truth substrings and 256-sample
verified) covering ARX xorshift/rotation multiplicative inverses, Feistel shift
rounds, non-half radix-limb products, crossed-radix phase products, high-mask
shift linearity, carry-midpoint MBAs, Hensel-lifted nonlinear XOR T-functions
(2-var and 4-var), and three-factor high-mask nilpotent ideals.

To solve both these adversarial shift/radix/ARX constructions and Leeky v2's
hardest remaining divided-difference, dyadic-quotient, and crossed-radix
families generically — with **zero edits to `src/proof/rewrite_proof.ml`** —
Round 115 introduces five general algebraic and proof-decomposition upgrades:

- **Zero-multiplier, 1-variable abstracted low-zero proofs**
  (`src/greysynth/norm_peepholes.ml`): replaces monolithic 64-bit `bvmul` and
  unabstractable `(value, mask & value)` SMT edges in `low_zero_mask_proof`,
  `nilpotent`, `prove`, `reduced_bilinear`, and `truncated_product` with
  `low_zero_mask_proof_decomposed` and `factor_high_decomposed`. Every SMT edge
  abstracts to a single fresh variable (`inner << k == mask & (2^k * inner)`),
  while `2^k * inner == inner << k`, `And`/`Or`/`Xor` mask closure, XOR-delta
  splitting, and `(2^k * qa) * (2^{w-k} * qb) == 0` discharge through zero-SMT
  `linear_mba_mod2w` and `ring_mod2w`. Also adds `normalize_xor_delta_ring` to
  recover ring-distributed XOR deltas `(-y) + ((-x) + ((x + y) ^ X))`.
- **Arbitrary-split radix-limb product recovery**
  (`src/greysynth/norm_nonlinear.ml`): generalizes `limb_product_candidate_decomposed`
  from hardcoded `width / 2` to arbitrary splits `ka + kb >= width` (including
  non-half `k > w/2` and odd widths) using zero-multiplier decomposed proofs.
- **High-mask ideal cancellation & zero-SMT bitwise mux factoring**
  (`src/greysynth/norm_nonlinear.ml`, `src/greysynth/normalization.ml`): fixes
  `high_mask_ideal_cancel_candidate` to bridge `(rebuilt, value)` rather than
  `(original, value)` across `(~a) - b -> ~(a + b)` inside commuted `Mul`,
  adds O(terms) fast-exit gating (`mask_count >= 2`), multi-term low-zero ideal
  support, `a ^ (~b) -> ~(a ^ b)` canonicalization, and wires
  `dag-high-mask-ideal` inside `dag_bottom_up_simplify`. Adds zero-SMT
  `bitwise_mux_factor_candidate` for `((~s) & (a op p)) | (s & (a op q)) ->
  a op (((~s) & p) | (s & q))` (`op in {Xor, And, Or}`).
- **Recursive bitwise canonicalization & nonlinear `Lsl -> Mul` bridging**
  (`src/greysynth/norm_poly.ml`, `src/greysynth/greysynth.ml`): adds recursive
  `rewrite_bw` (`~(~x)`, `a ^ (~b) -> ~(a ^ b)`, `(~a) ^ (~b) -> a ^ b`,
  `(~a) - b -> ~(a + b)`, `(~a) + b -> ~(a - b)`, commuted `+`/`*`/`&`/`|`/`^`)
  and `Lsl -> (2^s) * x` bridging inside `deep_opaque_ring_polynomial_candidate`,
  adds nonlinear-only (`has_nonlinear_mul x`) `Lsl -> (2^s) * x` bridging to
  `ring_not_bridge_candidate`, lowers `final-opaque-ring-polynomial` from 512
  to 32, adds `final-ring-mod2w` after `final-high-mask-ideal`, and guards
  `early-root-opaque-ring-polynomial` against DAG-expanding early rewrites
  (`dag_size_bounded candidate <= dag_size_bounded !best`).
- **Fast dev test target & Round 115 regression tests**
  (`Makefile`, `test/dune`, `test/round115_test.ml`): adds `make test-fast` and
  `test/round115_test.ml` testing all five passes across widths 16/32/64 with
  independent `Rewrite_proof.verify` replay (`proved_compositional`, zero SMT
  where applicable). Full `DUNE_CONFIG__JOBS=1 make test` passes warning-clean
  (`117s`). `src/proof/rewrite_proof.ml` is unchanged.

Proof-first 8-worker audits (`full-audit-after-config.json`, 5s budget,
aggregate-only on all `val` splits) establish every row with **zero
refutations, zero unknowns, zero errors, and zero audit timeouts**:

| Round-115 suite/panel | Established | Exact <= reference | Quality | Wall time |
|---|---:|---:|---:|---:|
| hard_shift_arx_mba w64 | 240/240 | **238/240 (99.2%)** | **1.0298x** | 143s |
| hard_shift_arx_mba w32 (unseen) | 240/240 | **240/240 (100.0%)** | **1.0000x** | 33s |
| hard_shift_arx_mba w16 (unseen) | 240/240 | **239/240 (99.6%)** | **1.0149x** | 31s |
| hard_poly_mba w64 | 180/180 | **180/180 (100.0%)** | **1.0000x** | 15s |
| regression_smoke | 62/62 | 57/58 (62/62 strict) | **0.7797x** | 19s |
| core64 capabilities | 448/448 | **405/448 (90.4%)** | **1.0507x** | 322s suite |
| core64 OSES-inspired | 190/190 | **155/190 (81.6%)** | **1.1737x** | — |
| core64 regression | 22/22 | 22/22 (100.0%) | 1.0000x | — |
| core32 capabilities (unseen) | 448/448 | 405/448 (90.4%) | 1.0562x | 271s suite |
| core32 OSES-inspired (unseen) | 190/190 | **159/190 (83.7%)** | **1.1771x** | — |
| core32 regression (unseen) | 22/22 | 22/22 (100.0%) | 1.0000x | — |

On `hard_shift_arx_mba` across all 720 cases (3 widths), GreySynth achieves
**717/720 (99.6%)** exact overall and **165/165 (100.0%, `1.0000x`)** on
aggregate-only `val` splits (`55/55` at each of `w64`, `w32`, and `w16`), with
`radix-nonhalf-limb-product` jumping from `5/20 (25.0%, 4.304x)` to `20/20
(100.0%, 1.0000x)` at `w64`, `radix-crossed-phase-product` jumping from `18/20
(1.298x)` to `20/20 (100.0%, 1.0000x)` (and proof replay dropping from timeout
to `<= 3.47s` max across all 240 cases), and `arx-tfunc-hensel-xor-inverse`
reaching `20/20 (100.0%, 1.0000x)` at all three widths. On Leeky v2 `core64`,
OSES jumps by **+13 exact hits** (`142 -> 155/190`, `74.7% -> 81.6%`, geomean
`1.3706x -> 1.1737x`, driven by `oses-dyadic-quotient-products` jumping from
`23/39` to `37/39` [`94.9%`, `1.072x`] and `correlated-divided-difference`
improving `3/8 -> 4/8` [`16.87x -> 11.413x`]), `crossed-radix-phase-products`
improves `8/18 -> 9/18` (`7.81x -> 6.179x`), total `core64` rises from
`569 -> 582/660` (`88.2%`), and aggregate-only `val` improves from `103/124`
at `1.1480x` to **105/124 (84.7%) at `1.0790x`**. On unseen Leeky v2 `core32`,
OSES rises `+7` (`152 -> 159/190`, `83.7%`, `1.2711x -> 1.1771x`), total rises
`582 -> 586/660` (`88.8%`), and aggregate-only `val` improves from `110/125`
at `1.1173x` to **112/125 (89.6%) at `1.0750x`** (while capabilities varies
slightly from 408 to 405). No individual validation case was inspected.
