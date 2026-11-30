# W08 existing hyperbola incidence support

## Status

**Kernel checked in hosted pass 10.** `W08HyperbolaSupport.lean` retains the
existing geometric incidence theorem and adds a sharper overlap lemma and a
stronger incidence disjunction. All five requested reports, including both
expanded guards and the new 29/7 theorem, passed for the exact repaired source.
No catalogue solution is claimed.

Checked and frozen Lean SHA256:
`922561bfbc9008bf20fbdc7ead0b1591ddefe3ac8419338335d5a567f22fda50`.

The module is 1,195 lines and 58,649 bytes. Its sole direct project import is
`OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1`.
It imports no local W08 module. CountSupport, worker branches, target leases,
catalogue requests, and fleet control files are unchanged.

## Exact provenance

All project source is from **tharunekam/open-math-agents**, pinned at
`9022c04362ddea54f83818720ab39cf3251986c7`.

The preserved proof is
`proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean`,
Git blob `038270f2f0f784441c5e29905911ccc56f85c6d0`.

[Exact pinned H3 source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean).

Original lines 27–886 are retained verbatim: the entire 860-line namespace
`OMA.FanHyperbola`, including `main_ineq` and the namespace closing command.
The marked block was compared directly with the fetched pinned source and is
identical. Its definitions, intermediate results, proof terms, tactics, and
theorem signatures are unchanged.

Credit: **@bnb9001**. The original source credits `chord_sum` and
`reflected_dist` to the R1.H3.R1 reduction, and the distinct-point,
distinct-center, and center-bookkeeping arguments to the H2 step.

The replacement import is
`reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean`,
Git blob `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`, at the same commit.

[Exact pinned geometry dependency](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean).

The deep original reduction import and terminal `OMA.solution` are omitted.
The preserved mathematical block refers to its own namespace, the original
geometric predicates, and Mathlib. It needs no R3 counting module or complete
H1/H2 proof import.

## Exact interface and counts

The principal exported result remains
`_root_.OMA.FanHyperbola.main_ineq`. Its only hypotheses are a finite set
`X` of points in the original Euclidean plane, `X.card = 37`, and
`EuclideanGeometry.InGeneralPosition (X : Set ℝ²)`.

The original `_root_.OMA.FanHyperbola.cycP` predicate and
`_root_.OMA.FanHyperbola.swap_sum` remain available.

The theorem uses exactly these two natural-number counts:

- `I` sums, over `a ∈ X`, the number of four-subsets `Q` of `X.erase a`
  satisfying `cycP a Q`.
- `P` counts four-subsets `Q` of `X` for which some `a ∈ X` satisfies
  `a ∉ Q ∧ cycP a Q`.

The predicate `cycP a Q` asserts that `Q = {b₁,b₂,b₃,b₄}` for a cyclic
labeling and one real radius works for all four triangles
`{a,b₁,b₂}`, `{a,b₂,b₃}`, `{a,b₃,b₄}`, and `{a,b₄,b₁}`.
The surrounding four-subset and erase/support conditions guarantee four
distinct labels and an external apex. Counts enumerate incidences or
supported four-sets, not labelings, radii, centers, or other witnesses.

The exact conclusion is:

```lean
I ≤ 31 * P ∨ I ≤ 33 * min P 153 + 9 * (P - 153)
```

Subtraction is in `Nat`. The second branch preserves the source's
`P - 153` expression. No coloring, absence of a rainbow five-set,
one-dense assumption, deficit bound, or numerical budget is an additional
premise.

## Meaning of the existing proof

The preserved source places every apex of a fan four-set on an associated
rectangular hyperbola. Conic uniqueness and general position constrain
four-sets with many apexes to share a center. At most 153 supported four-sets
can share that center, since they arise by choosing two of at most 18 disjoint
point pairs with the same midpoint.

Either each supported four-set has at most 31 apexes, or at most 153 of them
use the 33-apex cap while the others have at most nine. The original
`swap_sum` transfers this bound to the apex/four-set incidence count.

This explains the preserved source. The exact extraction and the later
strengthening have now passed the compiler as recorded below.

## Proposed sharper overlap and 29/7 disjunction

The original 860-line block and its `main_ineq` API remain unchanged.
The expanded guard retains its exact statement; its decision transport was
repaired after the actual pass 9 diagnostics recorded below. A separate
appended namespace adds:

- `OMA.FanHyperbola.key_of_apex_sum`
- `OMA.FanHyperbola.main_ineq_29_7`

Let `A` and `A₀` be the apex sets of supported four-sets `Q` and `Q₀`.
The original `key` assumed `A₀.card ≥ 32` and `A.card ≥ 10`. Those assumptions
were used only to produce five points common to the two associated conics.
The new lemma replaces them with the single, weaker premise
`38 ≤ A.card + A₀.card`, preserving all other hypotheses.

The finite-set calculation is explicit. `A₀` is disjoint from `Q₀`, so
`(A₀ ∪ Q₀).card = A₀.card + 4`. Also
`A ∪ (A₀ ∪ Q₀) ⊆ X`, where `X.card = 37`. Hence

```text
|(A ∩ (A₀ ∪ Q₀))| ≥ |A| + |A₀| + 4 - 37 ≥ 5.
```

The proof then uses the original five-point conic uniqueness and equal-center
arguments without changes. The new lemma's proof is copied from the original
`key`; its only mathematical changes are the numerical premise and the
explicit combined bound inside `cT`. Original credits therefore apply to the
retained conic proof, while the sum-38 premise is the new refinement.

The new global theorem uses exactly the same geometric `I` and `P` and exactly
the original `X.card = 37` and general-position hypotheses. It concludes:

```lean
I ≤ 29 * P ∨ I ≤ 33 * min P 153 + 7 * (P - 153)
```

Its proof follows the original `main_ineq` summation. If every supported
four-set has at most 29 apexes, the first alternative follows. Otherwise
choose one with at least 30 apexes. Any supported four-set with at least eight
apexes has combined apex count at least 38 with it, so the new key forces the
same center. Four-sets with another center consequently have at most seven
apexes. The unchanged `centre_count` bound of 153 and unchanged per-four-set
cap of 33 give the second alternative.

The source delta in this summation is the caller split at 30, the cutoff at
eight, the 29/7 coefficients, and the call to `key_of_apex_sum`. No new
geometric assumption, coloring hypothesis, or one-dense restriction is added.
The original weaker theorem is preserved rather than replaced.

## Guard and validation

`W08HyperbolaSupportGuards.main_ineq_explicit` independently expands the
geometric predicate in both counts. Its two local lets merely name the full
written expressions for `I` and `P`; they add no hypotheses. The proof
derives separate count equalities using `sum_congr`,
`congrArg Finset.card`, and a private `filter_transport` whose two
`DecidablePred` terms are explicit ordinary arguments. The helper captures
both existing decisions before comparing predicates, then applies the pinned
`Finset.filter_congr`. The pointwise logical equivalence unfolds `cycP`
definitionally. This is the same mechanism that passed PairAggregation in
pass 9.

The original guard statement is retained. The additional
`W08HyperbolaSupportGuards.main_ineq_29_7_explicit` independently spells out
the same two counts with the new 29/7 conclusion, using the same explicit
incidence and support transports. Five actual report commands are included:

```lean
#print axioms _root_.OMA.FanHyperbola.main_ineq
#print axioms _root_.W08HyperbolaSupportGuards.main_ineq_explicit
#print axioms _root_.OMA.FanHyperbola.key_of_apex_sum
#print axioms _root_.OMA.FanHyperbola.main_ineq_29_7
#print axioms _root_.W08HyperbolaSupportGuards.main_ineq_29_7_explicit
```

Text checks confirmed the exact preserved block, sole import, five report
commands, and absence of proof placeholders, unsafe declarations, evaluation
commands, and canonical solution declarations. These source checks do not
replace Lean elaboration or kernel checking. The hosted pass must compile the
exact file, produce its `.olean`, retain its source hash, and validate all five
actual reports. The original extraction had SHA256
`8b122b01cf6f3a8b5ff99bc581e53d21179348fb2a23b8c6a6c6f26c6f181dca`;
the already-published pass 7 and immediate PairAggregation-repair pass 8 remain
pinned to that older source. Their results cannot validate the new strengthening.

## Aggregate integration boundary

The theorem's `cycP` is the same geometric predicate as
`W08FanMultiplicity.FanCycle`. The aggregate owner should transport both
incidence and support counts by explicit filter extensionality before applying
`fan_support_le_twoTwo`, which provides `P ≤ d22` for the chosen radius
coloring.

The aggregate budgets still need to be connected to one actual geometric
configuration. This module alone does not prove `EX ≥ 32190`, a lower bound
of 38 dense vertex-radius pairs, or the original catalogue statement. Those
require the actual aggregate budgets, support bound, dense-excess
interpretation, subsequent arithmetic, and successful compiler evidence for
the complete dependency graph.


## Actual pass 9 diagnostics and targeted guard repair

The hosted run [46364471596](https://github.com/tharunekam/open-math-agents/actions/runs/46364471596)
at project commit `90f0e4dcb6653d73914ed422e2546dd99a11acca` checked the
strengthened source SHA256
`2d0f077d9d67ec081b774fdfeb837c5e3ea16f5a539191a9964413befa89d2f8`.
The actual reports for the original `main_ineq`, new `key_of_apex_sum`, and
new `main_ineq_29_7` all contained only `propext`, `Classical.choice`, and
`Quot.sound`. Thus the compiler reached and accepted the strengthened
mathematical declarations. The complete module was rejected because its two
expanded guards still had unresolved filter-membership goals; this is not
reported as an accepted module or dependency output.

The full log identified exactly four failed transports: the incidence and
support count in each expanded guard. Each failed goal retained an opaque
filter decision after the old predicate-unfolding simplification. The repair
replaces only those four proof fragments with the explicit ordinary-decision
helper that already passed in PairAggregation. Both guard statement headers,
all original mathematical bytes, and every strengthened proof remain
unchanged. The new helper and repaired guards subsequently passed the actual
pass 10 retry recorded below.

The diagnostic artifact archive has SHA256
`ecc9c7e39a1e6f8dcc6ec3c3d923bf088bf95a62e0bf2bedf06eddf5f556695b`.

## Verified hosted pass 10 evidence

The repaired module passed in [run 46367722865](https://github.com/tharunekam/open-math-agents/actions/runs/46367722865),
project commit `6e80bb367f785c434fd82397cdaf9049ecad1427`.

| Evidence | Exact value |
| --- | --- |
| Source SHA256 | `922561bfbc9008bf20fbdc7ead0b1591ddefe3ac8419338335d5a567f22fda50` |
| Output `.olean` SHA256 | `b62a67725386422d18a47e2f2cf67e7ae54782da94930a7ad82c871c9f17470a` |
| Compiler log SHA256 | `5e798b7698489d097f5cfb8d3febed2b3dea33ae1d066f1ac525912ebbe29460` |
| Compiler exit / time | `0` / `17.485` seconds |
| Accepted reports | `5` |
| Module status | `kernel_checked` |
| Artifact archive SHA256 | `061eec16d3bdd54700cbb64e15b2ea0e467a0a6b7d3f6a262de14d3f68aca642` |

The actual check record, full compiler log, source bytes, and compiled output
were independently read and hashed from the extracted artifact. Every
requested report contains only `propext`, `Classical.choice`, and `Quot.sound`.
The source was unchanged during compilation, no timeout occurred, and the
log contains no error or warning. The successful Lean bytes remain frozen.
The overall run still rejected other modules, so this record certifies this
exact module and its tested dependencies, not all later consumers or the
catalogue conjecture.
