# A concrete aggregate bridge using one radius coloring

## Status

`W08AggregateBudget.lean` is **kernel checked in hosted pass fourteen**, including all fifteen expected allowed-dependency reports. The accepted source has 909 lines, 47,480 bytes, SHA-256 `0360f2823b61e93974fec7dae789ee14d2e24372237e1710c2a20508de193a88`. The preceding source had failed seven filter-membership proof obligations; the bounded transport repair is now accepted without changing any public mathematical or guard specification. This establishes the stated necessary aggregate conditions for a hypothetical no-rainbow configuration, including the same-coloring weighted excess and dense-pair bounds. No catalogue verdict or completed Erdős problem is claimed.

The sixth hosted preflight rejected the earlier source because a block-comment line began with the word `axiom`, triggering its conservative declaration-pattern check. That line now begins `allowed-axiom`; the proof bodies and statements are unchanged. This was a preflight rejection, not a Lean compiler result.

The module connects the previously conditional numeric budgets to concrete counts in an actual finite point set. It selects **one radius coloring** and retains that same function in the shadow count, collision count, chord deficit, excess sum, structural four-set counts, and dense-pair count. It also proves that the color-based fan incidence is exactly the independently defined geometric fan incidence.

The main result assumes exactly:

- `X.card = 37`;
- the original `EuclideanGeometry.InGeneralPosition (X : Set ℝ²)`;
- no `Y ⊆ X` with `Y.card = 5` and the original `Erdos827.HasDistinctCircumradii Y`.

It has no one-dense-radius hypothesis, no arbitrary supplied collision budgets, and no substitute geometric predicate. The conclusion is a necessary condition for a hypothetical no-rainbow configuration, not a proof that such a configuration exists or a contradiction completing the root problem.

## Concrete counts

The generic part accepts any coloring `c : Finset α → ℝ` with the original fixed-edge cap and an explicit four-face completion property. The geometric theorem obtains both properties from the already established geometry bridge.

| Name | Exact meaning |
|---|---|
| `BadFoursets X c` | Four-subsets `Q` of `X` on whose three-element faces `c` is not injective |
| `CleanFive X c` | Five-subsets of `X` containing no member of `BadFoursets X c` |
| `d = BadCount X c` | Cardinality of the bad-four-set family |
| `E` | Cardinality of `CleanFive X c` |
| `A = AdjCount X c` | Ordered pairs of distinct equally colored triangles of `X` whose intersection has cardinality two |
| `d22 = TwoTwoCount X c` | Four-subsets whose four face colors form two classes of size two |
| `d4 = AllEqualCount X c` | Four-subsets whose four face colors are all equal |
| `δ = ChordDeficit X c` | Sum, over two-subsets `B` of `X`, of `34 - C_B`, where `C_B` is the ordered equal-color pair count among triangles containing `B` |
| `EX = W08DensePairs.Excess X c` | The literal original double sum over apexes and incident triangles of the same-color class size minus 12 |
| `Icolor = ColorFanIncidence X c` | Sum over apexes of external four-sets supporting a four-cycle of triangles with one common color |
| `I = GeometricFanIncidence X` | The same incidence count using the actual common circumradius predicate |

Every subtraction is natural-number truncated subtraction, as in the original source. In particular the deficit and excess are nonnegative.

The `EX` formula is

```lean
∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
  ((((X.powersetCard 3).filter (a ∈ ·)).filter
    (fun U => c U = c T)).card - 12)
```

For a fixed apex-radius pair with `m` triangles, its contribution is `m * (m - 12)`. The finite dense-pair count supplied by `W08DensePairs` counts each distinct pair `(apex, radius)` once when its class has at least 13 triangles. It can count more than one radius at the same apex. Consequently the final lower bound is on dense pairs, not on distinct dense vertices.

## Primitive budgets now derived from concrete families

The generic theorem `coloring_budgets` proves all five inequalities or identities simultaneously:

```text
389277 ≤ E + 25d
A + δ ≤ 22644
A = 2d + 2d22 + 10d4
2E + 4A ≤ 279720 + EX + 12d4
2E + 6A ≤ 303030 + EX + 24d4 + 4Icolor.
```

The fourth is the refined factor-12 budget; the fifth is the fan-refined budget. The rich-four-set family in the old source is replaced by exactly `d4`, using the proved four-face closure and the exact shared-edge-pair aggregation identity. This is an equality of families, not an unproved comparison of their sizes.

### One common family of clean-five-set witnesses

The core proof adapts the clean-five-set construction and summation argument in the pinned `OMA.DenseMany.rainbow_refined` theorem. A clean five-set has some pair of equal-colored triangles because the coloring has no rainbow five-set. Those triangles cannot share two vertices: their four-element union would be a bad four-set inside the supposedly clean five-set. They therefore meet in exactly one vertex and their union is the five-set.

The proof chooses these two triangles once for each clean five-set and assigns the five-set to their unique common vertex. This common choice is used for both the ordinary refined local bound and the stronger fan local bound. It is not re-chosen between budgets.

The original sum identities and estimates give:

- the assigned clean-five-set counts sum to `E`;
- the summed local adjacency count is at least `2A`;
- the local same-color-pair sum is at most `256410 + EX`;
- the total triangle-component correction is at most `12d4`, using `W08RecoveryTriBound12.tri_bound12` and the exact rich-family identification.

The ordinary local bound has constant 630 per vertex. Summing over 37 vertices yields `256410 + 37*630 = 279720`, producing the fourth budget. The fan local bound has constant 1260 and twice the triangle correction, giving `256410 + 37*1260 = 303030` and `24d4`, plus the full `4Icolor` term.

The shadow budget and the partition of all `Nat.choose 37 5 = 435897` five-sets supply the first budget. `W08CountSupport` supplies the unchanged ordered chord-deficit bound. `W08PairAggregation` supplies the collision identity.

## Exact connection to original geometry

The geometric wrapper obtains `c`, its realization equivalence, the fixed-edge cap, and four-face completion from one call to `W08GeometryBridge.radius_coloring_threeClosed`. Its exact realization property is

```lean
∀ T ⊆ X, T.card = 3 → ∀ r,
  c T = r ↔ Erdos827.OnCircleOfRadius T r
```

If a five-set were injectively colored, this equivalence would make its actual circumradii distinct. The original no-geometric-rainbow hypothesis therefore gives the precise no-color-rainbow premise needed by the generic counting proof.

For the fan conversion, `color_fan_iff_geometric` retains both `a ∈ X` and `Q ∈ (X.erase a).powersetCard 4`. Before applying the realization equivalence, it proves the four fan labels pairwise distinct, the apex distinct from every label, and each fan triangle a three-element subset of `X`. It then converts each of the four color equations into the corresponding actual circle predicate, in both directions. Finset extensionality transports this equivalence into the exact equality

```text
ColorFanIncidence X c = GeometricFanIncidence X.
```

The incidence count counts each `(a,Q)` once, irrespective of how many radius or labeling witnesses satisfy the predicate. Nothing in this conversion counts witness multiplicities.

Applying `W08FanMultiplicity.fan_incidence_le_33_twoTwo` to the same chosen coloring gives `I ≤ 33d22`. The fan-refined primitive budget is rewritten using the exact incidence equality before the numeric consequences are applied.

## Quantitative consequences

The concrete primitive budgets imply

```text
23310 + 21δ + 50d22 + 238d4 ≤ EX
45288 + 19δ + 226d4 ≤ EX + 82d22.
```

The module explicitly imports and uses `W08EnhancedBudget.excess_ge_31660`, so the next consequence is

```text
31660 ≤ EX.
```

`W08DensePairs.excess_le_densePairCount` supplies `EX ≤ 864*N` for the same coloring and the actual finite dense-pair count `N`. The imported arithmetic consequence then proves

```text
37 ≤ N.
```

The final public corollary removes the coloring from the excess conclusion entirely. It uses `W08DensePairs.excess_eq_geometric` and states `31660` as a lower bound for the original geometric double sum, whose inner predicate is

```lean
a ∈ U ∧ ∃ r : ℝ,
  Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius U r
```

The stronger `32190`/38-dense-pair route through the existing hyperbola incidence disjunction is deliberately outside this module's imports and statements. Its support module can be composed with the concrete budgets after this core receives actual compiler evidence. The already known one-dense argument is not re-proved or claimed here.

## Source and import provenance

All project source is exclusively from `tharunekam/open-math-agents`. The direct imports are exactly:

```lean
import W08CountSupport
import W08DensePairs
import W08TriBound12
import W08FanMultiplicity
import W08EnhancedBudget
```

The project reductions required transitively are the original root `R1`, geometry `R1.H3.R1`, and refined-count `R1.H3.R3`, all at commit `9022c04362ddea54f83818720ab39cf3251986c7`.

| Pinned source | Git blob | Role |
|---|---|---|
| `reductions/Erdos827.erdos_827.variants.n_five_le.R1.lean` | `b148a6f5eda651dda96e6687c9f37e4ff36b2f66` | Original root reduction and genuine geometry predicates |
| `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean` | `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f` | Actual radius coloring and geometric completion |
| `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean` | `c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3` | Original shadow, local refined, and dense-excess estimates; source of the adapted aggregate construction |
| `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H1.lean` | `539af7db7a44feb966eea5d1717522efa1acd6d1` | Generic fan local bound extracted by CountSupport |
| `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.lean` | `98306d185dc797a0fac07be916e03aae12e897a7` | Chord-deficit estimate extracted by CountSupport |
| `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H2.lean` | `9cf22fba4fa993d5aef5db05692f061aa59cfe4e` | Elementary private four-distinct-label proof retained for fan conversion |

Primary source links: [refined-count reduction](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean), [geometry reduction](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean), [generic fan proof source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H1.lean), and [deficit reduction](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.lean).

The original refined source credits `@bnb9001`, with shadow and link counting by Marcus Buffett (#4926) and `@lettucrisp` (#25886), and fixed-chord geometry by `@ivillar` (#4882) and `@Genbox` (#1550). These credits are preserved in the source header.

No whole H1/H2/H3 proof module, `OMA.solution`, catalogue target proof, new axiom, or one-dense specialization is imported by this module. Its local helper imports are separately audited research artifacts in the same recovery directory, each subject to the hosted checks. Runtime package and source-tree validation remain the hosted setup's responsibility.

## Guards and validation boundary

The original stage has nine root-qualified axiom report requests:

1. `W08AggregateBudget.coloring_budgets`
2. `W08AggregateBudget.color_fan_iff_geometric`
3. `W08AggregateBudget.color_fan_incidence_eq_geometric`
4. `W08AggregateBudget.geometric_budgets`
5. `W08AggregateBudget.geometric_excess_ge_31660`
6. `W08AggregateBudgetGuards.primitive_budget_explicit`
7. `W08AggregateBudgetGuards.fan_equivalence_explicit`
8. `W08AggregateBudgetGuards.same_coloring_thresholds_explicit`
9. `W08AggregateBudgetGuards.geometric_excess_explicit`

The primitive guard independently expands every counted family. Local `let` expressions name those full literal definitions to keep the five inequalities readable; they do not refer to the candidate's count abbreviations. The fan guard expands both cycle predicates. The shared-color guard independently expands the excess and dense-pair count while retaining the same `c` in the actual realization and fixed-edge-cap hypotheses. The final guard uses only the original geometric predicates in its conclusion.

Filter cardinalities, including the nested TwoTwo class filter, are transported extensionally where their synthesized predicate decisions may differ. The core counting proof and the primitive/shared-color expanded guards retain the original scoped Classical environment, avoiding separate local overrides when constructing counted families. An independent read-only review found no mathematical, count-specification, geometric-hypothesis, or interface mismatch; two flagged elaboration risks involving local Classical overrides were addressed before freezing. Source checks found no admissions, new axioms, unsafe declarations, unmatched delimiters, or trailing whitespace. These are source-level checks, not a substitute for elaboration or the allowed-axiom gate. Imported placeholders that are unused by a declaration are distinguished from actual dependencies by the resulting axiom report.

## Appended stronger hyperbola stage

The source now also imports `W08HyperbolaSupport`. This module must be checked before Aggregate in the exact dependency request. The appended stage depends on these separately frozen additions:

| Dependency | SHA-256 | Used declarations |
|---|---|---|
| `W08HyperbolaSupport.lean` | `922561bfbc9008bf20fbdc7ead0b1591ddefe3ac8419338335d5a567f22fda50` | `OMA.FanHyperbola.cycP`, `OMA.FanHyperbola.main_ineq_29_7` |
| `W08EnhancedBudget.lean` | `a66840657ec554ab05daf541fd2affc445781f42b5f41695d5bb959ab9c0f2e4` | `W08EnhancedBudget.hyperbola_budget_weighted`, `W08EnhancedBudget.hyperbola_dense_count_ge_38` |

The Hyperbola support source is a faithful extraction of the relevant geometric namespace from the same fork's pinned H3 proof, followed by the separately reviewed finite-overlap strengthening. The original proof is at `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean`, Git blob `038270f2f0f784441c5e29905911ccc56f85c6d0`, at project commit `9022c04362ddea54f83818720ab39cf3251986c7`. The stronger 29/7 theorem is a new recovery addition; it is not attributed to the original pinned theorem, which has coefficients 31/9. No whole H3 proof or `OMA.solution` is imported. [Pinned H3 source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean).

The new `GeometricFanSupport X` is the cardinality of four-subsets `Q` admitting at least one `a ∈ X` outside `Q` with the actual geometric `FanCycle a Q`. Each four-set is counted once. This is distinct from `GeometricFanIncidence X`, which counts every qualifying pair `(a,Q)` once. Neither count counts labeling or radius witnesses.

`geometric_hyperbola_disjunction` proves

```text
I ≤ 29P  OR  I ≤ 33 min(P,153) + 7(P−153).
```

Its transfer from `OMA.FanHyperbola.cycP` to `W08FanMultiplicity.FanCycle` uses explicit decision-instance predicate transport for both incidence and support. It does not assume that separately elaborated filters have the same synthesized decision procedure.

`geometric_strong_budgets` destructures the existing `geometric_budgets` witness and retains exactly that coloring `c`. The original realization equivalence and fixed-edge cap are returned alongside the new conclusions. It uses `fan_support_le_twoTwo` to obtain `P ≤ d22` for that same `c`. The existing shadow, cap, collision identity, and fan-refined budget imply the raw fan inequality

```text
45288 + 19δ + 50d22 + 226d4 ≤ EX + 4I.
```

For example, twice the shadow inequality and the collision identity eliminate `E` and `d`; the upper bound `A + δ ≤ 22644` then yields the displayed constant. The proof performs this natural-number linear deduction with `omega`, retaining all original inequalities.

Combining this raw fan budget, the already derived base bound, the support inequality, and the 29/7 disjunction through the two frozen arithmetic declarations yields

```text
32742 + 19δ + 226d4 ≤ EX
38 ≤ DensePairCount X c.
```

The dense-pair deduction uses the actual `EX ≤ 864*N` theorem from `W08DensePairs` for the same supplied `c` and fixed-edge cap. It does not assume a decomposition supplied by a scalar model, and it asserts at least 38 dense apex-radius pairs, not 38 distinct apexes. All subtractions in the hypotheses and counts remain natural-number truncated subtraction.

`geometric_excess_ge_32742` removes the color from the excess conclusion using `W08DensePairs.excess_eq_geometric` and the retained realization property. Its displayed sum uses only the original `Erdos827.OnCircleOfRadius` predicate. It assumes the original general position and no-geometric-rainbow conditions, with no one-dense hypothesis or common-conic premise.

The appended stage requests these six additional root-qualified reports, bringing the module total to fifteen:

10. `W08AggregateBudget.geometric_hyperbola_disjunction`
11. `W08AggregateBudget.geometric_strong_budgets`
12. `W08AggregateBudget.geometric_excess_ge_32742`
13. `W08AggregateBudgetGuards.hyperbola_disjunction_explicit`
14. `W08AggregateBudgetGuards.same_coloring_strong_explicit`
15. `W08AggregateBudgetGuards.geometric_excess_32742_explicit`

The new disjunction guard independently expands all circle predicates and both geometric counts. The shared-color guard independently expands chord deficit, the all-equal four-set family, excess, and dense-pair count; it retains the exact geometric realization and cap for the single witness. Nested dense-class filters are transported explicitly. The final guard independently spells out the original-predicate excess sum. Source-level preservation was checked against the complete earlier source: apart from adding the import and inserting the new appendix before trailing blank lines, all earlier declarations and reports are byte-for-byte unchanged.

These additions were initially uncompiled and were subsequently accepted with the full module in pass fourteen, recorded below. They strengthen necessary conditions for a hypothetical no-rainbow configuration; they do not prove the catalogue target. The separate derivation in `W08ConicBranch-notes.md` addresses a common rectangular-conic case; its finite/algebraic pieces have separate checks, while the actual geometric integration remains outside this module. That conic argument is not used as a premise or imported theorem anywhere in Aggregate.

## Actual pass-twelve diagnostic and bounded repair

[Hosted run `46369737738`](https://github.com/tharunekam/open-math-agents/actions/runs/46369737738), at review commit `1a3abc504923c4884e9f8394c4ff32aa4b06c863`, checked source SHA-256 `9cf54bdae860d7ded5a6a98726823549916ac452ec411201c809d567fe9cbd4c`. All eleven prerequisite modules were accepted, including the exact FanMultiplicity repair, so Aggregate was actually invoked for the first time. The verified Aggregate log SHA-256 is `a9dbdf04aea9b5d85902e2eb442f68c4bd533e7096904aba5ee43885a27a1ad9`.

The seven unsolved goals occur at prior source lines 252, 491, 534, 688, 699, 793, and 807. Every one is a retained filter-decision boundary: the bad-four-set count; the all-equal count expansion; the color-fan count expansion; the incidence and support equalities between `cycP` and `FanCycle`; and the two corresponding fully expanded geometric-count equalities. The predicates shown in the goals agree mathematically, but ordinary `mem_filter` simplification did not eliminate their independently elaborated decision instances.

The repair adds a private `filter_transport` lemma with both `DecidablePred` arguments explicit and proves it using fully explicit `Finset.filter_congr`. Each of those seven filter equalities now applies this lemma before unfolding its predicate. The carrier equality and pointwise predicate equivalence are reflexive; in the bad-count case the original local family equation `hD` first identifies the carrier filter. This is the same pattern accepted in the FanMultiplicity, GeometryBridge, and PairAggregation repairs.

No sum domain, predicate, coefficient, natural subtraction, counted multiplicity, or geometric assumption changes. In particular, the actual single-color witness, the primitive inequalities, the 29/7 disjunction, the weighted 32,742 bound, and the at-least-38 conclusion have exactly the same public statements. All fifteen report commands are unchanged. The earlier independent color/geometric fan equivalence declarations reported only allowed axioms in the failed run; declarations depending on the seven failed proofs reported the recovery axiom and were correctly rejected as a whole file.

The Hyperbola dependency table above now records the actually accepted guard-repaired source `922561bf...`; the original strong append had first been paired with the earlier `2d0f077d...` source. Its mathematical 29/7 interface is unchanged. Acceptance of that dependency is distinct from acceptance of Aggregate. The revised Aggregate subsequently passed its exact-byte invocation and all fifteen allowed-axiom reports in pass fourteen, as recorded below.

## Actual pass-fourteen success

[Hosted run `46372247336`](https://github.com/tharunekam/open-math-agents/actions/runs/46372247336), at review commit `5c2b236795c94bc74baff11b1ba4efcecc44a7cd`, compiled source SHA-256 `0360f2823b61e93974fec7dae789ee14d2e24372237e1710c2a20508de193a88` with exit code 0 in 5.534 seconds. The exact check record reports `source_unchanged: true` and `status: kernel_checked`. The frozen local source matches the artifact's source bytes exactly. No successful Lean source was changed by this notes update.

All fifteen requested mathematical declarations and independent guards report only `propext`, `Classical.choice`, and `Quot.sound`. The verified Aggregate log SHA-256 is `79ea352663adb8200b6f9dbb414bfd3c42d49135763e4b9a5da588e0bac13081`; the produced `W08AggregateBudget.olean` SHA-256 is `01738579cad7f5df6472e1026c98d17f7d9f3d31679da8a8544ab77656e487ea`. Both were recomputed locally and match `checks.json`.

The coordinator independently reconciled the complete twelve-module profile: 104 requested reports, six original dependency probes, all three pinned reduction-source blobs, and the exact prepared/request/run/environment bindings with fresh source/log/compiled-output hashes. Artifact `15355053725` has verified ZIP SHA-256 `d7cc98b6928371c4ae69b2edd912607dca16511f6b8ad03807551ea76e9b4d6c` and size 6,943,581 bytes. The final result is `kernel_checked` and explicitly retains `catalog_obligation_closed: false`.

The accepted conclusions retain the actual 37-point general-position and no-geometric-rainbow hypotheses. They use one actual radius coloring throughout, identify the color fan count with its original geometric predicate, and derive `32742 + 19δ + 226d4 ≤ EX` and at least 38 dense apex-radius pairs. They do not identify 38 distinct apexes, prove a full fan cover, normalize all points to one conic, or discharge the separate two-dense-radius catalogue core.
