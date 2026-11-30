# W08 geometric closure and aggregation bridge

Date: 2026-11-30 UTC. Status: **kernel checked in hosted pass ten**, including all eight required axiom reports. The exact repaired source was accepted; the overall batch remained incomplete because the separate FanMultiplicity guard failed. Current source: 258 lines, 12,183 bytes, SHA-256 `c70ad883f69b33aca1a780fd5b3972fc2f6094c6f02fe2ecd5fdf9e79fa1cec0`. The bridge is a complementary helper; it does not prove a catalogue target or the existence of a five-point rainbow subset.

## What the implementation establishes

`W08GeometryBridge.lean` uses the existing geometric radius coloring and completion theorem. It does not introduce a substitute circle predicate, assume a new completion axiom, or require closure as an additional geometric hypothesis.

The source has three mathematical declarations:

1. `threeClosed_of_radius_realization`: for any finite planar set `X` in the original `EuclideanGeometry.InGeneralPosition`, any `Q ⊆ X` with `Q.card = 4`, and any coloring whose values realize the original `Erdos827.OnCircleOfRadius` on all triples of `X`, the coloring of `Q`'s four three-element faces satisfies `W08Multiplicity.ThreeClosed`.
2. `radius_coloring_threeClosed`: the existing `Erdos827Fan.radius_coloring` supplies one coloring with its exact circumradius realization equivalence, its original fixed-edge cap, and actual closure on every four-set of `X`.
3. `radius_coloring_count_identity`: that same coloring also satisfies the instantiated `W08PairAggregation.global_count_identity` and `rich_foursets_eq_all_equal`. Closure is proved from the geometric inputs rather than carried as an unproved hypothesis.

All three statements hold for any finite `X` in general position. No assumption `X.card = 37`, positive-radius assumption, or no-rainbow assumption is introduced. These additional assumptions are unnecessary for the bridge itself.

## Why the geometric closure input is valid

For a fixed four-set `Q`, the realization equivalence has the exact form

```lean
∀ T ⊆ X, T.card = 3 → ∀ r,
  color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r
```

`W08FaceClosure.threeClosed_of_realized_completion` converts canonical three-face completion to arbitrary-order face closure. Its completion argument quantifies four vertices, their containment in `X`, all six pairwise disequalities, one common radius, and the three circle hypotheses on faces `abc`, `abd`, and `acd`.

The bridge discharges that argument directly with

```lean
_root_.Erdos827Fan.complete_block gp m ab ac ad bc bd cd hABC hABD hACD
```

Thus the original general-position hypothesis `gp`, the actual four-set containment, all six distinctness proofs, and the common-radius hypotheses are preserved. The common radius is inferred from the three circle hypotheses. The existing finite face interface supplies all permutations needed to handle any three distinct selected faces.

For each `Q ∈ X.powersetCard 4`, `Finset.mem_powersetCard` supplies `Q ⊆ X` and `Q.card = 4`. There is no extra geometric assumption hidden in the passage from individual four-sets to the universal closure statement.

## Exact counting conclusions

The global pair family remains the ordered family of distinct equal-colored triples sharing an edge:

```lean
(X.powersetCard 3 ×ˢ X.powersetCard 3).filter
  (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1 ∧ (x.1 ∩ x.2).card = 2)
```

Let `A` denote its cardinality. Let `d` count four-sets on whose face family the coloring is not injective, `d22` count four-sets whose occupied color fibers all have size two, and `d4` count four-sets whose four faces have one color. The implemented instantiation gives

`A = 2*d + 2*d22 + 10*d4`.

These structural predicates retain the definitions in `W08Multiplicity`; the proof does not define them from the identity being established. The expanded guard writes all three predicates independently.

The implementation also proves equality of the actual finite families: four-sets whose union fiber contains at least six ordered shared-edge equal-color pairs are exactly the all-equal four-sets. Taking cardinalities yields the intended `d3 = d4` identification. Equality of families preserves the precise union predicate, rather than identifying two informal quantities by name.

The same existential coloring is used in every conjunct: realization, fixed-edge cap, closure, global pair identity, and rich-family equality. The edge cap remains available for a subsequent application of `W08TriBound12`; no integration of the remaining counting inequalities or catalogue theorem is claimed here.

## Source and import provenance

All project reduction sources are pinned to `tharunekam/open-math-agents` commit `9022c04362ddea54f83818720ab39cf3251986c7`.

| Dependency | Source and role |
|---|---|
| `OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1` | `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean`, Git blob `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`; exports both `Erdos827Fan.complete_block` and `Erdos827Fan.radius_coloring` |
| `OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1` | Its required parent reduction, preserving the original geometric definitions and hypotheses |
| `W08FaceClosure` | The generic finite face-permutation and realization interface |
| `W08PairAggregation` | The exact union-fiber aggregation and the two instantiated counting statements |
| `W08Multiplicity` | Transitive local dependency of the two preceding helpers; provides the structural predicates and local classification |

The geometry import does not require the separate `R1.H3.R3` reduction or its `Erdos827RefinedGeo` namespace. Original geometry credits remain with the imported source: @bnb9001, with fixed-chord geometry and radius coloring by @ivillar (#4882), reusing @Genbox (#1550).

Public dependency pins remain Lean `4.33.1`, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

Pinned source links:

- [Geometry reduction exporting both helpers](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean)
- [Required parent reduction](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.lean)

## Hosted validation requirements and evidence

The hosted check prepared and built the two exact pinned reduction modules and their pinned public dependencies. Checked compiled versions of `W08Multiplicity`, `W08FaceClosure`, and `W08PairAggregation` were supplied under their actual import names before this bridge was checked. These are required dependencies; merely adding an import line would not prepare them.

The required parent imports `FormalConjectures.ErdosProblems.«827»`, which includes genuine definitions alongside unrelated unfinished target declarations. An import alone does not imply a dependency on those target placeholders. This bridge must nevertheless pass an actual transitive axiom audit; no exception or skip rule is permitted for a forbidden dependency.

Eight root-qualified axiom-print commands are included: the two imported geometric helpers, the three new mathematical declarations, and the three independent expanded statement guards. The guards expand the local closure and every local counting predicate while retaining the original rooted geometric predicate names. They do not infer the expected specification from the candidate theorem.

Independent source review confirmed the geometric signatures, the same-color witness, all three mathematical statement types, and the expanded guard specifications. The aggregate guard destructs the candidate theorem's witness and transports its actual count and rich-family conclusions; it does not reconstruct a different witness or discard the candidate's conclusions.

## Actual pass-nine diagnostic and bounded repair

Hosted run `46364471596`, against published commit `90f0e4dcb6653d73914ed422e2546dd99a11acca`, checked the prior source SHA-256 `f511e415a5622f071ede16c02d43e97016585496a6b38c258938d87e37650843`. Its GeometryBridge log contains exactly five unsolved filter-membership goals in the final expanded aggregation guard, at the prior source lines 184, 188, 192, 199, and 204. They concern the bad, two-two, all-equal, and nested rich-family filters. The source's extensionality plus ordinary membership simplification did not eliminate the decision procedures retained by the named predicates.

The log reports only `propext`, `Classical.choice`, and `Quot.sound` for the two imported geometric helpers, all three mathematical bridge declarations, and the first two guards. The final guard's failed elaboration introduces `sorryAx` in its reported dependencies, and the checker correctly rejects the module. These partial reports are not a successful file-level or downstream validation claim. [Exact hosted run](https://github.com/tharunekam/open-math-agents/actions/runs/46364471596).

The repair reuses the explicit-instance `filter_transport` pattern from the PairAggregation guard repair that passed in that same hosted cycle. The private helper captures both `DecidablePred` instances as ordinary arguments and invokes fully explicit `Finset.filter_congr`. It transports the exact named and expanded filters without asking typeclass inference to synthesize the decision procedure attached to an already elaborated opaque predicate.

The bad and all-equal filters are transported directly. The two-two predicate additionally transports its inner color-class filter before comparing cardinalities. For the rich family, a single exact equality identifies the literal shared-edge pair family with `SharedEdgePairs`; both the union fiber and its outer threshold filter are then transported. The count and rich-family conclusions still come from the same candidate witness. No counted predicate, threshold, or geometric assumption changes.

The final guard also removes its unnecessary local `classical` override, retaining the file's existing scoped Classical environment. This matches the checked Pair repair and prevents the newly annotated pair-family equality from capturing a different filter decision than the guard header when its cardinality equality is used directly. This additional instance-boundary correction was identified by independent read-only review before publication; it is not a new compiler diagnostic.

The three mathematical declarations and their proofs are byte-for-byte unchanged. All six public theorem specifications and the eight report commands are unchanged. The modification is limited to a private transport helper and the diagnosed final guard proof. No other helper source, worker branch, control record, lease, reduction, or catalogue target is changed by this repair.

The repaired source was subsequently accepted in pass ten, as recorded below. The failed pass-nine bytes remain distinct from that exact-byte success.

## Actual pass-ten success

[Hosted run `46367722865`](https://github.com/tharunekam/open-math-agents/actions/runs/46367722865), at review commit `6e80bb367f785c434fd82397cdaf9049ecad1427`, compiled source SHA-256 `c70ad883f69b33aca1a780fd5b3972fc2f6094c6f02fe2ecd5fdf9e79fa1cec0` with exit code 0. The check record reports `source_unchanged: true` and `status: kernel_checked`. The local frozen source matches the artifact's source bytes exactly.

All eight requested reports contain only `propext`, `Classical.choice`, and `Quot.sound`: both imported geometric helpers, the three new mathematical declarations, and all three expanded guards, including the previously failing aggregation guard. The log contains one nonfatal module-documentation style warning and no elaboration error.

The verified log SHA-256 is `b8a88f7f9245fdaf85007f6400fd7befd5d4f6f7b925485b5b14b211725df761`; the produced `W08GeometryBridge.olean` SHA-256 is `e858a629814d538b51f4029d8cfb8bf1444cd2a5eabd3fd10fe4d9548f76ec69`. Both match the artifact's check record. The runtime pins remain those stated above. The artifact ZIP SHA-256 was independently verified by the coordinator as `061eec16d3bdd54700cbb64e15b2ea0e467a0a6b7d3f6a262de14d3f68aca642`.

This acceptance is specific to the helper's stated geometric closure and aggregation results. The overall pass-ten result is `failed_or_incomplete` because the separate FanMultiplicity guard failed and Aggregate was blocked. No catalogue obligation was closed. This notes update changes no successful Lean source.
