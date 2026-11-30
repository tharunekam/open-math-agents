# W08 exact pair aggregation

Date: 2026-11-30 UTC. This is complementary work within
`tharunekam/open-math-agents`, isolated from active worker branches and ownership.
Only `W08PairAggregation.lean` and this note were written for this task.
The earlier `W08TriBound12` files were left frozen.

**Validation status: kernel checked in hosted pass 9.** The exact repaired
source SHA256 `4d6f4f591bddf7193db0437022c8b8774921e877263f8f976548bcc2745f3246`
compiled successfully with exit code 0, and all nine requested reports were
accepted. The six mathematical declarations and all three expanded guards
use only `propext`, `Classical.choice`, and `Quot.sound`. The source bytes
remain frozen. Earlier failed attempts are recorded below as history.

## Independent read-only review of W08Multiplicity

The reviewed dependency was `W08Multiplicity.lean`, 8,151 bytes, with SHA256:

```text
bd3c30923b8c9494230d067ae3472cdf6ca97e486098e23e5bd0cf3df0252c40
```

No mathematical or specification defect was found in that source. In particular:

- `Bad` is failure of injectivity on the face set, so it detects any repeated
  color independently of the count being proved.
- On a four-element domain, `TwoTwo` means every element has a two-element
  color fiber. This is exactly the two-two partition, not a definition using
  the desired pair-count value.
- `AllEqual` is the ordinary all-pairs same-color condition.
- `ThreeClosed` rules out precisely the three-one partition: any three distinct
  same-colored elements force the fourth to share the color. It does not
  rule out two-one-one or two-two.
- The four surviving partitions have respectively 0, 2, 4, and 12 ordered
  distinct equal-color pairs. The identity
  `2 * [Bad] + 2 * [TwoTwo] + 10 * [AllEqual]` matches all four.
- The four closure consequences in `four_color_cases` cover each possible
  location of the singleton in a three-one partition. The six equality
  case splits concern arbitrary color values; they do not restrict the
  color type to a small finite test domain.
- The explicit guards expand the structural definitions and closure assumption.

The remaining uncertainty at review time is Lean elaboration and tactic
performance, especially the six equality case splits and `simp_all`.
This is not a known mathematical counterexample or a claimed compiler success.

## Precompile guard repair after dependency diagnostics

The coordinator subsequently relayed the first hosted compiler diagnostics:
the original multiplicity source failed because `Finset.card_filter` and
`Finset.sum_boole` formed a simplifier rewrite cycle, and its expanded local
guard encountered a mismatch between the decision procedures synthesized
for a named predicate and its explicit expansion. The dependency author
repaired those two sites. At that stage the revised dependency had SHA256
`79d03deaafd9a46db9fc8b10d312705d8c94d490c6fff257ce982d686d4c3c41`.

This aggregation module had not yet been compiled. Before its first pass,
all three expanded guards were changed from direct proof terms to
`by classical` followed by `simpa only` with the relevant named definitions.
In particular, `global_identity_explicit` now unfolds `Bad`, `TwoTwo`, and
`AllEqual` in addition to `SharedEdgePairs`. This addresses the analogous
named-versus-expanded predicate risk inside the structural filters.
The guard statement types, assumptions, and mathematical theorem proofs
are unchanged.

This is a **precompile repair motivated by an observed dependency failure**,
not a successful check of the revised dependency or aggregation module.
Both revised files still require the next hosted run and actual axiom reports.

### Replacement after the second dependency pass

The second hosted pass still rejected the multiplicity dependency: the finite
classification reached maximum recursion depth, and the expanded local guard
still had the same decision-procedure mismatch after definition normalization.
The aggregation module therefore did not obtain a successful compilation in
that pass. The earlier `simpa only` strategy is not treated as validated.

Before the third pass, the aggregation guards were changed to explicit
cardinality congruences and finset extensionality. Each named structural
filter is related to its expanded filter by reducing membership with
`Finset.mem_filter` and the predicate definition. This proves equality from
the underlying propositions, rather than requiring the two synthesized
decision procedures to be definitionally equal. The exact decomposition
guard similarly compares its filtered pair sets by membership, and the rich
family guard compares its two outer filters by membership.

The global identity guard separately transports the `Bad`, `TwoTwo`, and
`AllEqual` cardinalities through the fixed arithmetic expression. All three
guard signatures and the entire mathematical module before the guards were
compared with the previous version and are unchanged. This remains an
uncompiled repair until the next hosted result is recorded.

For the dependency's separate finite-count repair, read-only assistance
confirmed that `Finset.filter_insert` and `Finset.filter_singleton` exist in
`Mathlib/Data/Finset/Basic.lean` at the recorded Mathlib pin. The suggested
count reduction uses `card_filter` once to derive a sum of four row counts,
then finite filter expansion, with closure implications removed from the
recursive simplifier context. No dependency file was edited by this task.

### Minimal repair after actual pass 7 diagnostics

Pass 7, GitHub Actions run
[46361402765](https://github.com/tharunekam/open-math-agents/actions/runs/46361402765),
checked project commit `bcd8b2aff212a17ba5cebf29a7742bb858f2c06d`.
The exact aggregation source in that run was SHA256
`ea1d3ebd49473410315d21ea588c96e667a674ded8f970e9c87433e7613ab50b`.
The verified artifact's `W08PairAggregation.log` reported five remaining goals:
three in `global_identity_explicit` and two in `rich_family_explicit`.
Four were precisely membership in a filtered finset iff membership in its
underlying finset and the filter predicate. The fifth was the reverse iff.

The existing `simp only` steps had already performed the predicate expansion.
The repair adds exactly five proof lines: four explicit applications of
`@_root_.Finset.mem_filter`, and its symmetry for the reversed goal. Explicit
arguments let the theorem use the decision instance attached to the actual
filtered term. No extra simplifier rules, changed statements, new hypotheses,
or mathematical-proof edits are introduced.

Revised Lean SHA256:
`5adfa154983ea9d32f14c5fdafdb83e46b3331ae4053d16c194da64d73c83e22`.

The source theorem `Finset.mem_filter` was checked in the pinned Mathlib
`Data/Finset/Filter.lean`, blob
`084546dfff857a35cd68402be31a2b7529417f19`. Its exact statement closes these
observed residual goals. This is a repair based on actual diagnostics, not a
claim of successful elaboration of the new source.

All six mathematical theorem reports and the decomposition guard report in
pass 7 contained only `propext`, `Classical.choice`, and `Quot.sound`. The two
unfinished guards had error-recovery reports containing `sorryAx`; those were
rejected by the verifier, and the module was not accepted. The next pass must
exit successfully and provide all nine permitted-axiom reports for the revised
bytes.

### Explicit-instance transport after actual pass 8 diagnostics

Pass 8, GitHub Actions run
[46362655913](https://github.com/tharunekam/open-math-agents/actions/runs/46362655913),
checked aggregation source SHA256
`5adfa154983ea9d32f14c5fdafdb83e46b3331ae4053d16c194da64d73c83e22`.
The complete verified log showed that the five added proof terms did not solve
the instance problem. Four reported a synthesized `instDecidableNot` or
`decidableDforallFinset` differing from the `Classical.propDecidable` attached
to a named `Bad`, `TwoTwo`, or `AllEqual` predicate. The reversed membership
term left its `DecidablePred` metavariables stuck. The six mathematical
declarations and decomposition guard again had permitted-axiom reports.

The new repair removes the local `classical` override only from the two failed
guards and replaces their membership simplification with a private
`filter_transport` helper. This helper takes both decision procedures as
**ordinary explicit parameters**, together with a carrier equality and
pointwise predicate equivalence. After substituting the carrier equality,
its proof is the fully applied primary-source theorem:

```lean
@_root_.Finset.filter_congr β p q dp dq s h
```

Applying the helper captures the decisions already present on the two target
finsets before unfolding the named predicates. It does not ask typeclass
synthesis to replace those decisions after unfolding. `Bad` and `AllEqual`
then reduce only inside the logical equivalence. `TwoTwo` uses explicit
universal-quantifier congruences and the same helper for its nested equal-color
fiber, preserving arbitrary decision implementations there as well.

For the rich-family guard, the proof first transports the explicit global pair
finset to `SharedEdgePairs`. That equality supplies the carrier equality for
the inner union filter. The resulting cardinality equality is then lifted
through the threshold predicate and the outer four-set filter. There is no
remaining inferred reverse-membership application.

Current revised Lean SHA256:
`4d6f4f591bddf7193db0437022c8b8774921e877263f8f976548bcc2745f3246`.

The entire mathematical section, all guard statement headers, and the already
successful decomposition guard are unchanged. No assumptions or statement
filters are modified. The helper uses the exact pinned `Finset.filter_congr`
signature from Mathlib's `Data/Finset/Filter.lean`, blob
`084546dfff857a35cd68402be31a2b7529417f19`. All nine requested public reports
remain unchanged. The new bytes still require a successful hosted compilation;
the earlier failure is not reclassified as a pass.

## Provenance

The fixed fork/source pin is:

```text
9022c04362ddea54f83818720ab39cf3251986c7
```

The source
[reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean)
has Git blob `c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3`.

The new module reproduces the short `OMA.DenseMany.two_faces` proof privately
and follows the union-membership and `card_eq_sum_card_fiberwise` pattern in
`OMA.DenseMany.adj_lower`. The original credits are retained: @bnb9001;
fixed-chord/radius-coloring work by @ivillar (#4882) and @Genbox (#1550);
shadow-budget/link-counting work by Marcus Buffett (#4926) and
@lettucrisp (#25886).

The exact fiber equality, global identity, and rich-family equality below are
the new integration work. Local color classification is imported from the
complementary `W08Multiplicity` module.

## Exact objects and orientation

Let `X` be a finite vertex set and `color : Finset α → κ` an arbitrary
coloring. Both the vertex and color types have decidable equality; neither
is required to be finite.

`SharedEdgePairs X color` is exactly

```lean
(X.powersetCard 3 ×ˢ X.powersetCard 3).filter
  (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1 ∧
    (x.1 ∩ x.2).card = 2)
```

Thus both orientations of each qualifying unordered pair are counted. No
division by two occurs later. This predicate matches the pair predicate used
in the pinned `tri_bound` right-hand side.

For a four-set `Q`, the local face set is `Q.powersetCard 3`. Two distinct
faces of this four-set automatically share two vertices and have union `Q`.
That implication is proved by the retained `two_faces` lemma; it is not an
extra assumption in the local count.

## Completed proof source

### 1. Every global pair has a valid four-set union

`union_mem_foursets` proves that a pair in `SharedEdgePairs X color` has its
union in `X.powersetCard 4`.

Each triangle has cardinality three and the intersection has cardinality two.
The finite-set identity

```text
|s ∪ t| + |s ∩ t| = |s| + |t|
```

therefore gives a four-element union. Containment in `X` follows from
containment of the two triangles.

### 2. The complete union fiber equals the local pair set

For every `Q ∈ X.powersetCard 4`, `union_fiber_eq` proves:

```lean
(SharedEdgePairs X color).filter (fun x => x.1 ∪ x.2 = Q) =
  ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
    (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1))
```

The forward inclusion uses union equality to place both triangles in `Q`;
it preserves their cardinalities, distinctness, and color equality.

The reverse inclusion uses `two_faces` to obtain both the shared-edge
condition and union equality. Containment in `X` follows from `Q ⊆ X`.

This is an actual equality proof in the Lean source, not merely an inclusion
or a plan to construct one. No geometric closure assumption is used.

### 3. The global cardinality is exactly the sum of local cardinalities

`shared_edge_count_eq_sum` applies `Finset.card_eq_sum_card_fiberwise` to
the map `(s,t) ↦ s ∪ t` and rewrites each fiber using the equality above:

```lean
(SharedEdgePairs X color).card =
  ∑ Q ∈ X.powersetCard 4,
    W08Multiplicity.OrderedPairCount (Q.powersetCard 3) color
```

Every ordered pair contributes to exactly one union fiber. Different
four-sets may share vertices or individual triangles; no disjointness of
their triangle families is asserted or needed. Uniqueness concerns the
union of the complete pair. The proof therefore does not introduce the
overlapping-block counting problem noted in earlier research.

### 4. The conditional global multiplicity identity

Define the three families by filtering `X.powersetCard 4` with `Bad`,
`TwoTwo`, and `AllEqual` on `Q.powersetCard 3`. Let their cardinalities be
`d`, `d22`, and `d4`.

`global_count_identity` assumes explicitly

```lean
∀ Q ∈ X.powersetCard 4,
  W08Multiplicity.ThreeClosed (Q.powersetCard 3) color
```

and proves

```text
A = 2*d + 2*d22 + 10*d4,
```

where `A = (SharedEdgePairs X color).card`.

The proof supplies `(Q.powersetCard 3).card = 4` from
`Finset.card_powersetCard`, then invokes
`W08Multiplicity.sum_local_count_identity` on the exact sum from Step 3.
The right-hand predicates are structural; none is defined by the desired
global equality.

### 5. The rich family is exactly the all-equal family

Under the same explicit closure hypothesis,
`rich_foursets_eq_all_equal` proves equality of these two finsets:

```lean
(X.powersetCard 4).filter
  (fun Q => 6 ≤ ((SharedEdgePairs X color).filter
    (fun x => x.1 ∪ x.2 = Q)).card)
```

and

```lean
(X.powersetCard 4).filter
  (fun Q => W08Multiplicity.AllEqual (Q.powersetCard 3) color)
```

This follows by the exact fiber equality and the local threshold theorem.
Taking cardinalities gives the desired `d3 = d4` identification. It also
provides the exact rewrite needed to replace the rich-family cardinality
in the coefficient-12 `tri_bound12` theorem by the all-equal-family count,
once both modules have been checked.

## Compilation interface and guards

The only imports are:

```lean
import Mathlib
import W08Multiplicity
```

Compile `W08Multiplicity.lean` first and make its resulting module available
on `LEAN_PATH`. For example, from a prepared pinned Mathlib project containing
both files at its root:

```sh
lake env lean -o W08Multiplicity.olean W08Multiplicity.lean
LEAN_PATH=.:$LEAN_PATH lake env lean W08PairAggregation.lean
```

The actual hosted runner should record exact source hashes, dependency pins,
exit statuses, and axiom reports. The three guards are:

- `W08PairAggregationGuards.decomposition_explicit`
- `W08PairAggregationGuards.global_identity_explicit`
- `W08PairAggregationGuards.rich_family_explicit`

Their conclusions expand the global and local predicates directly. The last
two also expand the per-four-set closure hypothesis. They use root-qualified
proof terms. Axiom reports are requested for all six public mathematical
declarations and all three guards.

## Remaining application boundary

This file supplies the generic union-fiber and multiplicity aggregation steps.
Hosted pass 9 accepted the full module, including the two repaired guards.
The generic hypotheses still have to be supplied by a geometric caller.

The planar application still has to construct the per-four-set
`ThreeClosed` proofs from the actual general-position hypotheses,
radius-coloring equivalence, and all-four-face closure theorem. For the
separate tri_bound estimate it must also supply the original edge-fiber
bound. No arbitrary coloring is claimed to satisfy those inputs.

No root Erdos827 result, free catalogue target, catalogue checker acceptance,
or submission is claimed. The next action is integration with the geometric
closure and counting modules while retaining their exact hypotheses.

## Verified hosted pass 9 evidence

The actual successful check is in [run 46364471596](https://github.com/tharunekam/open-math-agents/actions/runs/46364471596),
project commit `90f0e4dcb6653d73914ed422e2546dd99a11acca`.

| Evidence | Exact value |
| --- | --- |
| Source SHA256 | `4d6f4f591bddf7193db0437022c8b8774921e877263f8f976548bcc2745f3246` |
| Output `.olean` SHA256 | `ca1adcdef7da726f041749aaf360a6680a82f034ed5eaa9a60f6e69c74052ea4` |
| Compiler log SHA256 | `b3550de5b62af3ebd92e8160ed3e620837b00573487d7e991f79a2e0ae39d771` |
| Compiler exit / time | `0` / `5.731` seconds |
| Accepted reports | `9` |
| Stage | `foundations`, `kernel_checked` |
| Artifact archive SHA256 | `ecc9c7e39a1e6f8dcc6ec3c3d923bf088bf95a62e0bf2bedf06eddf5f556695b` |

The exact source, output, and actual log were read and hashed from the
extracted artifact. The preserved check record marks `source_unchanged: true`
and `timed_out: false`. Its sole warning is an unused section variable; the
warning does not change the statements or acceptance. The five-module
foundation stage passed even though unrelated later geometry guards caused
the overall twelve-module run to fail. This module-level success does not
assert success for those later consumers.
