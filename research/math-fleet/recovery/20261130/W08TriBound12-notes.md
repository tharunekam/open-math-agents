# W08 tri_bound with coefficient 12

## Status and ownership

This is complementary development for the existing w08 research lane in
`tharunekam/open-math-agents`. The current worker branch was checked before this
work and remained at `9022c04362ddea54f83818720ab39cf3251986c7`.
Its `STATE.json` still names compilation of the arithmetic helper and the
geometry/counting bridge as next work. This packet does not change that branch,
worker state, lease, control files, or catalogue ownership.

**Compiler status: uncompiled.** The new file contains a complete Lean proof
attempt, explicit full-statement guards, and axiom-report commands. Mathematical
inspection and source comparison are not kernel evidence. Record the exact file
digest, Lean/Mathlib versions, compiler exit status, and axiom output before
changing this status.

## Source and retained credits

| Item | Exact reference |
| --- | --- |
| Repository | [tharunekam/open-math-agents](https://github.com/tharunekam/open-math-agents) |
| Source/worker commit | `9022c04362ddea54f83818720ab39cf3251986c7` |
| Source file | [reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean) |
| Source Git blob | `c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3` |
| Reused source declarations | `OMA.DenseMany.edge_fiber`, `OMA.DenseMany.two_faces`, `OMA.DenseMany.tri_bound` |
| State checkpoint | [research/math-fleet/workers/w08/STATE.json](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/research/math-fleet/workers/w08/STATE.json), blob `d925cf1162556d7928ac399d794c6457d69f8fd7` |

The original source credits @bnb9001; reused fixed-chord/radius-coloring code
by @ivillar (#4882) and @Genbox (#1550); and shadow-budget/link-counting code by
Marcus Buffett (#4926) and @lettucrisp (#25886). Those credits are retained in
the Lean file. The two small helper proofs are reproduced as private lemmas;
the original tri_bound witness construction is reused.

## What the new theorem actually says

`W08RecoveryTriBound12.tri_bound12` has exactly the original
`OMA.DenseMany.tri_bound` hypothesis and counting predicate, with coefficient
12 in place of 16. The explicit statement was generated from the pinned source
and compared after reversing only the theorem-name and coefficient changes.

The universe is an arbitrary type with decidable equality, `X` is a finite set,
and `c : Finset α → ℝ` is the same arbitrary coloring as in the source.
For every two-element `B ⊆ X` and every color `r`, the hypothesis bounds by two
the vertices `z ∈ X \\ B` for which `c (insert z B) = r`.

The counted objects are the original incident pairs `(a, g)`: `g` is a
three-element subset of `X`, `a ∈ g`, there are at least two distinct
same-colored adjacent triangles through `a`, and any two such neighboring
triangles share two elements. The right side counts the original four-element
sets carrying at least six ordered same-colored adjacent triangle pairs.

The strengthening is a tighter cover of those same counted objects. It does
not replace the left-hand predicate with an easier one or add a geometric
hypothesis.

## The proof change

1. **Retain the original four-set witness.** For a counted `(a, g)`, choose
   distinct neighboring triangles `p, q`. The original predicate makes
   `p ∩ q` an edge. The source proof uses the edge-fiber hypothesis to show
   `q ⊆ g ∪ p`: otherwise the three distinct equal-colored triangles
   `g, p, q` would contain the same edge, contradicting that bound.
   Thus `Q = g ∪ p` has four elements. Its three equal-colored faces supply
   six ordered pairs, so `Q` lies in the unchanged right-hand family.

2. **Retain the incidence condition in the cover.** The original proof covers
   `(a, g)` by `Q ×ˢ Q.powersetCard 3`. The new proof covers it by
   `(Q ×ˢ Q.powersetCard 3).filter (fun y => y.1 ∈ y.2)`.
   The extra membership proof is precisely the already available assumption
   `ag : a ∈ g`. No new witness or hypothesis is required.

3. **Count each covering block exactly.**
   `W08RecoveryTriBound12.four_set_incidence_card` swaps the finite sums,
   counts three vertices in each three-element face, and uses
   `(Q.powersetCard 3).card = Nat.choose 4 3 = 4`.
   Each block therefore has `3 * 4 = 12` incident pairs.
   Cardinality of a union is bounded by the sum of block cardinalities,
   yielding the new coefficient. This step needs only finite-set counting.

The source's final proof changes are limited to the filtered covering block,
the additional `ag` membership witness, and the replacement of the
16-element product bound by the 12-element incidence identity. The final
arithmetic coefficient is then updated accordingly.

## Compilation interface

The file imports **only `Mathlib`**. It does not require any `OMAReductions`
module or the large project proof tree. The retained helper proofs use
Mathlib finite-set identities and the original arithmetic tactics.

Run in the intended pinned Mathlib environment:

```sh
lake env lean W08TriBound12.lean
```

The file includes independently spelled exact statements and root-qualified
proof terms:

- `W08RecoveryTriBound12Guards.incidence_statement`
- `W08RecoveryTriBound12Guards.exact_statement`

It also prints the axioms for both mathematical declarations and both guards.
A successful check must have no errors, no `sorryAx`, and no unexpected axioms.
No such output has yet been produced for this exact file. The existing
CollisionBudget arithmetic helper is separate and need not be imported to
compile this theorem.

## Integration boundary and next owner action

The immediate next action is an exact-file hosted Lean compilation, followed by
a w08-owner review of this coefficient-12 replacement. If compilation succeeds,
the owner can transfer the new incidence lemma and the three proof changes
into the existing reduction at a deliberate checkpoint.

This establishes a local combinatorial bound under the existing edge-fiber
hypothesis. It does not yet identify the rich four-set count with the
geometric `d4` variable in the CollisionBudget draft. For that later bridge,
the geometry owner must still instantiate the coloring and edge bound,
exclude a three-one color pattern using the appropriate all-four-face closure
statement, and prove the global pair/flag aggregation identities with all
orientations and multiplicities. Those obligations remain separate from
this theorem. No claim is made here that the Erdos827 catalogue target is
solved or that any exact target is currently available.
