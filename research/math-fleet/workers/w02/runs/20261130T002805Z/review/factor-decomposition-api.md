# Regular bipartite factor decomposition: pinned API investigation

## Scope and provenance

Read-only API/source investigation for w02. No new proof implementation, compiler invocation, cache change, or remote write was performed. This is a complementary helper plan; it is not an exact catalog obligation, a proof of H2, or an independent review of future code.

Local Mathlib HEAD was checked with `git rev-parse HEAD` and is exactly `0df444a360eaa60ab8c11dca51a86af692955474`. The input helper inspected was `work/HallFactor.lean`, SHA256 `9cb1030106d4b9dd0e9b080eea64136b5a20aafe977e805f2e79b6676db1f808`. Its final theorem supplies a finite set of edge indices with row and column degree k.

## Finding: a small finite-relation route is available

The library has finite Hall and the precise degree double-counting inequality needed to turn positive regularity into Hall. A search of Combinatorics, LinearAlgebra, and Analysis/Convex found no dedicated theorem named/described as regular bipartite perfect matching or regular bipartite edge-disjoint matching decomposition. This is a bounded search observation, not a global impossibility claim.

The recommended next formalization uses finite relations and equivalences directly. It avoids wrapping X and Y in a SimpleGraph on their disjoint sum, and avoids the substantially larger analytic dependencies of the Birkhoff theorem.

### Useful existing statements

1. **Degree double counting**, in `Mathlib.Combinatorics.Enumerative.DoubleCounting`:

```lean
Finset.card_mul_le_card_mul
    (r : α → β → Prop)
    (hm : ∀ a ∈ s, m ≤ (t.bipartiteAbove r a).card)
    (hn : ∀ b ∈ t, (s.bipartiteBelow r b).card ≤ n) :
    s.card * m ≤ t.card * n
```

Here m,n are naturals, `s : Finset α`, `t : Finset β`, and the relation is decidable. The same file provides `card_mul_eq_card_mul` when both degree bounds are equalities, and `sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow`. Its exposed definitions are
`t.bipartiteAbove r a = t.filter (r a)` and
`s.bipartiteBelow r b = s.filter (fun a => r a b)`.

2. **Finite Hall**, already imported by the existing helper:

```lean
Finset.all_card_le_biUnion_card_iff_existsInjective'
    {ι α : Type*} [Finite ι] [DecidableEq α] (t : ι → Finset α) :
    (∀ s : Finset ι, s.card ≤ (s.biUnion t).card) ↔
      ∃ f : ι → α, Function.Injective f ∧ ∀ x, f x ∈ t x
```

3. **Balanced finite injection becomes a bijection**, in `Mathlib.Data.Fintype.EquivFin`:

```lean
Fintype.bijective_iff_injective_and_card (f : α → β) :
    Function.Bijective f ↔
      Function.Injective f ∧ Fintype.card α = Fintype.card β
```

Then `Equiv.ofBijective` packages the matching as `X ≃ Y`.

4. **Delete one selected neighbor**, in `Mathlib.Data.Finset.Basic` and `Card`:
`Finset.filter_ne`, `Finset.filter_ne'`, `Finset.filter_erase`,
`Finset.card_erase_of_mem`, and `Finset.card_image_of_injective`.
The exact cardinality deletion is `a ∈ s → (s.erase a).card = s.card - 1`.
`Finset.card_le_one` characterizes cardinality at most one by equality of every two members.

### Minimal candidate import roots

```lean
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
```

These are source-derived roots, not a compiler-tested complete import list. The existing Hall helper already imports finite Hall and Fintype.Prod/Sum, which supply EquivFin. DoubleCounting is the substantive new import. Its own imports are finite big operators and ordered-natural arithmetic; it explicitly asserts that no Field has been introduced.

## Exact mathematical statements to implement next

A suitable first helper is:

For finite X,Y with equal cardinality, a decidable relation R, and natural d>0, if every x has at least d R-neighbors and every y has at most d predecessors, then there is an equivalence σ:X≃Y with R(x,σ(x)) for every x.

For the regular case, formulate the full decomposition as:

For finite X,Y of equal cardinality, natural k, and relation R, if
`#{y | R x y} = k` for every x and
`#{x | R x y} = k` for every y,
then there is a family `p : Fin k → (X ≃ Y)` such that

- `R x (p i x)` for every i,x;
- for every x, the map `i ↦ p i x` is injective;
- `R x y ↔ ∃ i : Fin k, p i x = y` for every x,y.

This says that the edge sets of the k matchings partition R. The coverage clause is stronger than merely finding k legal matchings and is useful as a faithful decomposition guard.

For a nonempty left side, its finite-pool corollary is:

There is `P : Finset (X ≃ Y)` with `P.card = k`, every member legal for R, and for every x,y,
`(P.filter (fun σ => σ x = y)).card ≤ 1`.

For k>0, this gives nonempty P and uniform edge frequency at most 1/k. When the two vertex types are the same this is a finset of permutations. With different types, transport through a fixed equivalence only when the downstream interface requires it.

## Argument structure and obligations

### Positive regularity implies all Hall inequalities

Set `t x = univ.filter (R x)`. For arbitrary S, let `N = S.biUnion t`.
For every x in S, `N.bipartiteAbove R x = t x`, since every R-neighbor of x is already in N.
For every y in N, `S.bipartiteBelow R y` is a subset of its full predecessor finset.

Apply `Finset.card_mul_le_card_mul` with both degree constants d. It gives
`S.card * d ≤ N.card * d`.
Cancel the positive d using `Nat.le_of_mul_le_mul_right`. This is the full Hall condition for every S, including the empty set. Finite Hall yields an injection with legal images. Equal cardinality makes it bijective.

### Removing a matching lowers both degrees exactly once

For k+1 regular R, obtain a legal equivalence σ and define the residual relation

`R' x y := R x y ∧ σ x ≠ y`.

The row-neighbor finset is the old row-neighbor finset with σ(x) erased. Legality proves that erased element was present, so its cardinality is k.

The column-predecessor finset is the old predecessor finset with σ.symm(y) erased. The equivalence law, not merely injectivity, is needed here. Legality at σ.symm(y) proves membership of the erased predecessor. This is the key column obligation; it must be proved explicitly.

Induct on k. The base k=0 has no edges because every row-neighbor finset has zero cardinality. The family indexed by Fin0 is empty. In the successor case, prepend σ to the residual family using Fin.cases/Fin.cons. The residual exclusion ensures the new matching shares no endpoint pair with any old matching; the induction hypothesis separates the old matchings from one another. Coverage follows by splitting whether y=σ(x).

### Capacity-one conversion from the existing helper

The existing `FleetFactor.exists_factor` allows an arbitrary finite edge-index type E, including parallel edges. Before replacing a selected edge set F by the relation

`R x y := ∃ e ∈ F, left e = x ∧ right e = y`,

require endpoint-pair injectivity on F:
`Set.InjOn (fun e => (left e, right e)) (F : Set E)`.
Taking E as the subtype of allowed pairs supplies this condition.

Without this hypothesis, passing to R collapses parallel edge indices and can change the degree. A valid edge-index decomposition can also repeat the same permutation when parallel edges exist; it does not imply a finset of k distinct permutations. This distinction is essential for the intended uniform finite subpool.

### Boundary cases

- k=0: the indexed decomposition is valid, but it supplies an empty pool; no positive denominator.
- Empty X and Y: the indexed family can repeat the unique empty equivalence for arbitrary k. Rowwise disjointness is vacuous. Thus `P.card = k` is false in general without nonemptiness; all matchings are the same empty equivalence.
- Nonempty X: evaluating two purportedly equal matchings at one x shows the family index is injective. Hence `univ.image p` has exactly k members.
- k>0 alone does not imply X nonempty: the empty graph is vacuously k-regular under this definition.
- The arithmetic constants must independently yield k>0 and the required frequency bound before applying a scheduling argument.

## Existing alternatives and why they do not remove these obligations

`Mathlib.Combinatorics.SimpleGraph.Hall` provides
`SimpleGraph.exists_isPerfectMatching_of_forall_ncard_le`, taking bipartiteness and the Hall bound for every vertex set. It imports the generalized Hall.Basic (whose dependencies are larger), Bipartite, and Matching. It does not discharge degree Hall conditions or produce a regular decomposition.

`Mathlib.Analysis.Convex.Birkhoff` provides the public
`exists_eq_sum_perm_of_mem_doublyStochastic`, giving nonnegative weights summing to one and a weighted sum of permutation matrices. Its support-matching lemma is private. The public theorem gives weighted distributions, not k distinct edge-disjoint matchings or a uniform distribution on a finset. Using it would require a different downstream weighted-selection interface and larger analytic imports. The direct finite Hall induction matches the desired subpool more closely.

Even the completed decomposition/frequency corollary would remain a local matching helper. The pending H2 obligation still needs the schedule interface integration and all simultaneous guest-injectivity/cross-guest pair-uniqueness conclusions. This report does not authorize duplicating the pending exact proof.

## Source links and blob pins

All Mathlib links are at commit `0df444a360eaa60ab8c11dca51a86af692955474`.

| Source | Blob SHA |
|---|---|
| [Finite Hall](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Hall/Finite.lean) | `6b8db6870fd34b073d43c8a34a15bf23e43aa708` |
| [DoubleCounting](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Enumerative/DoubleCounting.lean) | `cefd3bfb853fe6900f9a505bd92e3ed4f9ef6faf` |
| [EquivFin](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Fintype/EquivFin.lean) | `da18f6fa261c2e24e13d49375d83e60de6a25705` |
| [Finset.Basic](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Basic.lean) | `5e032bdacc7bb393d7396b783453ba7b6cb59394` |
| [Finset.Card](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Card.lean) | `4e5dc19df677dc5a9aa4a46067990ce08624547d` |
| [SimpleGraph.Hall](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Hall.lean) | `5194383974b3d13e818b89abf1d95938fee62790` |
| [Birkhoff](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Convex/Birkhoff.lean) | `da7a700e58d1ac2331dade4525f53b9adbeee522` |

Research commands were read-only `rg`, `sed`, `tail`, `git rev-parse`, and Python SHA256 hashing. No Lean commands were executed for this investigation.
