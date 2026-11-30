# W08 four-face multiplicity bridge

Date: 2026-11-30 UTC. This is new complementary finite counting work, with an explicit geometric-closure input. It is not a catalogue solution or a submission. Only the two assigned recovery files were authored; worker branches, ownership records, leases, and CONTROL were not changed.

## Fresh-state and dependency check

The initial source snapshot used `research/math-fleet/w08` at `9022c04362ddea54f83818720ab39cf3251986c7`. Its STATE has no active run or active target, records only the original arithmetic helper as uncompiled, and asks for the geometry/counting bridge. No committed four-face multiplicity theorem was found in that checkpoint's recorded research files.

The following source was inspected at that exact fork commit:

- `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean`, blob `c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3`: `OMA.DenseMany.two_faces`, `adj_lower`, and the exact `card_eq_sum_card_fiberwise` pattern.
- `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H1.lean`, blob `539af7db7a44feb966eea5d1717522efa1acd6d1`: `OMA.FanCount.adj_lower4`, including its local-to-global pair-fiber inclusion.
- The prior review already inspected `Erdos827Fan.complete_block` and `Erdos827RefinedGeo.radius_coloring` at the same fork checkpoint. Their geometric assumptions remain necessary inputs to the application described below.

The new generic file imports only Mathlib. `Finset.card_eq_four`, `Finset.card_filter`, and the finite-product APIs were inspected at the project pin `0df444a360eaa60ab8c11dca51a86af692955474`. In that version `card_eq_four` returns four named elements, all six pairwise disequalities, and an equality with the corresponding four-element finset.

## New source and present validation status

`W08Multiplicity.lean` supplies a complete source draft, without proof holes, for:

1. A four-way structural classification of a four-element color domain under three-element closure.
2. The exact local ordered-pair identity with coefficients 2, 2, and 10.
3. The equivalence between at least six ordered equal-color pairs and all four faces having one color.
4. The equivalence between four ordered pairs and the genuine `(2,2)` fiber pattern.
5. The possible ordered-pair values `0`, `2`, `4`, and `12`.
6. Summation of the local identity over an arbitrary indexed family of four-element face sets.
7. Two explicit expanded target guards and axiom-print commands.

**The current exact revision passed Lean and all eight declared axiom checks in [run 46361402765](https://github.com/tharunekam/open-math-agents/actions/runs/46361402765).** Five earlier compiler attempts failed as recorded below. The first source, SHA256 `bd3c30923b8c9494230d067ae3472cdf6ca97e486098e23e5bd0cf3df0252c40`, failed in [job 141625400663](https://github.com/tharunekam/open-math-agents/actions/runs/46351355743/job/141625400663). Its log identified a simplifier reversal between `Finset.card_filter` and `Finset.sum_boole`, plus a decidability-instance mismatch in the expanded local-count guard. Disabling the reverse rewrite removed the cycle warnings but did not complete the proof. The second source, SHA256 `79d03deaafd9a46db9fc8b10d312705d8c94d490c6fff257ce982d686d4c3c41`, again reached the simplifier recursion limit and retained the guard mismatch in [job 141630322500](https://github.com/tharunekam/open-math-agents/actions/runs/46352929512/job/141630322500).

The third source, SHA256 `3cc58f790febb9fc49e5f0660d163c1fffcbf6d29c1732ceb01334da34bc7dd7`, separated the proof into bounded steps. A private `orderedPairCount_rows` lemma uses `card_filter` once to convert the product count into a sum of filtered row cardinalities. The classification computes the four finite rows with `Finset.filter_insert` and `Finset.filter_singleton`; it never receives `card_filter` as a recursive rewrite. The universal closure hypothesis is cleared after extracting its four concrete consequences. Each forbidden `(3,1)` branch is discharged by an explicit contradiction, and all four conditional closure consequences are then cleared before finite simplification. The two finite-filter lemmas were checked in pinned `Mathlib/Data/Finset/Basic.lean`, blob `5e032bdacc7bb393d7396b783453ba7b6cb59394`. [Job 141635188860](https://github.com/tharunekam/open-math-agents/actions/runs/46354456999/job/141635188860) no longer reported recursion-limit failure, but the finite classification exhausted the default 200,000-heartbeat budget. The current revision simplifies inconsistent equality cases before expanding finite counts and raises only this theorem's heartbeat budget to 1,000,000. It does not change a recursion limit or use an unbounded budget.

The third-pass expanded guard split its three propositions into eight cases, but its log showed that positive quantified hypotheses did not eliminate all conditionals. The current guard instead transports the candidate equality explicitly. A private `indicator_congr` lemma proves equality of the two numeric indicators from a propositional equivalence by direct `if_pos` and `if_neg` rewrites. Addition and multiplication congruences carry those indicator equalities into the exact expanded target. For `TwoTwo`, the equivalence compares the inner filtered finite sets by membership and transports their cardinalities, so it does not require identical decidability instances. The outer pair count is also transported through finite-set extensionality. The expanded specification remains unchanged.

The fourth source, SHA256 `f325dfa03f618bf48335a2c796e2a15bf16f2f1168a2ab72e3ca74f9395abaa9`, was checked in [job 141639405329](https://github.com/tharunekam/open-math-agents/actions/runs/46355777047/job/141639405329). It had no heartbeat, recursion-limit, or expanded-guard mismatch error. Four classification goals remained: the all-equal predicate and the three two-pair predicates still quantified over membership in the four named elements. The current revision explicitly introduces the first quantified point and splits its four membership alternatives, then does the same for the second quantified point in the remaining all-equal case. No theorem type, guard type, or previously repaired proof step was changed. At that point the revised proof still awaited successful compilation. The later exact-byte success is recorded below; the mathematical explanation by itself was not compiler evidence.

The fifth source, SHA256 `be4efe40c26e0fafab2d0640611ea8c67343055cced2cd87851d77c50f5cee0d`, reached one remaining tactic-control failure: `W08Multiplicity.lean:110:45: simp_all made no progress`. The first membership split can leave an all-equal goal unchanged until the subsequent second-point split, so its intermediate simplifier must permit no progress. The current revision adds only `try ` before that first `simp_all [eq_comm]`; the final second-point solver remains strict. The complete fifth-pass evidence is preserved in the hosted evidence directory. No theorem specification or other source tactic changed in this repair.

Checked source: 10,939 bytes, SHA256 `07e7e745b705c852c1060d4e304783da5d6cdb32c58c5d144fa5fb6d3e1fb6c5`, with eight root-qualified axiom reports. [Job 141657146185](https://github.com/tharunekam/open-math-agents/actions/runs/46361402765/job/141657146185) compiled this exact revision successfully in 24.073 seconds using pinned Lean 4.33.1 and Mathlib. Every report used only `propext`, `Classical.choice`, and `Quot.sound`; the fresh compiled output has SHA256 `cf50d22e3a0374833c55587750392f26f30dac9d6e0471314fb93b3b4808baf6`. The artifact digest, all twelve requested source hashes, and successful compiled outputs were independently read back and checked by the coordinator. Exact logs and the receipt are preserved under `hosted/evidence/46361402765/`.

This establishes only the named generic multiplicity statements. The complete run remained incomplete because the aggregation guards and face-closure module failed; geometric consumers did not run. No catalogue obligation, whole conjecture, official submission, or second independent kernel invocation is claimed.

## Exact local assumptions and mathematical proof

Let `F` be a four-element set and `color : F → K` a coloring into an arbitrary type. The new source works with a function on the ambient type and a finite restricted domain, so no finiteness assumption on `K` is required.

The explicit `ThreeClosed` assumption says:

> If three distinct elements `a,b,c` of `F` have the same color, every element of `F` has that color.

This is precisely the additional closure needed to exclude the `(3,1)` pattern. It does not assume the desired pair count or the geometric existence target.

The source defines:

- `OrderedPairCount F color`: the number of ordered pairs of distinct elements of `F` with equal colors.
- `Bad F color`: failure of injectivity of the coloring on `F`.
- `TwoTwo F color`: every element's color fiber within `F` has cardinality two.
- `AllEqual F color`: all elements of `F` have one color.

`TwoTwo` is deliberately structural. It does not define the `(2,2)` pattern by the equation `OrderedPairCount=4`; that equation is a theorem derived from the classification.

Every partition of four elements into color fibers has type `(1,1,1,1)`, `(2,1,1)`, `(2,2)`, `(3,1)`, or `(4)`. `ThreeClosed` excludes `(3,1)`. A color fiber of size `m` supplies `m(m-1)` ordered distinct pairs. The surviving cases are therefore:

| Fiber pattern | Ordered pair count | Bad | TwoTwo | AllEqual |
|---|---:|---|---|---|
| `(1,1,1,1)` | 0 | false | false | false |
| `(2,1,1)` | 2 | true | false | false |
| `(2,2)` | 4 | true | true | false |
| `(4)` | 12 | true | false | true |

Writing `[P]` for the indicator of a proposition, this proves

\[
\operatorname{OrderedPairCount}(F)
=2[\operatorname{Bad}(F)]
 +2[\operatorname{TwoTwo}(F)]
 +10[\operatorname{AllEqual}(F)].
\]

It also proves `6 ≤ OrderedPairCount F` if and only if `AllEqual F`.

The Lean draft implements this as a universal case split on the six color equalities among four named elements. Four explicit contradictions from `ThreeClosed` exclude each possible location of the singleton in `(3,1)`. After those closure facts are removed from the simplifier context, the remaining computation evaluates four finite filtered rows and the independent structural predicates. The case split ranges over equality propositions of arbitrary colors; it is not a bounded numeric test or an assumption that there are only four possible colors.

## Instantiation by faces of a geometric four-set

For a four-set `Q`, use `F Q = Q.powersetCard 3`. Since `Q.card=4`, the face set has cardinality `choose 4 3 = 4` by `Finset.card_powersetCard`.

To supply `ThreeClosed (F Q) color` in the planar application, retain all of the following inputs:

1. `Q ⊆ X` and `Q.card=4`.
2. General position of `X`.
3. The pinned radius-coloring equivalence for every three-element subset of `X`.
4. The pinned `Erdos827Fan.complete_block` theorem.

Given three distinct faces of `Q`, their common vertex and the other three distinct vertices identify the faces as `{a,b,c}`, `{a,b,d}`, and `{a,c,d}` after relabeling. Their common color gives three instances of `OnCircleOfRadius` at one radius. `complete_block` supplies `{b,c,d}` at the same radius. Radius-coloring equivalence then returns equality of the fourth color. Any of the already selected three faces trivially has that color as well, giving the quantified closure statement.

The geometric construction of this closure proof is not included in the generic file. In particular, no claim is made that arbitrary face colorings satisfy it. The earlier exhaustive pattern table's 48 labeled `(3,1)` assignments illustrate exactly the excluded case, not counterexamples to the conditional theorem.

## Exact global aggregation route

Let

\[
\mathcal G=\{(s,t):s,t\in X^{(3)},\ s\ne t,\ c(s)=c(t),\ |s\cap t|=2\},
\]

and let `A=|G|`. Send each ordered pair to `u(s,t)=s∪t`.

### Step A: the union lies in `X.powersetCard 4`

Both faces have size three and their intersection has size two. The identity
`Finset.card_union_add_card_inter` gives `|(s∪t)|=4`. Their union is contained in `X`. This is exactly the `maps` proof already used by the pinned `OMA.DenseMany.adj_lower` and `OMA.FanCount.adj_lower4`.

### Step B: identify each fiber as a local pair set, with equality

For `Q ∈ X.powersetCard 4`, prove the finset equality

```lean
G.filter (fun x => x.1 ∪ x.2 = Q) =
  ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
    (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1))
```

For the left-to-right inclusion, union equality gives `x.1 ⊆ Q` and `x.2 ⊆ Q`; their cardinalities, distinctness, and color equality are inherited from membership in `G`.

For the right-to-left inclusion, the existing `OMA.DenseMany.two_faces` gives both `(x.1 ∩ x.2).card=2` and `x.1 ∪ x.2=Q`. The face subsets of `Q` become subsets of `X` by transitivity. The pinned `adj_lower4` proof already writes this direction as its local-to-global inclusion `fp`; the reverse direction is the additional equality step needed for an exact identity.

This is a fiber equality, not a choice of a block for each pair. Every pair has exactly one union by equality of finsets, so no duplicate contribution appears.

### Step C: use the existing fiberwise cardinality theorem

With the `maps` hypothesis from Step A, `Finset.card_eq_sum_card_fiberwise` yields

\[
A=\sum_{Q\in X^{(4)}}
 \left|\{x\in\mathcal G:u(x)=Q\}\right|
=\sum_{Q\in X^{(4)}}\operatorname{OrderedPairCount}(Q^{(3)},c).
\]

Use Step B to rewrite each summand. This is the same pinned summation mechanism already used in `adj_lower`; no new counting convention is needed.

### Step D: sum the new local identity

Define `D`, `D22`, and `D4` by filtering `X.powersetCard 4` respectively with `Bad`, `TwoTwo`, and `AllEqual` on the three-face set. Put `d=|D|`, `d22=|D22|`, and `d4=|D4|`.

Instantiate the draft's `sum_local_count_identity` with

```lean
I := X.powersetCard 4
F := fun Q => Q.powersetCard 3
```

and with the four-face cardinality and closure inputs. Combining its conclusion with Step C gives exactly

\[
A=2d+2d_{22}+10d_4.
\]

The source's `d3` condition is a fiber cardinality of at least six. By Step B and `six_le_iff_all_equal`, its filtered family equals `D4` element by element. Therefore the resulting cardinalities satisfy `d3=d4`.

## Remaining formal boundary

The finite color classification and its indexed summation are new proof source in this file. The concrete union-fiber equality and the geometric closure instantiation are an exact, source-aligned integration route, not formal declarations already completed by this artifact. The separate tightened `tri_bound` work has different ownership and is not duplicated here.

After compiling the saved bytes, inspect the actual axiom reports for the six public results and the two expanded guards. A successful helper check would establish these conditional finite results only. It would not establish a planar realization, the rich-radius residual, the universal 37-point theorem, a free catalogue target, or an accepted submission.
