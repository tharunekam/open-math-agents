# Nineteen-point saturation and identical apex row palettes

## Status and scope

W08NineteenSaturation.lean is **kernel checked in hosted pass thirteen**, including all nineteen expected allowed-dependency reports. The first source was rejected after concrete elaboration and parsing errors; the exact repaired source below was subsequently accepted. This is a conditional finite combinatorial result under the primitive assumptions stated here, not a catalogue-proof claim.

Current source: 684 lines, 31,595 bytes, SHA-256 e0b3e8087e055407016f855741ecdd375faf016aabcdf95587d29f52a9053faf.

This module formalizes the finite counting and equality stage of W08ConicBranch-notes.md. It does not prove a circumradius formula, normalize a conic, or establish the existence of a rainbow set in an arbitrary planar configuration. Its sole import is Mathlib.

All work is confined to the public tharunekam/open-math-agents recovery source. No existing geometry, aggregate, fan, worker, or catalogue file is changed by this module.

## Primitive hypotheses

The main saturation theorems take:

- a finite set X with cardinality 19;
- a function c from finite point sets to an arbitrary color type, with decidable equality on points and colors;
- injectivity of c on the triangular faces of every four-subset of X;
- failure of injectivity on the triangular faces of every five-subset of X.

The last two assumptions are spelled out as:

~~~lean
rainbow4 :
  ∀ Q ⊆ X, Q.card = 4 →
    Set.InjOn c (Q.powersetCard 3 : Set (Finset α))

no5 :
  ∀ Y ⊆ X, Y.card = 5 →
    ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
~~~

They impose no geometric structure, ordering, numerical color formula, global palette, matching saturation, or constant row-sum premise. Matching saturation and the row-sum conclusion are derived. The coloring is the same supplied function throughout every count and theorem.

The numerical color type is needed only for the final squared-row specialization. All preceding counting, matching, palette, and weighted-sum results allow an arbitrary color type.

## Exact counted objects

| Definition | Object |
|---|---|
| Triangles X a | Three-subsets of X containing apex a |
| TriangleClass X c a r | Members of Triangles X a colored r |
| LinkClass X c a r | Two-subsets B of X.erase a with c (insert a B) = r |
| Palette X c a | Image of Triangles X a under c |
| Collisions X c | Ordered pairs of distinct equally colored three-subsets of X with intersection of cardinality one |

The link class is a family of actual two-element vertex sets. It does not count ordered endpoints or labeling witnesses. Inserting the apex and erasing it are proved to give a bijection between a link class and its triangle class.

The collision count is ordered. A collision between triangles T and U contributes both (T,U) and (U,T). This convention accounts for the factor two in the exact count 23,256 = 2 * choose(19,5).

## Why each color class is a matching of size at most nine

Distinct three-subsets have intersection of cardinality at most two. If distinct equally colored triangles shared two vertices, their union would be a four-set. Injectivity on the four triangular faces of that union would force the triangles to coincide, a contradiction. This proves equal_color_inter_le_one.

Fix an apex a, a color r, and a second point b distinct from a. At most one triangle in the apex's color class contains b: two such triangles would share both a and b. Consequently, after erasing a, the corresponding link edges are pairwise disjoint.

The proof establishes the exact degree sum

~~~text
sum over b in X.erase a of
  number of color-r triangles containing b
= 2 * card(TriangleClass X c a r).
~~~

Every triangle in the class contributes exactly its two non-apex vertices. Each of the eighteen available vertices contributes at most one. Thus

~~~text
2 * card(TriangleClass X c a r) ≤ 18,
~~~

and triangle_class_le_nine follows.

This cap uses cardinality 19 and the rainbow-four condition. The no-rainbow-five assumption is needed only for the saturation lower bound.

## Global ordered collision saturation

### Lower bound from five-sets

Every five-subset contains two distinct equally colored triangles, by no5. Their intersection cannot contain two points by the rainbow-four condition, and cannot be empty because their total cardinality is six inside a five-set. Their intersection therefore has cardinality one, and their union is exactly that five-set.

The map sending an ordered collision to the union of its triangles lands in X.powersetCard 5. Each five-set's fiber has at least the two distinct orientations of one collision. Finset fiberwise counting gives

~~~text
23,256 = 2 * choose(19,5) ≤ card(Collisions X c).
~~~

No uniqueness of a collision inside a five-set is assumed. Extra collisions would increase the relevant fiber count.

### Upper bound from apex classes

For each apex a and each triangle T through it, the partners of T are the other triangles in its color class:

~~~lean
(TriangleClass X c a (c T)).erase T
~~~

There are at most eight partners, because the class has at most nine members and includes T.

There are exactly choose(18,2) = 153 triangles at each apex. Hence the total ordered-partner sum is at most

~~~text
19 * 153 * 8 = 23,256.
~~~

Every ordered collision contributes to this sum at its unique common vertex. The source proves the needed inequality from the collision count to the partner sum by exchanging the order of two finite counts. It does not assume the existence or uniqueness of a radius or a geometric triangle center.

Combining the lower and upper bounds forces both quantities to equal 23,256. These are the conclusions of partner_sum_eq and collision_count_eq.

### Equality forces every occupied class to saturate

Each apex partner sum is at most 1,224, and the global sum equals 19 * 1224. Equality in the finite sum of these pointwise inequalities forces the bound to be attained at every apex.

At an apex, each triangle has at most eight partners, and the local sum equals 153 * 8. Equality again forces every triangle to have exactly eight partners. Since the triangle belongs to its own class, its class has exactly nine members.

The proof uses the ordinary finite-sum equality principle Finset.sum_eq_sum_iff_of_le. There is no saturation or equality-case assumption in the public hypotheses.

## Perfect matching conclusion

For a nonempty color class, triangle_class_eq_nine establishes cardinality nine. Its degree sum on the eighteen non-apex vertices is therefore eighteen. Each vertex degree is at most one, so equality forces every degree to equal one.

The theorem triangle_class_perfect expresses this as unique membership. Transferring through the exact insert/erase bijection gives:

~~~lean
link_class_eq_nine ... :
  (LinkClass X c a r).card = 9

link_class_perfect ... :
  ∃! B : Finset α, B ∈ LinkClass X c a r ∧ b ∈ B
~~~

Here a belongs to X, the class is nonempty, and b belongs to X.erase a. Thus every nonempty link color class is a perfect matching on precisely the eighteen other vertices.

The nonempty-class hypothesis only selects a color that actually occurs at that apex. It supplies no size or covering conclusion.

## Identical row palettes

Fix an apex a and another vertex b. The row is the set of seventeen remaining choices

~~~lean
(X.erase a).erase b
~~~

with color map

~~~lean
fun z => c ({a, b, z} : Finset α).
~~~

The theorem row_color_injective follows from the rainbow-four condition: two triangles in this row share the fixed edge {a,b}, so equal colors force the third vertices to coincide.

For any color occurring at the apex, the class is a perfect matching. Its unique edge through b supplies exactly one third vertex in this row. Thus the row color map is also onto the apex's entire palette. This proves row_palette_eq.

The injective row contains seventeen vertices, so palette_card_seventeen gives exactly seventeen colors at the fixed apex. Every row lists each of these colors once.

The module does not claim that different apexes have identical palettes. The common palette and row-sum statements concern one fixed apex at a time.

## Row sums and the quartic interface

For any additive commutative monoid γ and weight function from colors to γ, row_sum_eq_palette proves

~~~lean
(∑ z ∈ (X.erase a).erase b, weight (c {a,b,z}))
  = ∑ r ∈ Palette X c a, weight r.
~~~

Its right-hand side is independent of b. This is a direct reindexing by the established row bijection.

With real colors and weight r squared, the exported interface is:

~~~lean
W08NineteenSaturation.squared_row_sum_constant
  (X : Finset α) (c : Finset α → ℝ)
  (hX : X.card = 19)
  (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
    Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
  (no5 : ∀ Y ⊆ X, Y.card = 5 →
    ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
  {a : α} (ha : a ∈ X) :
  ∃ C : ℝ, ∀ b ∈ X.erase a,
    (∑ z ∈ (X.erase a).erase b, (c {a,b,z}) ^ 2) = C
~~~

A geometric adapter can instantiate this with an actual circumradius coloring after proving the primitive rainbow-four and no-rainbow-five hypotheses on its chosen branch. The algebraic row-sum/quartic contradiction remains a separate theorem and must retain the exact parameterization, nonzero parameters, and distinct squared parameters.

## Provenance and minimal dependencies

The only import is Mathlib. The expected pinned project runtime uses Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474.

The private exchange and card_filter_prod proofs, and the structure of the collision-union and partner-count arguments, adapt finite counting patterns in this fork's original R3 reduction:

- Project commit: 9022c04362ddea54f83818720ab39cf3251986c7.
- Path: reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean.
- Git blob: c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3.

[Exact project source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean). Original counting credits are @bnb9001, Marcus Buffett (#4926), and @lettucrisp (#25886).

The nineteen-point constants, class-degree cap, saturation deduction, exact perfect matching translation, row-palette theorem, and weighted row-sum interface are recovery additions. The source does not import the original reduction or any OMA.solution, catalogue target, geometry module, or one-dense-radius specialization.

Pinned Mathlib APIs inspected for this implementation include:

- Finset.card_eq_sum_card_fiberwise and Finset.sum_image, in [finite big operators](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean).
- Finset.sum_eq_sum_iff_of_le, generated by to_additive in [ordered finite big operators](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Order/BigOperators/Group/Finset.lean).
- Finset.card_filter_powersetCard_subset, in [finite powersets](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Powerset.lean).
- Cardinality, bijection, and unique-member lemmas in [finite cardinalities](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Card.lean).

## Expanded guards and required reports

The four guard declarations independently spell out:

1. Both ordered collision and partner counts, each equal to 23,256.
2. The literal two-subset color class, its size nine, and unique coverage of every non-apex vertex.
3. The literal row color map, its injectivity, equality to the full apex color image, and palette size seventeen.
4. The real squared-row sum constant, with no candidate count or palette definition in its conclusion.

All guards retain the primitive cardinality, rainbow-four, and no-rainbow-five hypotheses. No local Classical override is introduced when forming counted filters.

The source requests reports for fifteen substantive declarations and four guards:

~~~text
W08NineteenSaturation.equal_color_inter_le_one
W08NineteenSaturation.triangle_class_le_nine
W08NineteenSaturation.collision_lower
W08NineteenSaturation.partner_sum_eq
W08NineteenSaturation.triangle_class_eq_nine
W08NineteenSaturation.triangle_class_perfect
W08NineteenSaturation.link_class_card
W08NineteenSaturation.link_class_eq_nine
W08NineteenSaturation.link_class_perfect
W08NineteenSaturation.row_color_injective
W08NineteenSaturation.row_palette_eq
W08NineteenSaturation.palette_card_seventeen
W08NineteenSaturation.row_sum_eq_palette
W08NineteenSaturation.squared_row_sum_constant
W08NineteenSaturation.collision_count_eq
W08NineteenSaturationGuards.collision_counts_explicit
W08NineteenSaturationGuards.link_saturation_explicit
W08NineteenSaturationGuards.row_palette_explicit
W08NineteenSaturationGuards.squared_row_sum_explicit
~~~

The source contains no admissions, new axioms, unsafe declarations, or native-decision shortcuts. A delimiter check found and corrected a missing closing parenthesis in the final palette guard before this freeze; the complete source is now balanced. A bounded independent read of the collision lower bound, count transfer, and equality saturation found no concrete mathematical defect. That review paused for higher-priority actual compiler repairs elsewhere and is not a full elaboration review. These source checks do not replace the actual compiler and allowed-axiom reports. No catalogue verdict or completed Erdős problem is claimed.

## Actual pass-eleven diagnostic and repair

[Hosted run `46368537829`](https://github.com/tharunekam/open-math-agents/actions/runs/46368537829), at review commit `21dfaea118ed29d960890370fcafc844e597f962`, checked the original source SHA-256 `0690be3567097d61b98ca5abecdb7638c79bb351b5856bc632688ce9105adaf8`. The verified log SHA-256 is `0ae8a66b39039808f65384699562c7d5eb0b5c9595c38245863ab391517f3d6b`. It reports three underlying problems:

1. In the reversed collision orientation, the inequality extracted from negated injectivity was inferred as the function `T = U → False`, so field syntax `hne.symm` did not select inequality symmetry. The repair uses the explicit function taking a reversed equality to `hne` applied to its symmetry.
2. The partner-count proof could not rewrite the concrete product-filter cardinality using the generic curried `card_filter_prod` statement. The repair retains the same finite-sum argument but states its intermediate sum explicitly and proves the product equality directly by `Finset.card_filter` and `Finset.sum_product`. This avoids the failed higher-order/decision-instance match.
3. The binding name `local` is a Lean keyword. It is renamed `hlocal`, with the subsequent equality named `hlocal'`. The parse errors also caused an unresolved metavariable at the preceding local proof boundary.

The entire expanded-guard namespace, all nineteen public theorem specifications, and all nineteen report commands are unchanged. The repair changes only the diagnosed proof steps and local identifier. It preserves the ordered factor two, the 23,256 total, the nine-edge saturation conclusion, the exact matching and palette domains, and the single supplied coloring.

The failed run contains allowed reports for the independently elaborated intersection cap, class cap, link-cardinality bijection, and row injectivity. Other reports transitively include the recovery axiom `sorryAx`, and the checker correctly rejects the whole module. The repaired source and its dependent conditional obstruction were subsequently accepted in pass thirteen, as recorded below. The failed pass-eleven bytes and their recovery-axiom reports remain distinct from that success.

## Actual pass-thirteen success

[Hosted run `46370507797`](https://github.com/tharunekam/open-math-agents/actions/runs/46370507797), at review commit `a1a94fb238894fbb76ead73fcea8703bec8f8f09`, compiled the repaired source SHA-256 `e0b3e8087e055407016f855741ecdd375faf016aabcdf95587d29f52a9053faf` with exit code 0. The check record reports `source_unchanged: true`, no timeout, and `status: kernel_checked`. The frozen local source matches the artifact's source bytes exactly.

All nineteen requested declarations and guards report only `propext`, `Classical.choice`, and `Quot.sound`. There are no elaboration errors or forbidden dependencies. The log contains only nonfatal unused-section-variable and unused-simplifier-argument warnings. The source remains unchanged after acceptance.

The verified log SHA-256 is `bc6fb346552d6e9fdb5cdf45e7439c5784f6ed76169fce4702e0555c917717d6`; the produced `W08NineteenSaturation.olean` SHA-256 is `e8daa1f0fe7d7b4a91ea21cc02d9a1f78738f7f16c8eb742d18ec5de91cd6ae4`. Both were recomputed locally and match the exact check record. The coordinator verified the artifact ZIP SHA-256 `bea335b4a056c4ce94b5eee9d0cb74d916642675857f2fc1fdd846a7fe6c64ec`.

The complete three-module profile was also accepted, with 33 reports across this finite saturation helper, the separate quartic row helper, and their conditional obstruction. This does not discharge the actual conic normalization, circle-radius formula, or geometric rainbow-four premises required to apply the obstruction to a planar configuration. The final artifact explicitly records `catalog_obligation_closed: false`.
