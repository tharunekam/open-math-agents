# Independent review: concrete iterated affine-container family

## Verdict and frozen identities

**Pass ordinary mathematics and source review only. No concrete source correction is requested.** Both source artifacts remain unchanged.

| Artifact | SHA-256 | Bytes |
| --- | --- | ---: |
| `IteratedAffineContainers.inc` | `27d0e01f052541741fe17aedf7a474f28eab72f234f69e91ed3df6ded2db78a7` | 6,978 |
| `IteratedAffineContainers.lean` | `d450c676c8bb1aba3a90932e93ec6bd2aef5895bde07459da2ded5474a0c343d` | 109,419 |

The independent review covers all ten new theorem bodies, all five instance proofs, seven definitions, three abbreviations, and their exact uses of the pinned canonical-affine, wreath, and factorization-count interfaces. The bundle contains 147 public theorems and six private supporting theorems, including those inherited bodies.

The new extension was authored by `/root/counting_formalization`; this review is by `/root/repository_scope_audit`. The reviewer authored the inherited wreath helper and an earlier inherited linear-cardinality component. Accordingly this is an independent review of the new extension and composition, not a fresh independent proof review of all 147 copied declarations. The wreath input has its own separate independent review.

There was no Lean execution, kernel validation, or actual axiom audit. The exact bundle passes the unchanged adapter's lexical source policy. The source is a complete candidate with proof bodies, not a compiled result.

## Actual index and action domain

`Chain n` is the concrete subtype

```lean
{l : List ℕ // (∀ q ∈ l, 2 ≤ q) ∧ l.prod = n}.
```

`Choices l` is the dependent tuple that chooses one actual `CanonicalAffineFamily.Index q` for each entry `q` of the chain. In particular it does not range over arbitrary soluble subgroups or assume that a desired containing group has already been chosen.

The domain is fixed by the chain:

```lean
Space [] = PUnit
Space (q :: l) = Fin q × Space l.
```

This gives a fixed right association for every product. The five finite instances have concrete routes: induction proves `Space l` finite; an injection into bounded positive lists proves `Chain n` finite; the previously proved finite dependent-choice lemma proves `Choices l` finite; a finite dependent sum proves `Index n` finite; and a proved surjection from that index proves the actual range family finite.

`space_card` proves `Nat.card (Space l) = l.prod` by the product-cardinality identity, including the nil value `1`. Thus the trailing `PUnit` is intentional and does not add a numerical degree factor.

## The recursive builder constructs the intended wreaths

For an empty chain, `iterated` is the actual top subgroup of the permutation group of `PUnit`. This group has one permutation. For a nonempty chain,

\[
W(q::l,(a,c))
 = \operatorname{wreath}(\operatorname{CanonicalContainer}(q,a),W(l,c)).
\]

The local factor acts on `Fin q`, and the top factor acts on `Space l`. This matches the fixed right-associated domain and the frozen wreath action's input-block indexing convention. The tuple projections `c.1` and `c.2` reduce to the appropriate factor index and remaining tuple through the already-defined dependent `Choices` recursion. The recursive call is on the structurally smaller list.

No subgroup law or wreath-solvability conclusion is assumed in this new builder. It uses the exact previously constructed concrete wreath subgroup.

`iterated_isSolvable` proves the nil case directly from commutativity of the singleton permutation group. The cons case installs the actual solvable instances for the canonical local container and the recursively constructed top container, then applies the proved finite-top wreath theorem. `space_finite l` supplies the necessary finite top domain. No unsupported infinite-product solvability assertion is used.

`iterated_transitive` proves the nil case by the identity permutation and the fact that all points of `PUnit` are equal. Its cons case combines the actual canonical local transitivity theorem with the recursive top transitivity theorem. This yields transitivity of the full built wreath, not just transitivity of a subgroup embedded in it.

These two statements are valid for arbitrary lists and any supplied choice tuple. If a list contains a degree with no canonical index, its choice type is empty; the quantified property is then valid without creating an artificial container at that degree.

## Counting the actual construction

`chainToPositive` retains the underlying list and proves that its entries are positive and its sum is at most `n`. The latter follows from

\[
\sum l\le\prod l=n
\]

for entries at least two. It includes the empty list, where `0≤1`. Equality of the injected subtype values recovers equality of the original underlying lists, proving `chainToPositive_injective`. This supplies an explicit finite-index argument.

The previously proved chain cardinal theorem has precisely the same subtype predicate as `Chain n`, so its bound applies without an additional counting assumption:

\[
|\operatorname{Chain}(n)|\le2^n.
\]

The canonical affine index bound gives

\[
|\operatorname{CanonicalIndex}(q)|\le2^{64q}.
\]

The dependent-family theorem therefore bounds each chain's factor choices by the exponent of its degree sum, then bounds the full chain-and-choice dependent sum by

\[
|\operatorname{Index}(n)|
\le 2^n\,2^{64n}=2^{65n}.
\]

The source invokes that theorem with the concrete list map `l ↦ l.1`, constant `64`, the established chain bound, the canonical factor bound, the chain's entry lower bounds, and the proved sum bound. The numeric expression `(64+1)*n` in the helper conclusion reduces to `65*n`.

`label` fixes one equivalence `Space l.1 ≃ Fin n` from the proven cardinal identity. This label depends only on the chain, not even on its factor choices. It is a definition rather than an additional enumeration parameter. Consequently no permutation, ordering, or label factor is added to the count.

`container n i` is the actual image of the built wreath subgroup under the coordinate homomorphism determined by the inverse label. `family n` is the actual range of this map. `family_finite` explicitly constructs a surjection from `Index n` onto that range, and `card_family_le` uses the range-cardinality bound. These are genuine finite-family statements, not a potentially vacuous use of `Nat.card` on an infinite type.

Duplicate construction choices could produce the same subgroup; the range bound correctly permits that and never assumes injectivity of the builder.

## Relabelling and member properties

`container_isSolvable` transfers the actual `iterated_isSolvable` result through the already proved subgroup-map surjection. Its coordinate map has the intended direction: a permutation of `Space l` becomes a permutation of `Fin n` by applying the inverse label before the permutation and the label afterward.

The transitivity proof likewise takes an actual group element sending `label.symm x` to `label.symm y`, maps its subgroup witness, and reduces the resulting action equation to the label inverse law. The map-membership witness has the correct equality orientation.

`family_properties` eliminates a range-membership witness and combines those two results. Thus every actual family member is a soluble transitive permutation group on the fixed labelled set.

## Boundary cases and the next coverage interface

`emptyIndex` supplies an actual index at degree one, consisting of the empty chain and its `PUnit` choice. Its built permutation group is the singleton group, and the relabelled action is the intended one-point container.

`index_zero_empty` proves that no allowed chain has product zero. In the nil branch the product equality would assert `1=0`; in the cons branch the already-proved sum/product inequality gives `q+l.sum≤0` despite `q≥2`. The contradiction is valid without a separate nonzero-product API.

**The future coverage theorem must keep its nonempty-domain or positive-degree premise explicit.** The pointwise transitivity predicate is vacuously true on an empty domain, whereas this construction's degree-zero index and family are empty. If the intended final coverage statement includes degree zero, it needs an additional zero-degree container. This is not a false claim or missing premise in the reviewed source: the source asserts no universal coverage theorem. The condition was sent directly to the coverage author.

For positive degree, the builder and its fixed labels supply the expected target interface for the forthcoming induction. That induction must still derive a suitable primitive bottom factor, recursively cover the quotient group, transport both coordinate systems consistently, and prove actual containment in the built wreath. The present count does not assume any of those coverage conclusions.

## Exact body assembly and dependency scope

The three exact copied inputs were rehashed:

| Input | SHA-256 |
| --- | --- |
| Canonical affine family | `8e1d3b6fc9b770792bfe7ee8b13b91dd8f176ad38b5f614cd2fcb4361a9eb82f` |
| Concrete wreath action | `291eb746fce100586830388f0313394fd85f80675b3f8112f4c6e8c6ca8c65d2` |
| Factorization-chain count | `a4277d148c8384f2e61b97e1c3dafc0ff329ca730666f3ecbe756e9322f5830f` |

Each body occurs exactly once after removing only its initial `import Mathlib` line. The extension occurs exactly once. The reviewer independently reproduced the bundle concatenation without executing the builder script; all 109,419 bytes match. The bundle has one `import Mathlib`.

`BYTE_AND_POLICY_CHECK.json` binds the exact source identities, Git blob computations, all three input hashes, body occurrence counts, full reconstruction, declaration counts, and policy result. The unchanged policy adapter SHA-256 is `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`.

All source inputs are local generated work/source copies for the sole permitted `tharunekam/open-math-agents` repository. This review made no remote read or write. No source, current verification request, guard, or prior review was changed, and no novelty claim is made.

## Remaining elaboration checks

Actual Lean execution must still check the dependent pattern matching in `iterated`, definition reduction of `Choices` and `Space` in the inductive branches, finite-instance inference for the tail domain and dependent index, subtype coercions in subgroup-map membership, and the finite-label cardinal conversions. The prime-field and wreath APIs are inherited from the separately reviewed inputs and remain subject to their recorded pinned-runtime checks.

No concrete issue in these expressions was found by this source review. The exact frozen identities above are the final reviewed source identities; no replacement hash is required.
