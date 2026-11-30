# Concrete iterated affine containers and recursive transitive coverage

## Outcome and review status

This package now constructs an actual finite family of soluble transitive permutation groups of degree `n`, proves its cardinality is at most `2^(65*n)`, and proves that every nonempty finite transitive soluble permutation action of that degree is contained in one family member after one change of coordinates.

Both components have passed independent ordinary-mathematics/source review without a requested correction:

- The 10-theorem, 5-instance builder/counting extension was reviewed by `/root/repository_scope_audit`. The exact record is `../resume2-iterated-review/REVIEW.json`, SHA256 `e0f63a55a958153a048bf4821fedb9625e84df8f114d79264c2b48460ea34229`.
- The 11-theorem recursive coverage extension was reviewed by `/root`. The exact record is `../resume2-coverage-review/REVIEW.json`, SHA256 `e90dc82608be072347d6e90b6d5fc98da60dc243208cfc042d9cfba7b748dc7d`.

The reviewers' authorship of some inherited dependencies is disclosed in their reports. Their independent reviews concern the new extension authored here; inherited source reviews remain separately attributed.

**No Lean compiler, kernel, or actual axiom result has been obtained for these candidates.** Every proof body is present; exact source assembly and lexical checks pass. Independent source review is not pinned-runtime validation. No existing verification request or frozen source was changed.

| Complete candidate | SHA256 | Bytes / lines |
|---|---|---|
| `IteratedAffineContainers.lean` | `d450c676c8bb1aba3a90932e93ec6bd2aef5895bde07459da2ded5474a0c343d` | 109,419 / 2,774 |
| `TransitiveContainerCoverage.lean` | `d89905b8fe3d0baa9c559ab47c1ac6e1e9f1f46611c8f894d37d9d88ee23a41c` | 148,143 / 3,661 |

The new source bodies are separately preserved as `IteratedAffineContainers.inc` (SHA256 `27d0e01f052541741fe17aedf7a474f28eab72f234f69e91ed3df6ded2db78a7`) and `TransitiveContainerCoverage.inc` (SHA256 `72630ca39c99866c2ab057d396c1750c3b3b60e08faaaaacba83d1b04ee58c41`). These are assembly fragments, not standalone Lean inputs.

## The concrete index and group builder

`Chain n` is the subtype of ordered lists of natural numbers whose entries are all at least two and whose product is `n`. The empty list has product one. For a list `l`, `Choices l` is an actual tuple containing one `CanonicalAffineFamily.Index q` for each entry `q` of the list. Thus the index records only an ordered degree chain and its canonical affine factors.

The action domain is defined recursively:

```lean
Space []       = PUnit
Space (q :: l) = Fin q × Space l
```

It is associated to the right. Its cardinality is proved to equal `l.prod`. On the empty list the raw group is the full permutation group of `PUnit`, which is trivial. On `q :: l`, the raw group is the concrete wreath subgroup with the chosen canonical affine group on `Fin q` as its local factor and the recursively constructed group on `Space l` as its top factor.

The builder uses `ConcreteWreathAction.wreath`, whose carrier consists of the actual represented permutations. This is not an arbitrary set of subgroups, an assumed containing group, or an unanalysed subgroup closure.

Solubility is proved by induction on the list. The empty action is commutative by extensionality on the one-point domain. At a successor, the actual canonical affine factor is soluble, the induction supplies a soluble tail, and the finite tail domain supplies the hypothesis needed by the reviewed concrete wreath-solvability theorem. Transitivity is also proved by induction, using the canonical factor transitivity and the actual wreath transitivity theorem.

For each degree chain, the source fixes one equivalence `Space l ≃ Fin n`. The final labelled container is the image of the raw group under the associated conjugation homomorphism. Solubility follows from the proved soluble-image construction, and transitivity is transported explicitly. The fixed labelling depends on the chain; it is not an additional index choice.

`Index n` is the dependent sum over all chains of their actual tuples of affine choices. `family n` is the range of the concrete labelled builder. Finiteness of the chain type is proved by an injection into bounded positive lists, and finiteness of the choices and total index follows from the existing actual finite canonical indices. Finiteness of the family is also proved from a surjection from the index type.

## The exponential count

The canonical affine source supplies `Nat.card (CanonicalAffineFamily.Index q) ≤ 2^(64*q)`. For a fixed chain, the dependent tuple-count theorem therefore gives at most `2^(64*l.sum)` choices. Every chain has entries at least two, so its sum is at most its product `n`.

The already proved endpoint encoding bounds the number of ordered degree chains by `2^n`. The dependent-sum theorem now yields

\[
|\mathrm{Index}(n)|
\le 2^n\,2^{64n}=2^{65n}.
\]

Passing to the image of the actual builder cannot increase cardinality. Both `card_index_le` and `card_family_le` prove the resulting natural-number bounds. The count does not assume its own cardinality conclusion, does not require distinct indices to produce distinct groups, and does not count arbitrary choices of bases or final labels.

The chain set includes degrees that are not prime powers. Their canonical affine index may be empty, which only reduces the number of choice tuples. The proof does not assume every chain has an inhabited factor family.

## Coordinate lemmas for coverage

The coverage extension first proves that coordinate conjugation composes with equivalences in the expected order. Conjugating through an inverse labelling cancels. These identities establish an exact membership equivalence between a labelled subgroup and its original subgroup; it is proved by subgroup-map witnesses, not by an assumed inverse map on subgroup types.

`unlabel_coverage` applies this equivalence to the recursively constructed tail. `label_coverage` performs the final fixed labelling after a raw containment proof. Consequently a recursive coverage statement on a labelled `Fin k` tail can be used in the raw Cartesian domain needed for the next wreath step.

`product_coordinates_mem` is the central algebraic composition. Suppose the actual local group `P` is contained in `A` after coordinates `eP`, and the actual quotient group `Q` is contained in `B` after coordinates `eQ`. The original group has the explicit transporter equation supplied by `BlockSystemCoordinates`. A common local component acts on all points of one input block. Transporting that component through `eP` gives a member of `A`; transporting the top component through `eQ` gives a member of `B`. The two coordinate equations prove actual membership in `ConcreteWreathAction.wreath A B` after the single equivalence `(eP.prodCongr eQ).trans e`.

The proof applies injectivity of this total equivalence and cancels the inverse-coordinate pairs. The input-block convention agrees with the concrete wreath carrier. It never assumes the desired wreath membership or recursive coverage conclusion.

## Strong induction supplies arbitrary transitive coverage

`covers_transitive_of_card` performs strong induction on the original finite degree. Its domain hypothesis includes `Nonempty α`.

For a nontrivial domain, the reviewed minimal-block theorem derives an invariant non-diagonal relation, a nontrivial primitive soluble base-stabilizer image, and a soluble transitive quotient image. It also proves that the quotient degree is positive and strictly smaller, and that the product of the bottom and quotient degrees is the original degree.

The canonical affine coverage theorem gives an actual bottom index and coordinates for the primitive base action. The induction hypothesis applies to the actual quotient image at its strictly smaller degree. It returns an actual tail chain, its canonical choices, and labelled coverage. The unlabelling theorem moves this tail coverage to its raw iterated Cartesian domain.

Prepending the bottom degree to the returned tail chain gives a valid original-degree chain: its new head is at least two, the tail factors already satisfy that condition, and the degree product is proved from the minimal-block product formula and the tail chain's own product equality. The new choice tuple is the actual pair of the affine bottom index and the returned tail choices.

The product-coordinate lemma then proves coverage by the corresponding raw wreath group. Applying the one fixed final labelling yields the asserted member of `family n` and a single equivalence from `Fin n` to the original action domain.

If the nonempty domain is not nontrivial, it is a singleton. The proof constructs an equivalence with `PUnit`, obtains degree one, and supplies the empty chain. Every permutation of the domain is the identity, so it lies in the constructed container after the chosen coordinates. This is an actual initial case, not a recursive hypothesis at the same degree.

The wrappers expose both `Fintype.card` and `Nat.card` coverage interfaces. `family_covers_transitive` passes from an index witness to actual membership in the family. The final `coarse_container_family` theorem packages the finite family, its `2^(65*n)` bound, the solubility and transitivity of every member, and this arbitrary nonempty transitive soluble coverage statement.

## Degree zero and one

`emptyIndex : Index 1` is defined explicitly. This handles a one-point action using the empty list rather than requesting a nonexistent primitive affine factor of degree one.

`index_zero_empty` proves that no list with factors at least two has product zero. Accordingly `family 0` is empty. The numerical cardinal bounds still hold at zero. The coverage interface explicitly requires a nonempty action domain, so it makes no false coverage assertion for the vacuously transitive action on an empty type. The final quantified family theorem retains this same condition; a later orbit assembly handles the empty total domain by an empty product of nonempty orbit fibers.

## Exact assembly and provenance

The builder preserves the complete bodies of canonical affine source `8e1d3b6fc9b770792bfe7ee8b13b91dd8f176ad38b5f614cd2fcb4361a9eb82f`, concrete wreath source `291eb746fce100586830388f0313394fd85f80675b3f8112f4c6e8c6ca8c65d2`, and factorization count `a4277d148c8384f2e61b97e1c3dafc0ff329ca730666f3ecbe756e9322f5830f`. Only the shared initial `import Mathlib` lines are removed.

The complete coverage candidate includes the exact builder body once, then frozen block coordinates `7c924eca620ef7ca59dfa755c4991f91c89c20d4d0feadfa4060f9a343fd4358`, minimal-relation core `00446f4f1c96b7f4d5cc17b69be3cdc98b83c11ce401914211ae722203a92209`, and minimal-block composition fragment `c3f1520a9d0004587c2b4bf6d9a6ff97cba03fc290050546f12cbd645f9fd1d8`, each once. The earlier primitive definitions are already present in the canonical affine bundle, so the assembly does not duplicate them. The H3 classical/commutator scope is retained.

All project source inputs are from the sole authorized repository `tharunekam/open-math-agents` or work generated here for it. The inherited proof ultimately cites the same-repository H3 source, whose exact provenance is retained in earlier packages. No new external project repository or runtime was accessed. No novelty claim is made.

`build_builder.py` and `build_coverage.py` are portable hash-checking assembly scripts. `check_sources.py` checks all four frozen source hashes, exact component inclusion, the preserved inherited scope, declaration inventories, balanced delimiters, and lexical source policy. `SOURCE_CHECK.json` records those checks. These programs neither invoke Lean nor modify remote state.

## Remaining obligations

The full source chain still needs actual elaboration and axiom reports in the pinned runtime. Concrete checks include dependent list recursion, strong-induction elaboration under local finite instances, dependent choice-tuple reductions, cardinal rewrites under the selected `Fintype` instances, and the inherited algebraic APIs. No observed compiler failure is asserted, and no absence of a failure is inferred from source review.

This package removes the need for a deep maximal-transitive-soluble container-count theorem at the ordinary source level by constructing the coarser family directly. It does not complete the original H2 target. The next components are the actual labelled orbit-family index/build and the remaining small/large-orbit subgroup counting, with the independently retained large-orbit generating-tuple and soluble-order inputs as applicable.
