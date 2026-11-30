# Concrete labelled orbit-family index count

## Outcome and exact source

This package defines the actual finite index needed to assemble labelled orbit containers and proves

\[
|\mathrm{Index}(n)|\le n^n\,n!\,2^{65n}
\]

for every natural number `n`. It works over arbitrary equivalence relations on `Fin n`, uses their actual quotient fibers, and does not require the fibers to have size at least two. It also supplies the fixed fiber labels and the canonical equivalence from the dependent sum of fibers to the original labelled set.

The frozen complete source is `LabelledOrbitFamilyCount.lean`, SHA256 `84511bd355807e963c058342fc5517efd757ededdb12f1700cf8774a78a4b3d3`, 161,229 bytes and 3,970 lines. The new extension is `LabelledOrbitFamilyCount.inc`, SHA256 `de0695e4ed565834273d9490020e7e8240df83324696b677604d56e8bf5f5d94`, 8,832 bytes and 199 lines. It contains 13 new theorem bodies, 8 instance proofs, 4 definitions, and 4 abbreviations. The `.inc` file is an assembly fragment; the `.lean` file is the standalone candidate.

**The new source passed independent ordinary-mathematical and source review by `/root`, with no correction requested; actual Lean compilation remains unperformed.** No compiler, kernel, or actual axiom result is claimed. Local exact-byte, assembly, scope, and lexical checks pass. Every theorem and instance has a proof body. No existing frozen source or verification request was edited.

## Actual fibers and coordinates

For a setoid `s : Setoid (Fin n)` and a quotient element `q : Quotient s`, the type is

```lean
Fiber s q := {x : Fin n // Quotient.mk s x = q}
```

The quotient is finite because the original labelled set is finite. Every fiber is finite as a subtype. Every actual quotient element has a representative, so `fiber_nonempty` is proved for each fiber. These statements remain coherent at `n=0`: there are then no quotient elements to which the nonempty-fiber assertion could be applied.

The definition `totalEquiv s` maps a dependent pair consisting of a quotient block and a point of its fiber to that point of `Fin n`. Its inverse sends `x` to its quotient block together with `x` and the reflexive membership proof. The inverse law on dependent pairs eliminates the equality stored in the fiber subtype. Thus the coordinates are canonical and do not require choosing representatives or ordering the blocks.

The equivalence proves `Nat.card (Σ q, Fiber s q) = n`. The finite dependent-sum cardinality theorem then proves that the sum of all actual fiber cardinalities is exactly `n`. The sum theorem accepts an arbitrary `Fintype` instance on the finite quotient for the big-operator notation; its cardinal conclusion is not an extra premise to the index count.

`fiberLabel s q` fixes one equivalence from `Fin (Nat.card (Fiber s q))` to the actual fiber. This fixed equivalence is available to the separate group-construction component and is not another indexed choice.

## The concrete choices

The three abbreviations are

```lean
ContainerChoices s :=
  ∀ q : Quotient s,
    IteratedAffineContainers.Index (Nat.card (Fiber s q))

PermutationChoices s :=
  ∀ q : Quotient s, Equiv.Perm (Fiber s q)

Index n :=
  Σ s : Setoid (Fin n), ContainerChoices s × PermutationChoices s
```

`LocalIndex s` names the displayed product. For an index `i`, `i.1` is its actual equivalence relation, `i.2.1 q` is the transitive-container index for that block, and `i.2.2 q` is a permutation of that actual fiber. These are the exact interfaces coordinated with the separate universal group-builder component.

Finiteness of all the choice types is proved from the finite quotient, finite actual fibers, the already proved finite transitive-container indices, and the finite-setoid theorem. The final index is an actual dependent sum of these concrete finite types.

## Counting the container choices

At every fiber degree `m`, the constructed transitive index satisfies the proved bound `2^(65*m)`. Its theorem applies to all natural degrees, including one; this count does not use a fiber-size-at-least-two condition.

The cardinality of the finite dependent choice function type is the product of its individual cardinalities. `prod_le_two_pow_weighted_sum` proves by finite-set induction that a product of factors bounded by `2^(c*m_i)` is bounded by `2^(c*sum m_i)`. At insertion it multiplies the factor bound by the induction hypothesis and combines the exponents using `pow_add` and natural distributivity. The empty product and empty sum are handled in the induction's initial case.

Specializing to the actual block index types and `c=65`, then using the proved sum of fiber cardinalities, gives `card_container_choices_le`:

\[
|\mathrm{ContainerChoices}(s)|\le 2^{65n}.
\]

No cardinal bound on the complete choice type is assumed. The pointwise bounds used by the generic multiplication lemma are instantiated with `IteratedAffineContainers.card_index_le` on the actual fiber degrees.

## Counting the labels and partitions

An independently selected permutation of each fiber acts on the dependent sum of all fibers. The reviewed `LabelledPartitionCount` helper proves that this gives an injection into the full permutation group of that sum, and hence a bound by the factorial of its cardinality. Applying `total_card` gives

\[
|\mathrm{PermutationChoices}(s)|\le n!.
\]

Thus `LocalIndex s` has at most `2^(65*n) * n!` elements, uniformly in the setoid. The reviewed partition-code injection gives at most `n^n` actual setoids on `Fin n`. Applying the finite dependent-sum bound to the actual `LocalIndex` fibers yields

\[
|\mathrm{Index}(n)|\le n^n\,n!\,2^{65n}.
\]

Different indices are allowed to construct the same eventual group. `card_constructed_family_le` supplies the resulting image bound for any actual builder whose domain is this concrete index. It does not assume a cardinality property of the builder's image.

The coordinate plan for the separate group construction is compatible with this count. If a fixed fiber label is `ℓ` and transitive coverage supplies another coordinate equivalence `e`, then `ℓ.symm.trans e` is an actual permutation of the fiber. This is one of the already counted `PermutationChoices`; no additional choice of an ordering or coordinate system is needed in the index.

## Singleton fibers and degree zero

The transitive-container index at degree one contains the explicit empty-chain element. `singleton_fiber_choice` transports that witness to any fiber whose cardinality is one. The general choice count therefore includes fixed-point orbits directly.

At total degree zero, the source defines an actual index. It uses an equivalence relation on `Fin 0`; quotient induction proves that its quotient has no elements. The container-choice function therefore exists by elimination of this impossibility, and the permutation-choice function takes the identity value. In particular the construction never asks for an element of `IteratedAffineContainers.Index 0` on an actual block: there are no blocks.

The numerical bound specializes to one because `0^0=1`, `0!=1`, and `2^0=1`. The explicit index makes the finite index type nonempty, so `card_index_zero` proves its cardinality equals exactly one. This is the required empty orbit-product case and is consistent with the earlier transitive family having no degree-zero index.

## Source dependencies and primary API evidence

The complete file contains the exact body of `../resume2-iterated-containers/TransitiveContainerCoverage.lean`, frozen SHA256 `d89905b8fe3d0baa9c559ab47c1ac6e1e9f1f46611c8f894d37d9d88ee23a41c`, once. This preserves all reviewed affine, wreath, primitive, minimal-block, and recursive-coverage inputs. It then includes `../resume2-counting/LabelledPartitionCount.lean`, SHA256 `23fe60aef00f829c01d5b495ce550e08f495e70aeced28cd595e0db1323db2c4`, once, followed by the new count extension. Only the shared initial `import Mathlib` lines are removed. Neither of the separate orbit-product action extensions is included, so the group-builder agent can append them without duplicating these inputs.

Every project source input is from the authorized repository `tharunekam/open-math-agents` or work generated here for that repository. No other project repository was opened or modified. No novelty claim is made.

The permitted official [Mathlib finite big-operator documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/BigOperators.html) confirmed `Fintype.card_pi` and `Fintype.card_sigma`. The former's decidable-equality requirement on the indexing type is supplied by `classical` in the proof. All finite instances used in these applications are constructed from the actual quotient and fiber types. Exact URLs and retrieved references are in `API_EVIDENCE.json`. These current documentation checks are not validation of the pinned Lean runtime.

## Checks and remaining work

`build_bundle.py` checks the dependency and extension hashes before assembly. `check_sources.py` checks the two frozen source hashes, one occurrence of each exact input body and the new fragment, the explicit `BigOperators` scope, declaration inventories, delimiter balance, and absence of admitted-proof/new-axiom/execution tokens. `SOURCE_CHECK.json` records those checks. These scripts do not invoke Lean.

Outstanding elaboration checks include dependent Sigma equality in `totalEquiv`, quotient/fiber instance inference, local `Fintype` choices in cardinal rewrites, finite dependent-product elaboration, and the zero-domain dependent function witnesses. These are unexecuted compiler obligations, not observed failures.

The numeric index and its bound are complete as source candidates. The separately owned universal group construction will map these indices to actual soluble orbit-preserving overgroups and prove global coverage with the same orbit relation. This package itself does not claim that group-building result or the original H2 target.

## Independent review of frozen source

Root independently read all thirteen new theorem bodies and all eight instance proofs, checked the actual quotient fibers and fixed labels, the finite dependent-product and Sigma count, the singleton and empty-domain cases, and exact dependency assembly. The verdict is `pass_mathematical_and_source_review_only`, with no correction requested. The review binds the unchanged full-source SHA256 `84511bd355807e963c058342fc5517efd757ededdb12f1700cf8774a78a4b3d3` and extension SHA256 `de0695e4ed565834273d9490020e7e8240df83324696b677604d56e8bf5f5d94`.

The exact review record is `../resume2-labelled-orbit-count-review/REVIEW.json`, SHA256 `3850c4e684734d01d45c77193c9e9e3429c0616127996fd046cab1df9328244d`. Root authored an inherited canonical-affine component; the new labelled-count extension was authored by `/root/counting_formalization` and independently reviewed by root. The record expressly leaves dependent Pi card rewrites, finite-instance inference, big-operator normalization, and the empty dependent-function construction for actual elaboration; none is represented as a demonstrated failure. This metadata update changes neither Lean file, either verification request, nor the previously passed source-check output.
