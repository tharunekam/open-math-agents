# Minimal invariant relation and primitive bottom action

## Outcome and status

This package adds 18 fully written theorem proofs. It derives a minimal non-diagonal invariant equivalence relation from a finite nontrivial action domain, then proves that the actual base-fiber stabilizer image constructed by `BlockSystemCoordinates` acts primitively. In the soluble transitive case it also packages solvability of both factors, the quotient's transitivity, a bottom degree of at least two, a positive and strictly smaller quotient degree, and the exact degree product.

The two standalone source candidates are frozen:

| Source | SHA256 | Bytes / lines |
|---|---|---|
| `MinimalInvariantRelation.lean` | `00446f4f1c96b7f4d5cc17b69be3cdc98b83c11ce401914211ae722203a92209` | 7,464 / 182 |
| `MinimalBlockPrimitive.lean` | `59f4d27407a7c31df07ac01f365b4a7faad87059fa883ae4347420e1956a54ea` | 34,535 / 815 |

The first file has 9 theorems and 6 definitions. The complete bundle contains 40 theorems and 20 definitions: 22 earlier theorem bodies and the 18 new ones. `MinimalBlockPrimitive.inc` is the 9-theorem assembly fragment, not a standalone Lean input. Its exact contents are included once in the complete bundle.

**No local Lean execution, compilation, kernel validation, or actual axiom audit has been performed.** Independent source review by `/root/live_proof_review` passed without a requested correction. The hash-bound record is `../resume2-minimal-block-review/REVIEW.json`, SHA256 `f9e6c0763c72b2fd7db97993b06b269830bbf880c2b3d8c00f691809797585ba`; its detailed report is SHA256 `e65c1f7e2836564c14bd2918133a4f9cfe209392042837cfcde2ef0f27db6ac8`. This review is ordinary mathematics and source inspection only. The existing helper request and all earlier frozen source files remain unchanged.

## Minimality is derived

For a setoid `s` on the finite domain, `relationPairs s` is the finite set of ordered pairs `(x,y)` satisfying `s.r x y`. A pointwise refinement induces a subset of these finite sets. The theorem `eq_of_refines_card_le` proves that refinement together with the reverse cardinal inequality forces equality of the setoids, by finite-set equality and relation extensionality.

`exists_minimal` starts with the universal relation. It is invariant under every permutation subgroup and is non-diagonal because the domain has two distinct points. The predicate minimized by `Nat.find` says that some invariant non-diagonal setoid has the specified number of related ordered pairs. The witness extracted by `Nat.find_spec` therefore carries an actual setoid, its invariance and non-diagonality, and its attained minimum measure.

If another invariant non-diagonal setoid refines the selected one and had fewer related pairs, it would contradict `Nat.find_min`. The refinement and resulting reverse cardinal inequality then force equality. Thus the theorem proves precisely

```lean
∃ s : Setoid α, IsMinimal D s
```

from `[Finite α] [Nontrivial α]`. Here `IsMinimal` contains invariance, a distinct related pair, and equality for every invariant non-diagonal refinement. There is no assumed minimal relation and no assumed order-minimization result. This construction also avoids adding a `Finite (Setoid α)` instance dependency; the coordinator's finite-setoid helper was considered but is not needed.

This first existence result does not require transitivity or solubility. Those hypotheses enter only when the relation is used to extract a primitive permutation factor.

## The lifted local relation

For coordinates `e : (β × ι) ≃ α` and a setoid `t` on the common local type `β`, `liftSetoid e t` relates two points exactly when their inverse-coordinate block entries agree and their local entries are `t`-related. Reflexivity, symmetry, and transitivity are proved directly from those of equality and `t`.

A distinct related pair for `t` gives a distinct related pair in any chosen block. Injectivity of `e` and equality of first coordinates justify distinctness. If the original setoid `s` is exactly the same-block relation in these coordinates, the lift refines `s`.

For invariance, the source assumes the explicit uniform transporter formula with one global top component and one local component from the same subgroup `P` per input block. Given related points, the block coordinates coincide, so the *same* chosen local component acts on both local points. Invariance of `t` under `P` then implies invariance of its lift under `D`. This uses the quantifier order of the actual formula and does not assume that the lift is invariant or that the desired wreath inclusion already holds.

If `s` is minimal, a non-diagonal invariant local relation has a non-diagonal invariant lift refining `s`; minimality makes the lift equal `s`. Any two points in one coordinate block are `s`-related, so the original local relation must be universal. This is `base_relation_universal_of_minimal`. Transitivity of the local group is supplied separately when the criterion is assembled into primitivity.

## Composition with the actual block construction

The full source bundle includes the frozen `BlockSystemCoordinates` implementation. Its coordinates are derived from the quotient action, base-fiber stabilizer, and chosen group transporters.

`coordinates_block` proves that applying those actual coordinates retains the specified quotient block. `coordinates_same_block` combines this equality with quotient soundness/exactness to prove that the original setoid is exactly equality of second coordinates. Thus the relation compatibility needed by the generic lift theorem is proved here.

A non-diagonal pair in `s` has inverse-coordinate points in the same block. Their first coordinates cannot agree, since then both coordinate pairs would agree and injectivity of the coordinate equivalence would identify the original distinct points. Consequently the actual base fiber is nontrivial for *every specified base point*, not only for a specially chosen witness of non-diagonality.

`baseImage_isPrimitive` uses the already proved transitivity of the base-stabilizer image and applies the lifted-relation theorem to the actual `uniform_transporter_equations`. Its conclusion is the existing explicit predicate `PrimitiveSolubleAction.IsPrimitive` on the actual subgroup `baseImage D s hInv x₀`.

The final existential theorems first obtain `s` from `exists_minimal`, then apply this construction. Their callers do not supply a block system, a minimality premise, local transporter witnesses, or a primitive-action conclusion. The bundle derives all of these relevant inputs from the original finite action and its explicit transitivity hypothesis.

## Recursion-ready cardinal statements

Nontriviality of the finite base fiber gives bottom degree at least two. The quotient has positive degree because it contains the block of the supplied point `x₀`. The earlier actual coordinate equivalence gives

\[
|\mathrm{baseFiber}|\,|\mathrm{blocks}|=|\alpha|.
\]

Multiplying the lower bound two for the first factor by the positive quotient degree gives `2 * |blocks| ≤ |α|`, hence `|blocks| < |α|`. The proof explicitly derives this product inequality before using elementary arithmetic; it does not rely on an unstated monotonicity or recursive-size fact.

The final `exists_minimal_soluble_primitive_decomposition` has assumptions

```lean
[Finite α] [Nontrivial α]
(D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
(htrans : PrimitiveSolubleAction.IsTransitive D) (x₀ : α)
```

and yields the selected setoid and invariance proof together with:

- Minimality and nontriviality of the actual base fiber.
- Primitivity and solubility of the actual base-stabilizer image.
- Transitivity and solubility of the actual quotient-action image.
- Bottom degree at least two, positive quotient degree, and strict quotient-degree decrease.
- The exact product of the two degrees equal to the original degree.

A universal chosen relation is allowed. It produces a one-point quotient and the whole original domain as the bottom fiber, which is the expected primitive case. The strict-decrease statement remains valid. The original degrees zero and one are excluded by `[Nontrivial α]`; they must be handled as separate initial cases in the later recursive family theorem. No bound incorrectly asserts that the one-block quotient has degree at least two.

## Exact source provenance

The bundle preserves the following complete source bodies exactly once, removing only their initial shared `import Mathlib` lines:

- `../resume2-primitive/PrimitiveSolubleRegular.lean`, SHA256 `7a0fef8590b57e91ddf096ccdb246db5feff654360ccf43d93fd09ec87bb4604`. The existing `Classical` and commutator scope is preserved. Its extracted group-theoretic source is the authorized repository's H3 proof at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626`.
- `../resume2-block-coordinates/BlockSystemCoordinates.lean`, SHA256 `7c924eca620ef7ca59dfa755c4991f91c89c20d4d0feadfa4060f9a343fd4358`.
- This package's frozen `MinimalInvariantRelation.lean`, followed by its frozen composition fragment.

All project source evidence comes from `tharunekam/open-math-agents` or work generated in this session for that repository. The same-repository `LabelledPartitionCount` source was read for relation/quotient API patterns but is not copied into the bundle or imported. The proof of minimality and the lift argument were developed here from ordinary finite-set and group-action reasoning; no novelty claim is made.

The permitted official documentation independently confirmed [`Finset.eq_of_subset_of_card_le`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Card.html#Finset.eq_of_subset_of_card_le) and [`Fintype.card_pos_iff`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/Card.html#Fintype.card_pos_iff). Current documentation is not pinned-runtime validation. The pinned H3 source supplies the `Nat.find_min` and `Fintype.one_lt_card` patterns. Exact references are recorded in `API_EVIDENCE.json`.

## Verification boundaries and remaining work

`check_sources.py` verifies the frozen hashes, one occurrence of each exact component body, the preserved scope, declaration inventories, one Mathlib import per standalone source, balanced delimiters, and the absence of placeholder/new-axiom/execution tokens. It does not run Lean. `build_bundle.py` is a portable assembly script that checks the component hashes before generating the complete source.

Actual elaboration must still confirm reduction of the finite-pair predicate under membership, the `Nat.find` witness type and inequality context, implicit equivalence-relation arguments, rewriting through the chosen coordinate equivalence, alias reduction between the two invariant/transitivity interfaces, and the exact block API argument lists. These are outstanding compiler obligations, not observed failures. Every proof body is present and no unproved mathematical interface was inserted to close a goal.

The next component is an actual family of iterated concrete wreath containers indexed by degree chains and canonical affine choices, together with its cardinal bound and recursive coverage. This package supplies the primitive bottom factor and strict smaller quotient required for that induction; it does not itself claim the recursive family or the original H2 target.
