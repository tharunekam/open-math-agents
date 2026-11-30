# Independent review: minimal invariant relation and primitive base action

## Verdict and exact sources

**Pass for ordinary mathematics and Lean source review. No correction is requested.** All 18 new proof bodies were read and checked against the actual block-coordinate interfaces. The preserved dependencies match their previously reviewed frozen bodies. There is no compilation, kernel acceptance, or actual axiom-report claim.

| Source | SHA-256 | Bytes |
|---|---|---:|
| `MinimalInvariantRelation.lean` | `00446f4f1c96b7f4d5cc17b69be3cdc98b83c11ce401914211ae722203a92209` | 7,464 |
| `MinimalBlockPrimitive.lean` | `59f4d27407a7c31df07ac01f365b4a7faad87059fa883ae4347420e1956a54ea` | 34,535 |
| `MinimalBlockPrimitive.inc` | `c3f1520a9d0004587c2b4bf6d9a6ff97cba03fc290050546f12cbd645f9fd1d8` | 7,107 |

These files are under `resume2-minimal-block`. The core has nine theorems and six definitions; the composition fragment has nine theorems. The complete bundle has 40 public theorems and 20 definitions after preserving four primitive-source and 18 block-coordinate theorems. No new source commit was supplied for this review, so these are exact local byte identities without an asserted remote source ref.

## Minimality is actually obtained

The finite measure is the number of related ordered pairs. `mem_relationPairs` identifies membership with the original relation, and `relationPairs_subset` translates pointwise refinement into finite-set inclusion. `eq_of_refines_card_le` correctly uses the reverse cardinal inequality: a refining set of related pairs cannot have more elements than the original, so if the original has no more elements either, the finite sets agree. Pointwise relation equivalence then gives equality of setoids.

The current primary documentation confirms the directions used for [finite-set equality](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Card.html#Finset.eq_of_subset_of_card_le) and [setoid extensionality](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Quot.html#Setoid.ext). This confirms current interfaces, not availability or elaboration at the pinned runtime.

`exists_minimal` starts with the universal equivalence relation. It is invariant under any D and has two distinct related points because the domain is nontrivial. Thus the natural-number predicate minimized by `Nat.find` has a witness. `Nat.find_spec` supplies the selected setoid, its invariance and non-diagonality, and equality of its pair count with the minimum.

For an invariant non-diagonal refinement t, failure of the required reverse cardinal inequality means t has fewer related pairs. The stored minimum-cardinality equation allows `omega` to express this as a number below `Nat.find`; the t witness then contradicts `Nat.find_min`. The finite-set argument yields `t = s`, exactly the stated refinement-minimality property.

No minimal relation, finite set of all setoids, or pre-existing minimization theorem on invariant relations is assumed. The result needs neither transitivity nor solubility. It also does not claim that all minimal invariant relations are equal; it proves existence and the required equality only for refinements of the chosen one.

## The local relation lift and its quantifiers

The lift along `e : (β × ι) ≃ α` relates two points precisely when their inverse-coordinate indices agree and their local coordinates are related by t. The three equivalence-relation laws follow componentwise from equality and t. `liftSetoid_apply` reduces the relation on coordinate images to this same condition.

A chosen index carries a distinct related local pair to a distinct global pair; injectivity of e proves distinctness. If the original relation is exactly equality of coordinate indices, the lift refines it. Both directions used from the coordinate compatibility iff are correct.

The invariance proof depends on the order of the transporter quantifiers. After fixing g, it obtains one top parameter q. Two lifted-related points have the same input block, so it obtains one p for that block and uses that same p for both local coordinates. Local invariance under P then preserves t, while the two new block coordinates are both q applied to the common old index. The proof does not use independent pointwise local choices, which would be insufficient.

`base_relation_universal_of_minimal` constructs an invariant, non-diagonal lift refining s. Minimality forces equality of that lift with s. Any two points in one coordinate block are s-related, so equality of relations implies that t relates any two local points. This derives local universality; it does not assume local primitivity.

The generic lift theorem legitimately has conditional coordinate compatibility and uniform local-action hypotheses. The final composition must discharge them, and does so with the actual block construction.

## Actual base-image primitivity

`coordinates_block` follows from the actual chosen transporter's mapping property. `coordinates_same_block` combines that equality with quotient soundness and exactness, proving that the original relation agrees with equality of the second coordinate. This is the required coordinate compatibility, rather than an unexplained axiom about the equivalence.

For nontriviality of the chosen base fiber, take a distinct related original pair and apply inverse coordinates. The two second coordinates coincide because the original points are related. If the first coordinates also coincided, the two product coordinates would agree, and injectivity of the inverse equivalence would identify the original distinct points. Therefore the first coordinates give distinct elements of the actual base fiber.

This argument works for every supplied base point. It does not select a special base point from the non-diagonal witness and does not assume that the transporter of the base block is the identity.

`baseImage_isPrimitive` combines the existing actual base-image transitivity theorem with local universality from the lifted-relation argument. Its uniform transporter hypothesis is supplied by `BlockSystemCoordinates.uniform_transporter_equations`, already derived from the actual group action. Thus the conclusion is the existing explicit `PrimitiveSolubleAction.IsPrimitive` predicate on the actual base-stabilizer image, without a hidden primitivity or transporter premise.

The two final existential theorems call `exists_minimal` internally. Their callers supply finite nontrivial domain, transitivity, and a base point; the soluble version additionally assumes solubility of D. The selected setoid, its invariance proof, minimality, nontrivial fiber, and primitive local action are outputs. Solubility and transitivity of the actual quotient and base images come from the earlier block source.

## Degree bounds and the one-block case

A finite nontrivial base fiber has degree at least two. The source installs the appropriate finite, nontrivial, and Fintype instances before using the cardinal theorem. The conversion from natural `1 < cardinal` to `2 ≤ cardinal` has the correct endpoint.

The quotient has positive degree because it contains the explicit block of the supplied base point. The use of [Fintype.card_pos_iff](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/Card.html#Fintype.card_pos_iff) has the correct direction from that witness. No nontrivial quotient is assumed.

The exact product theorem supplies `a * b = n`, where a is the base-fiber degree and b is the quotient degree. Multiplication of `2 ≤ a` by b gives `2 * b ≤ n`. Together with `0 < b`, this implies `b < n`; the source performs this multiplication explicitly before the arithmetic step.

A universal selected relation is allowed. Then the quotient has one block, the base action is the original primitive action in fiber coordinates, and `1 < n` still gives strict quotient decrease. No theorem incorrectly demands a quotient degree of at least two. Empty and singleton original domains are excluded by the final existence packages' `Nontrivial α` assumption and belong in the later recursion's initial cases.

The core lift lemmas are more general: they do not require finite local or index types, and they use an explicit index point only when non-diagonality or restriction to one fiber needs it. Their type universes remain independent.

## Lean source and assembly checks

The source keeps the minimum witness's attained-cardinality equation available for its `omega` step. It uses the same local Fintype instance throughout the finite-pair minimization. The alias definitions `Invariant` and `PrimitiveSolubleAction.IsTransitive` reduce to the raw action hypotheses used by the block helper. The dependent existential invariance proof in the final packages is consistently passed to the corresponding base and quotient image definitions.

The bundle was independently reconstructed without executing the author's builder. It is exactly one Mathlib import followed by the complete frozen primitive, block, and minimal-relation bodies with their initial repeated import lines removed, followed by the exact composition fragment. Each body occurs once. The original primitive source's `Classical` and commutator scope remains intact.

The exact unchanged helper adapter, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`, passes its source-policy check on both standalone candidates. The fragment is covered by its exact occurrence in the standalone bundle. `BYTE_AND_POLICY_CHECK.json` records the source hashes, Git blobs, declaration counts, exact reconstruction, prior dependency-review identities, and unchanged protected request files.

The same-repository H3 source provides the `Nat.find` and finite-cardinality proof patterns. The three public documentation pages above were independently opened and their relevant declarations located. These are source/API observations; they are not a substitute for pinned elaboration.

## Remaining scope

This package supplies the nontrivial primitive bottom action and a strictly smaller soluble transitive quotient needed for recursion. It does not itself construct the entire recursively indexed family, prove its numerical cardinal bound, or close the original target.

The remaining formal gate is compilation of the exact bytes at the established pin and actual guarded axiom reports. That gate must resolve finite-pair predicate reduction, `Nat.find` motive inference, quotient rewriting, dependent alias and instance elaboration, and the exact referenced API interfaces. No compiler failure was observed during this source-only review, and no runtime was installed or invoked.

The current request packets and the original full factor guard remain unchanged. The reviewer made no source edit, remote mutation, workflow dispatch, or new request.
