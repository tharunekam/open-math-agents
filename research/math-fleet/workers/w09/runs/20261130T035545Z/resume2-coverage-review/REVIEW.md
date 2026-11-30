# Independent recursive-container coverage review

Reviewer: `/root`. New extension author: `/root/counting_formalization`.

**Result: pass for ordinary mathematics and source review; no source correction requested.** This is not a compilation or kernel result.

The reviewed complete source is `TransitiveContainerCoverage.lean`, SHA-256 `d89905b8fe3d0baa9c559ab47c1ac6e1e9f1f46611c8f894d37d9d88ee23a41c`. The new eleven-theorem extension is SHA-256 `72630ca39c99866c2ab057d396c1750c3b3b60e08faaaaacba83d1b04ee58c41`.

## Coverage argument

The coordinate lemmas preserve the direction of conjugation: coordinates on `X` for an action on `Y` use an equivalence `X ≃ Y`. Conjugation composes in the order of those equivalences. The labelled subgroup is a genuine image under the inverse labelling; both directions of the membership equivalence supply the correct image witnesses. The fixed final label contributes no extra family parameter.

The product-coordinate lemma takes actual bottom and top subgroup containments together with the transporter equations already derived from the block system. It constructs the top element and each local bottom element of the full wreath subgroup. Applying the single product equivalence reduces the desired formula to the supplied transporter equation. It does not assume the resulting wreath containment.

The main proof is strong induction on the actual degree. For a nontrivial domain, the reviewed minimal-block theorem supplies the invariant relation, nontrivial primitive soluble base image, transitive soluble quotient, strict decrease of quotient degree, and exact degree product. The canonical affine theorem supplies the actual bottom index. The induction hypothesis supplies the top chain and index at the strictly smaller quotient degree.

Prepending the bottom degree gives a valid degree chain: every factor is at least two, and the product is the original degree. The factor choice is the actual affine index paired with the recursively obtained choices. The top's fixed label is removed before forming the right-associated wreath action. The product-coordinate lemma gives raw containment, and the one fixed final label then gives the required container on `Fin n`.

For a nonempty subsingleton domain, the proof derives degree one and uses the empty chain. Every permutation of that domain is the identity, so membership follows from the container's identity element. Empty domains are explicitly outside the coverage hypothesis; this matches the builder's empty index at degree zero. The numerical family bound still holds at zero.

The final theorem supplies an actual finite family, its bound `2^(65*n)`, actual soluble and transitive members, and coverage up to one equivalence for every nonempty finite transitive soluble action. It uses the reviewed builder rather than assuming a family with these properties. No recursive coverage statement or primitive-factor conclusion appears as an unproved hypothesis.

## Source and independence checks

I read all eleven new theorem bodies and the precise minimal-block, canonical-affine, and builder interfaces used in the induction. An independent reconstruction reproduces the full source exactly from the frozen builder, block coordinates, minimal-relation core, minimal-block composition, and new coverage extension. Every input body occurs once. The unchanged adapter's lexical source policy passes.

I authored the inherited canonical affine extension. My independent review here concerns the new recursive coverage implementation by the counting agent; the canonical dependency retains its separate independent review by the repository auditor. The builder, block, wreath, and minimal-block sources likewise retain their own separately attributed reviews.

Dependent strong-induction elaboration, instance resolution, cardinality simplification, and reduction of recursively defined choices still require the actual pinned Lean compiler. The full source has not been executed, and no actual axiom reports are claimed. The larger H2 transfer still needs labelled orbit assembly, the small/large support count, and the large-orbit ordinary generating-tuple theorem.
