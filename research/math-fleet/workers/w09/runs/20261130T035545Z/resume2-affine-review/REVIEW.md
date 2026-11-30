# Independent review: translation normalizers and affine coordinates

## Verdict and exact scope

**Pass for ordinary mathematics and source-level review only. No concrete correction is requested.** I read the complete frozen candidate, including all twenty-two theorems and thirteen definitions, and compared its attributed API patterns with the exact supplied H3 source. The Lean source remained unchanged throughout this review.

- Candidate: `resume2-affine/TranslationNormalizerAffine.lean`.
- SHA-256: `5cca41d5871d5747b736d88c438ba663fe787b06e56a03b13c33b308c1787bc4`.
- Git blob: `c83dc152031c0cf3dc2c82e4ab07e4d591ebbb93`.
- Size: 15,828 bytes, 417 lines.
- Sole repository: `tharunekam/open-math-agents`.

No Lean execution, kernel verification, or actual axiom audit occurred. Successful generic elaboration remains a later gate. The existing helper request and all previously frozen helper files were outside the mutation scope; this reviewer wrote only the separate review directory.

## What the final theorem actually assumes and constructs

The ambient group is concrete: `D : Subgroup (Equiv.Perm α)`. The subgroup `N : Subgroup D` is assumed normal, commutative, killed by a supplied prime `p`, and transitive from a supplied point `x₀ : α`. The ambient group `D` is assumed soluble.

The theorem constructs a commutative group structure on the existing subgroup operations, an explicit module structure over `ZMod p` on `Additive N`, an equivalence `e : Additive N ≃ α`, and a homomorphism `L : D →* (Additive N ≃ₗ[ZMod p] Additive N)`. It proves:

1. `e 0 = x₀`;
2. injectivity of the joint map `g ↦ (e.symm (g x₀), L g)`;
3. solubility of the actual subgroup `L.range`;
4. the affine formula `e.symm (g (e x)) = e.symm (g x₀) + L g x` for every group element and coordinate.

An affine representation and regular-orbit bijection are constructed, rather than included as hypotheses. The concrete permutation-subgroup formulation supplies faithfulness of the underlying action. No separate action-faithfulness premise is missing.

The theorem has no finiteness hypothesis. This is mathematically appropriate for the stated representation result. Finiteness and finite-dimensional cardinality will be needed when this representation is used in the finite container count. A chosen point excludes an empty action domain. A one-point domain and trivial `N` remain valid; no nontriviality assumption on `N` is silently used.

## Detailed proof review

### Translation normalizers, including the noncommutative section

`translation a` is a permutation with inverse `translation (-a)` in any additive group. Evaluating `g * translation a * g⁻¹ = translation b` at `g x` gives `g(a+x)=b+g(x)`. The converse proof evaluates the intertwining identity at `g⁻¹ x`. Both directions use the same composition convention.

The definition `additivePart g hg x = g x - g 0` is valid even in the noncommutative additive section. The subtraction is on the right. From the intertwining identity at zero, `g a = b + g 0`, hence `b = g a - g 0`. It follows that

\[
A_g(x+y)=A_g(x)+A_g(y),\qquad g(x)=A_g(x)+g(0).
\]

The displayed inverse `y ↦ g⁻¹(y+g(0))` proves bijectivity without an additional surjectivity or cardinality assumption. The `map_add'` proof uses associativity and adjacent inverse cancellation; it does not need commutativity at that stage.

The predicate `NormalizesTranslations` is expressed as one-sided conjugation containment. Its inverse closure is nevertheless proved: if `A=A_g`, then the translation parameter for conjugation by `g⁻¹` is `A⁻¹(a)`. Applying `g` to the desired equality and using the intertwining formula proves it. Consequently the subgroup definition is justified even for an infinite underlying group. No finite-set argument is being smuggled into the word normalizer.

Identity and multiplication closure are direct group identities. The resulting `normalizers` is a proved subgroup with the explicitly stated carrier predicate. A separately named equality with Mathlib's normalizer construction is not needed by these proofs and is not asserted.

### Prime torsion and linearity

`primeTorsionModule` makes the scalar `c` act by `c.val` repeated additions. The addition and multiplication scalar laws reduce an integer modulo `p`; the discarded multiple of `p` acts by zero using the supplied torsion hypothesis. The exact construction and rewrite order match the pinned H3 source. The prime assumption supplies a nonzero modulus and the intended prime field.

The separate `zmod_smul_eq_nsmul` lemma applies to the given `ZMod p` module, rather than depending on definitional equality with that constructed module. Its induction on a natural cast is mathematically correct, and the representative identity `(c.val : ZMod p)=c` finishes the proof. Thus the passage from an additive equivalence to a linear equivalence is appropriate for the prime field.

The transition to `AddCommGroup V` before the left-translation affine formula is essential and is explicit. The earlier right-translation formula becomes `g x = g 0 + linearPart g hg x` by commutativity. The uniqueness proof cancels the same left translation on both candidate formulas, then uses extensionality.

For composition, the source proves

\[
A_{gh}(x)=g(hx)-g(h0)=A_g(hx-h0)=A_g(A_h(x)).
\]

The `linearPartHom` multiplication proof has the correct permutation and linear-equivalence composition order. Its subtraction rewrite takes place under the explicitly commutative additive hypotheses. The unit case gives the identity linear map.

### Faithful parameters

Equality of parameter pairs gives equality of the translation vectors and of the linear equivalences. Substituting those equalities into the affine formulas proves equality at every point, followed by equality of the underlying permutations and subgroup elements.

This is joint parameter injectivity. The linear homomorphism `L` alone can have a nontrivial kernel: for a nontrivial pure translation group, every linear part is the identity. Similarly, the parameter map is not asserted to be a homomorphism into an ordinary direct product. Its translation coordinate obeys the affine cocycle law. The source separately constructs a genuine injective homomorphism into the permutation subgroup `normalizers`, so its action-level faithfulness does not depend on misinterpreting the parameter pair.

On the point stabilizer, the translation coordinate is zero. Joint injectivity therefore gives faithfulness of the restricted linear action. The documentation correctly labels that as a consequence rather than a separately implemented public theorem.

### Coordinate transport and regularity

`inCoordinates e g = e⁻¹ ∘ g ∘ e` has the stated evaluation formula. The multiplication proof uses the cancellation `e(e⁻¹ y)=y` in the correct order. Its injectivity proof tests equality in coordinates at all points and uses surjectivity of `e`.

For regularity, equality of `a x₀` and `b x₀` makes `c=b⁻¹a` fix `x₀`. Every point has the form `k x₀`; commutativity gives `c(k x₀)=k(c x₀)=k x₀`. Two subgroup-extensionality steps then use the fact that these are actual permutations to conclude `c=1` and `a=b`. This argument needs only the supplied base-point transitivity, and matches the attributed H3 argument.

`regularCoordinates` is the resulting orbit equivalence on `Additive N`. Its additive action identity is the multiplication law on the original subgroup. Normality supplies the witness `g a g⁻¹ ∈ N`; the coordinate normalizer proof uses `g a=(g a g⁻¹)g`. It establishes the needed translation containment from the group action, without assuming an affine formula.

`regularNormalizerHom` inherits the proved transport homomorphism laws. Its injectivity follows from coordinate transport injectivity and the concrete subgroup inclusion. Thus the final homomorphism is assembled from proved components.

### Final instance construction and soluble image

`commGroupOfCommuting` extends the existing `Group N` record by a commutativity proof. It does not choose a different multiplication or inverse. This is the same structure-extension pattern as H3. The prime torsion proof on `Additive N` is the multiplicative exponent hypothesis expressed through the additive wrapper, also exactly as in H3.

The final theorem uses the same local commutative and module structures in its statement and proof. The orbit equivalence sends zero to `x₀`, and the homomorphism `L` is `linearPartHom` composed with the faithful normalizer homomorphism. The last parameter and formula proofs rely on these definitions reducing to the earlier statements; there is no missing mathematical premise.

Solubility is established for `L.range` using the surjective range restriction and `[Group.IsSolvable D]`. The exact `Group.isSolvable_of_surjective L.rangeRestrict_surjective` pattern is present in the same-repository H3 input. The source does not assume solubility of that image or of a future full affine container.

## API evidence and unverified elaboration points

The local H3 copy was independently hashed. It matches SHA-256 `c93eaba51600544589ef550a38e3b3638f8289cb2869dc216d0f30bfda0d8d31` and Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626` from the stated sole repository at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.

The exact read evidence covers orbit regularity, the commutative-group extension, the prime-torsion module constructor and its modulo arithmetic, `Normal.conj_mem`, the `AddMonoidHom.map_nsmul c.val x` argument order, and the soluble range-image API. It supports the adaptation; it is not compilation of the new generic file.

The concrete remaining compiler checks are:

- `Equiv.Perm` multiplication and inverse reductions, and composition of linear equivalences, in the `change` steps;
- `AddEquiv.map_nsmul` and the generic `map_sub` interface in the new additive-equivalence setting;
- scalar-representative simplification and `LinearEquiv` constructor elaboration;
- inference of the implicit prime/module parameter at unannotated `affine_formula` calls; the mathematical scalar is the surrounding `p`, and an explicit `(p := p)` is a straightforward fallback if elaboration cannot infer it;
- definitional coherence of the repeated `letI` constructions and the reduction `e 0 = x₀` in the final proof;
- compilation of all public definitions and theorem bodies and actual transitive axiom reports.

None of these is presented as a demonstrated failure. No source edit is requested on the basis of an untested guess. The unchanged adapter's lexical source policy passes, but that check does not settle any elaboration obligation.

## Exact remaining coverage for the coarse-container route

The following are separate formal steps, accurately acknowledged in the author's notes:

1. Produce the normal, elementary abelian, transitive `N` from the intended primitive soluble action. Existing H3 contains the structural argument, but the present public theorem takes its conclusions as explicit inputs.
2. In finite degree, derive finiteness and the dimension/cardinality relation, choose coordinates in the fixed standard vector space, and transport the linear subgroup and permutation action through that choice. This file does not select a canonical basis or standard labelling.
3. Construct the actual full affine container associated with a soluble subgroup of the linear automorphism group, then prove its subgroup laws, transitivity, solubility, and containment of the represented group. The current formula and soluble image provide the required representation data. A possible interface is the preimage of the linear subgroup under `linearPartHom`, followed by its inclusion into the ambient permutation group; proving that its kernel consists of translations would expose the abelian kernel needed for solubility.
4. Construct the common-factor block-transporter wreath embedding and its iteration. This file has no block-system or wreath-product definitions.
5. Combine the structural construction with the separately developed finite counting helpers and their future kernel evidence. The large-orbit generator theorem and retained soluble-order input remain dependencies of the larger H2 argument.

These are scope limits of this component, not objections to its stated theorem. The candidate makes no classification, full-container, final-H2, kernel-validation, or novelty claim.
