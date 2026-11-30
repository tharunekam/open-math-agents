# Ambient conjugation on an elementary normal factor

## Status

This frozen extension is ready for independent source and mathematical review. It is uncompiled. No pinned compiler run, kernel check, or actual axiom report is claimed. The unchanged adapter's lexical policy passes, and its exact source dependency is preserved unchanged as the prefix of the standalone bundle.

- `ElementaryLayerAction.inc`: SHA-256 `50c01027d69365c9fdb0f47361987f8bbab7d69f853eb8314a995d7799b0a588`, 16,460 bytes, 14 new theorem bodies and nine definitions.
- `ElementaryLayerAction.lean`: SHA-256 `db242f0ffeea79b8a316dc244b5b4b8847244d52dcd6f7093e9d3991c57999c2`, 42,599 bytes, Git blob `cd4ea64909cb4ca776603750268a364805f853ba`.
- Frozen base `resume2-elementary-series/ElementaryNormalSeries.lean`: SHA-256 `323239183d7a315301f24a8db30919d58999d9ac18f44465d1c09351085d1869`. Root's independent source/math review passed without correction, bound by `resume2-elementary-series-review/REVIEW.json`, SHA-256 `f8a6080bacc92a0b42de16fb957061e74426ca2c325ec76f1fca36b1d6c1a3f3`. This is not compiler evidence.

## Actual input and output

The input is an existing `ElementaryNormalSeries.ElementaryLayer L K` for subgroups L and K of an arbitrary group G. Its stored data include G-normality of both endpoints, L ≤ K, a prime p, commutators of K in L, and pth powers of K in L. The action construction needs no finiteness or solubility premise. Finiteness is used only in the final equality with the stored dimension; solubility is used only in the separate statement about the actual image.

The output `ElementaryLayerAction.linearConjugationHom layer` is an actual group homomorphism

    G →* GL(ZMod layer.prime, Additive (K / (L.comap K.subtype))).

Its value at g acts on a representative x in K by the class of g*x*g^-1. Normality of K proves that this conjugate belongs to K. Normality of L proves that this formula preserves the lower relation, so it descends to the actual quotient. The action and its linearity are constructed; neither is supplied as a premise.

## Descent and action laws

`upperConjugation layer g` is a concrete homomorphism K → K whose subtype value is g*x*g^-1. Its group-homomorphism laws and its identity/product formulas are proved by group identities. The explicit theorem `upperConjugation_preserves_lower` proves the inclusion needed by `QuotientGroup.map`. The source then uses that quotient constructor with the actual map and the proved inclusion.

`quotientConjugation_mk` supplies the representative equation. The quotient map's surjectivity lifts the identity and multiplication laws from actual representatives. Conjugation by g^-1 is then proved to be the two-sided inverse. This yields both an actual quotient automorphism and a group homomorphism from G into those automorphisms.

The product order is fixed explicitly:

    action (g*h) z = action g (action h z).

There is no inverse-action or opposite-group convention hidden in the definition.

The factor is abelian by the frozen layer interpretation. For g in K, the same action is inner conjugation by its quotient class, so it is the identity. `quotientConjugation_of_mem_upper` proves this on representatives, and `upper_le_linearConjugation_ker` proves K ≤ ker of the actual linear representation. This supplies the condition for a future G/K quotient lift; this file does not introduce a separate quotient-domain representation.

## Canonical prime-field linearity

`factorCommGroup` is exactly the frozen factor's commutative group structure. `factorModule` repeats the same canonical module value used by the frozen `factorDimension`: a scalar c in ZMod p acts by c.val copies under addition. The named definitions make these structures explicit in every public linear type.

The multiplicative quotient action is converted into an additive equivalence using the `Additive.toMul` equivalence in both directions. The additive map law is the already proved quotient homomorphism law. Its linearity proof reduces the canonical scalar action to natural repeated addition and applies the additive equivalence's natural-scalar law. No arbitrary linearity assumption or choice of a different module is used.

`linearConjugationHom_mk` proves the concrete representative formula for the final linear representation. `linearConjugationHom_toMul` relates its value on every additive quotient element to the quotient action. `finrank_eq_dimension` uses definitional agreement of the canonical structures to apply the frozen `layer.factorDimension_eq`; it keeps the stored prime and dimension without a change of field or rank.

If G is soluble, `linearConjugation_range_soluble` proves solubility of the actual image by the surjective range restriction of the actual representation. It does not assume solubility of that image.

## Interface and guard preparation

All declarations live in `ElementaryLayerAction`. The ambient section binders are `{G : Type u} [Group G] {L K : Subgroup G}`. The only additional class assumptions are `[Finite G]` on `finrank_eq_dimension`, and `[Group.IsSolvable G]` on `linearConjugation_range_soluble`.

Public quotient statements explicitly bind the normal structure for `L.comap K.subtype`. Public linear statements additionally bind, in order, the canonical CommGroup structure, the fact that the stored prime is prime, and the canonical Module structure. `DECLARATIONS.json` records all 23 declarations, their exact written headers, the ambient binders, and the source primitive references that need root qualification in future guards. No guard or verification request is created here.

## Reproduction and remaining obligations

`assemble.py` hash-checks both frozen components, appends the extension to the exact complete base, checks that each occurs once and that only one Mathlib import exists, and calls the unchanged lexical policy function. It does not launch a compiler, install a runtime, read another repository, change a request, or dispatch a job.

The current official quotient documentation supports the selected quotient-map interface, but pinned compilation is still necessary. Particular compiler obligations are the explicit letI structures, definitional agreement of the additive and canonical module structures, the quotient representative computation, and the extensionality proofs for automorphism-valued homomorphisms.

This package supplies the actual ambient linear action required for the later induced-module filtration. It does not construct the block-kernel filtration embedding, prove the quantitative induced-module generator saving, produce an ordinary generating tuple with the target saving, or solve the global counting target. The representation can have a kernel; K is explicitly proved to lie in it, and no faithful action is asserted.
