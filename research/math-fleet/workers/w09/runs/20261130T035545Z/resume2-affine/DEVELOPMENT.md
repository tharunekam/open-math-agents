# Translation normalizers and explicit affine coordinates

## Outcome and verification status

`TranslationNormalizerAffine.lean` is a complete standalone Lean candidate with 22 theorems and 13 definitions. Its main result constructs an explicit affine representation from a **given normal, transitive, elementary abelian subgroup** of a concrete soluble permutation group. It proves regularity and faithful coordinates instead of assuming a regular coordinate parameterization.

The candidate is frozen at SHA256 `5cca41d5871d5747b736d88c438ba663fe787b06e56a03b13c33b308c1787bc4` (15,828 bytes, 417 lines), Git blob `c83dc152031c0cf3dc2c82e4ab07e4d591ebbb93`. It has complete proof bodies and no placeholders, extra axioms, target solution declaration, or proof bypass. It has **not** been elaborated, compiled, kernel-checked, or subjected to a Lean axiom audit. `SOURCE_CHECK.json` records only lexical and byte checks. Independent source review is a separate gate.

The code is new research helper work in the sole authorized repository, `tharunekam/open-math-agents`. Earlier frozen counting helpers and the current helper-verification request were not edited. No claim is made that the full primitive classification, coarse-container theorem, or exact H2 target is formally proved.

## Main constructed interface

Let `D : Subgroup (Equiv.Perm α)` and `N : Subgroup D`. The final theorem `exists_soluble_affine_coordinates` assumes:

- `Group.IsSolvable D`;
- normality of `N` in `D`;
- commutativity of the multiplication on `N`;
- a prime `p` and `a ^ p = 1` for every `a : N`;
- a point `x₀ : α` and transitivity of `N` from that point.

The theorem constructs the commutative group structure without changing any subgroup operation, then constructs the `ZMod p` module structure on `Additive N`. Its conclusion supplies an equivalence `e : Additive N ≃ α` and a group homomorphism

```lean
L : D →* (Additive N ≃ₗ[ZMod p] Additive N)
```

such that `e 0 = x₀`, the map

```lean
g ↦ (e.symm ((g : Equiv.Perm α) x₀), L g)
```

is injective, `L.range` is soluble, and for every `g : D` and `x : Additive N`,

```lean
e.symm ((g : Equiv.Perm α) (e x)) =
  e.symm ((g : Equiv.Perm α) x₀) + L g x
```

The linear subgroup is the actual homomorphic image of `D`. Solubility is obtained from the explicit assumption on `D` and the surjectivity of the range restriction. No affine representation, regular-orbit bijection, linear group embedding, or soluble linear image is assumed as an input.

The theorem does not need finiteness. In the intended finite action, the equivalence makes `Additive N` finite, and `D` and `L.range` are finite as well. When `g` fixes `x₀`, its translation vector is zero, so the parameter-injectivity result also gives faithfulness of the linear action on the point stabilizer. That last restriction is a direct consequence; a separately named stabilizer theorem is not included.

## Ordinary mathematical argument

### Normalizing translations forces an additive automorphism

For an additive group `V`, write `τ_a(x) = a + x`. The source defines

```lean
NormalizesTranslations g :=
  ∀ a, ∃ b, g * translation a * g⁻¹ = translation b
```

Evaluating a conjugation identity at `g x` gives

\[
g(a+x)=b+g(x).
\]

Evaluating at zero gives `b = g(a) - g(0)`. Consequently

\[
A_g(x)=g(x)-g(0)
\]

preserves addition. It is bijective, with inverse

\[
y\longmapsto g^{-1}(y+g(0)).
\]

These statements are proved first for arbitrary additive groups, with the right-translation formula `g(x) = A_g(x) + g(0)`. The later prime-field module is commutative, so the requested affine formula is `g(x) = g(0) + A_g(x)`.

The normalizing condition is closed under identity, products, and inverses. In particular, inverse closure is proved from the constructed additive automorphism, rather than inferred from a finite-cardinality argument. Thus the explicitly defined `normalizers` is a genuine subgroup. The code does not claim a separately proved identity with Mathlib's `Subgroup.normalizer` API; it works directly with the equivalent conjugation condition and proves the needed subgroup laws.

### Prime-field linearity and composition

For a `ZMod p` module, every scalar `c` acts by `c.val` repeated additions. The helper proves this first for natural casts by induction and then uses the natural representative of `c`. An additive automorphism preserves repeated addition, so it is a `ZMod p` linear equivalence.

The source then proves that the resulting linear-part map is a group homomorphism. Pointwise, its multiplication identity is

\[
A_{gh}(x)=g(h(x))-g(h(0))
          =A_g(h(x)-h(0))
          =A_g(A_h(x)).
\]

The translation vector and the linear part recover every value of the permutation, so their joint parameter map is injective. Zero-dimensional and trivial-group cases need no separate argument.

### Constructing faithful regular coordinates

The orbit map sends `a : N` to `a(x₀)`. It is surjective by transitivity. If `a(x₀)=b(x₀)`, then `c=b⁻¹a` fixes `x₀`. For any `y=k(x₀)` with `k∈N`, commutativity gives

\[
c(y)=c(k(x_0))=k(c(x_0))=k(x_0)=y.
\]

Since `N` is a subgroup of an actual permutation group, an element fixing every point is the identity. Thus `a=b`, proving bijectivity. The source constructs `regularCoordinates` from that proof and transports the ambient action by

\[
\rho(g)=e^{-1}\circ g\circ e.
\]

Transport respects multiplication and is injective. Both facts have proof bodies.

Normality gives the conjugation witness `g*a*g⁻¹ ∈ N`. In orbit coordinates this yields

\[
\rho(g)\,\tau_a\,\rho(g)^{-1}=\tau_{gag^{-1}}.
\]

The source proves this by evaluating the action, using the group identity `g*a = (g*a*g⁻¹)*g`; it does not assume an affine-coordinate formula. Therefore the transported action lands in the translation normalizers. Composing its faithful homomorphism with `linearPartHom` produces `L`, and the affine formula and faithful parameters follow from the earlier lemmas.

Finally, the explicit exponent-`p` module structure is built using `c.val` repeated addition. The two scalar axioms that reduce modulo `p` use the hypothesis `p • x = 0`; the other module axioms follow from the ordinary repeated-addition laws. This is the exact construction already used in the pinned H3 proof, generalized from `Additive N` to any additive commutative group of exponent `p`.

## Same-repository provenance

The only mathematical proof source consulted for API patterns and adaptation was:

- Repository: `tharunekam/open-math-agents`.
- Pinned commit: `528f38f78a24a16b211dc1bb4b27fe3e1b376221`.
- Path: `proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H3.lean`.
- Git blob: `e37b5d863aa95c31b54984c8e6b60349c2e40626`.
- Exact local copy: `inputs/PrimitiveSolubleH3.lean`, 32,532 bytes, SHA256 `c93eaba51600544589ef550a38e3b3638f8289cb2869dc216d0f30bfda0d8d31`.

The copied input's Git blob was independently recomputed and matched. The candidate imports only `Mathlib`; it does not import the H3 target module or its `OMA.solution` declaration.

| H3 source material | How it is used here |
| --- | --- |
| Normal elementary abelian subgroup, source lines 98–163 | Establishes the upstream structural input available in the existing primitive proof; not copied as a new theorem here. |
| Primitive orbit argument, source lines 329–388 | Establishes the upstream transitivity interface; not assumed to have been newly extracted into a public helper. |
| Regular-orbit bijectivity, source lines 390–411 | Adapted into public `orbit_bijective`, using only transitivity from the chosen base point. |
| Commutative subgroup structure and prime-field module, source lines 414–443 | Adapted into `commGroupOfCommuting` and `primeTorsionModule`. |
| Prime-power cardinality, source lines 446–452 | Identifies the existing finite-dimensional cardinality interface; not re-proved here. |
| Soluble image, source lines 270–271 | Exact `Group.isSolvable_of_surjective` and `rangeRestrict_surjective` API pattern used in the final theorem. |
| Stabilizer conjugation map, source lines 470–499 | Motivates the extension to an actual linear equivalence and homomorphism for the full transported group. The new proof uses the explicit normalization argument. |

No other repository, website, or mathematical paper was read for this candidate. The normalizer construction, its linear-part homomorphism, and the assembled affine-coordinate statement were developed in this session; no novelty claim is intended.

## Remaining formal work for coarse containers

This helper addresses the affine-coordinate step. The following remain separate formal obligations:

1. Extract or reuse the existing H3 primitive-action argument as a public theorem producing the normal elementary abelian subgroup and its transitivity from the intended primitive/soluble hypotheses. The present theorem takes those structural inputs explicitly.
2. In finite degree, transport the resulting vector space to one fixed standard model `(Fin d → ZMod p)`, with `p^d` equal to the degree, and transport the linear subgroup accordingly. This requires finite-basis coordinates and their compatibility with the permutation relabelling. The present source constructs the correct vector space and coordinates, but does not select that canonical basis.
3. Define the full affine container associated with a soluble linear subgroup and prove its transitivity and solubility, then identify the represented group as a subgroup of it. The formula here gives the required pointwise containment data; a dedicated semidirect-product or affine-group API wrapper is not included.
4. Construct the imprimitive block transporter embedding into a wreath product and iterate it with one common primitive factor per level.
5. Combine these structural families with the separately developed generator, linear-cardinality, chain-count, and finite-dependent-family helpers. Their kernel acceptance remains a separate verification matter.

The large-orbit generator theorem and the previously retained soluble-order input remain dependencies of the overall counting target. This candidate does not claim their replacement.

## Specific elaboration risks to check

The ordinary algebra is explicit, but exact Lean acceptance remains open. The most relevant checks are:

- The definition-level reductions for multiplication and inverse of `Equiv.Perm`, and for composition in the linear-equivalence automorphism group, in the `change` steps.
- The general `AddEquiv.map_nsmul` and `map_sub` interfaces. The H3 source confirms the same repeated-addition argument for `AddMonoidHom`; this candidate uses its additive-equivalence version.
- The scalar representative simplification `(c.val : ZMod p) = c` from `[Fact p.Prime]`, and the constructor fields for `LinearEquiv`.
- The repeated `letI` structures in the final theorem's type and proof: the commutative extension must remain definitionally compatible with the original subgroup group, and the explicit prime-torsion module must match in the homomorphism composition.
- The definitional use of `e 0 = x₀` in the final faithful-parameter and affine-formula proofs.

No local Lean executable was invoked or sought. The next verification action is independent exact-byte review followed by the existing unmodified helper-verifier route, using explicit expected-type guards and actual axiom reports. Do not label this candidate compiled or accepted before that evidence exists.
