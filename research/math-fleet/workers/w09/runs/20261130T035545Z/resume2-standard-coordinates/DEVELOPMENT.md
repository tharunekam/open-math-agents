# Fixed standard vector coordinates and prime-power degree uniqueness

## Outcome and status

This package completes the source-level coordinate bridge from the constructed elementary abelian vector space to the fixed model `Fin d → ZMod p`. It also proves uniqueness of a positive prime-power degree presentation. The complete bundle starts from a finite nontrivial primitive soluble permutation group; it does not assume an affine representation or a basis coordinate map as a final hypothesis.

| File | Frozen SHA256 | Contents |
| --- | --- | --- |
| `StandardAffineCoordinates.lean` | `8a1abb2838ed24ef0a00ef614d1b44d3be8b0056e6d14009d70d6976ccca0cbc` | 15 theorems and 5 definitions; 7,582 bytes, 197 lines. |
| `PrimePowerPresentation.lean` | `fec4bf0d94efbd0c29a801a35166a58b01246b083bb6bd34aa8c03be1718ce81` | 3 theorems and 2 definitions; 1,474 bytes, 42 lines. |
| `PrimitiveStandardAffine.lean` | `f3616df9ca84023a7b22951303defff12d71cb16933917b74ee99e463a39a7d5` | Standalone composition bundle; 46 theorems and 22 definitions, 36,781 bytes, 931 lines. |

All proof bodies are present. The candidates have not been elaborated, compiled, kernel-checked, or subjected to actual axiom reporting. Local checks verified lexical policy, balanced delimiters, and exact inclusion of the frozen dependencies. Independent exact-byte source review by `/root` passed without a requested correction; its record is `../resume2-standard-review/REVIEW.json`, SHA256 `8467902f3e874235ceb55ecdd4ff1fd6054449c69f9afa419c42b1ffb52f62c2`, with detailed report SHA256 `79bf14c44c77c52f25adc795ee80754d6e5f4ad2f86b6a7da0fa275fba973b12`. The existing unmodified helper-verifier remains the separate compilation gate. No existing frozen source or verification request was changed.

## Final standard-model theorem

`StandardAffineCoordinates.primitive_soluble_standard_model` assumes:

- `[Fintype α]` and `[Nontrivial α]`;
- a concrete permutation subgroup `D : Subgroup (Equiv.Perm α)`;
- `[Group.IsSolvable D]`;
- the explicit `PrimitiveSolubleAction.IsPrimitive D` condition from the previous package;
- an arbitrary chosen base point `x₀ : α`.

It constructs a prime `p`, a positive integer `d`, an equivalence

```lean
E : (Fin d → ZMod p) ≃ α
```

and a group homomorphism

```lean
A : D →* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))
```

such that `Fintype.card α = p ^ d`, `E 0 = x₀`, and `A.range` is soluble. It proves injectivity of the joint translation/linear parameter map and the full formula

```lean
E.symm ((g : Equiv.Perm α) (E x)) =
  E.symm ((g : Equiv.Perm α) x₀) + A g x.
```

The linear map `A` alone is not asserted to be faithful. Its translation kernel is consistent with the affine representation. The pair of translation vector and linear part is faithful.

This theorem composes the frozen primitive-affine result with a fully proved generic transport theorem. The older result constructs the normal elementary abelian subgroup and its module. Positive finrank, already proved there, supplies finite-dimensionality using the documented `FiniteDimensional.of_finrank_pos`. The new theorem then chooses the fixed finite-basis coordinates and hides the intermediate subgroup type from its conclusion.

## The coordinate map and conjugation direction

For a finite-dimensional vector space `V` over `F`, the source defines one coordinate equivalence

```lean
(Module.finBasis F V).equivFun
```

to `Fin (Module.finrank F V) → F`. It does not enumerate bases.

For any linear equivalence `c : V ≃ₗ[F] W`, the transported linear automorphism is

\[
C_c(B)=c\circ B\circ c^{-1}.
\]

The Lean definition is `(c.symm.trans B).trans c`; `.trans` applies its left argument first. The source proves that this operation is a group homomorphism and is bijective. The inverse sends `B` to `c⁻¹ ∘ B ∘ c`. The proofs expand the action on a vector and cancel adjacent inverse coordinate maps, making the multiplication direction explicit.

If `e : V ≃ α` gives the original action coordinates, the new coordinate map is

\[
E=e\circ c^{-1},\qquad E^{-1}=c\circ e^{-1}.
\]

The new linear homomorphism is `C_c.comp L`. Applying `c` to the old affine formula gives

\[
E^{-1}gE(x)=c(b_g)+C_c(L_g)(x).
\]

Linearity of `c` proves this equality directly. The new base point remains zero. Injectivity of `c` and of the linear conjugation map preserves faithfulness of the joint parameter pair. The new linear image is the actual range of a group homomorphism from the soluble group `D`, so its solubility follows from the same image theorem already used in H3.

## Why there is no additional basis-choice factor

The transport theorem explicitly proves bijectivity of

```lean
H ↦ H.map (conjugateLinearHom c)
```

between the two types of linear subgroups. Its inverse is constructed using comap and the surjectivity of conjugation. Consequently the source proves the exact equality

```lean
Nat.card (Subgroup (V ≃ₗ[F] V)) =
  Nat.card (Subgroup (W ≃ₗ[F] W)).
```

The equality holds without finite-type assumptions because it comes from an equivalence of subgroup types. In the intended finite-field finite-dimensional application, both subgroup sets are finite and the previously developed subgroup bound applies to the standard model.

One coordinate equivalence is chosen for each vector space. Its choice changes the outer relabelling `E` and conjugates the linear image inside the fixed model. The covering statement existentially quantifies that relabelling; it does not count bases as extra family indices. All represented groups land in affine containers indexed by subgroups of the same standard linear group. This addresses the basis-choice factor specifically; it does not remove the separately accounted factor for labelled conjugates in the eventual counting argument.

## Prime-power presentation uniqueness

`PrimePowerPresentation.prime_power_unique` proves:

```lean
p.Prime → q.Prime → 0 < d → 0 < e →
  p ^ d = q ^ e → p = q ∧ d = e.
```

Because `d > 0`, the prime `p` divides `p^d`, hence `q^e`. Primality of `p` gives `p ∣ q`; primality of `q` and `p ≠ 1` give `p=q`. Powers with base greater than one are strictly increasing in the exponent, giving `d=e`.

The source packages admissible pairs as `PrimePowerPresentation.Data`, proves that the degree function is injective, and proves that each fixed-degree presentation type is a subsingleton. Thus a prime-power degree determines the prime and positive exponent without a further multiplicity factor. The positive-exponent hypotheses are explicit; zero exponents would make every prime yield degree one.

The divisibility and power-monotonicity API patterns come from the already read same-repository H2/H3 proof material: `Nat.Prime.dvd_of_dvd_pow`, `Nat.dvd_prime`, and `Nat.pow_le_pow_iff_right`. No additional external source was needed for this argument.

## Official dependency documentation consulted

The coordinator explicitly permitted current official Mathlib API documentation for this already imported dependency. Only the following documentation pages were opened and used:

1. [Mathlib.LinearAlgebra.Dimension.Free](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Dimension/Free.html): `Module.finBasis`, returning a basis indexed by `Fin` of the finrank.
2. [Mathlib.LinearAlgebra.Basis.Defs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Basis/Defs.html): `Module.Basis.equivFun`, turning a finite basis into coordinates as a function type.
3. [Mathlib.LinearAlgebra.FiniteDimensional.Defs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/FiniteDimensional/Defs.html): the finite-module interpretation of `FiniteDimensional` and `FiniteDimensional.of_finrank_pos`.

These are **current documentation signatures, not validation against the pinned runtime**. The expected Mathlib pin is `0df444a360eaa60ab8c11dca51a86af692955474`; no source checkout or runtime for it was read or installed here. Exact URLs and the verified interfaces are recorded in `API_EVIDENCE.json`.

The first domain-filtered documentation search returned unsolicited hits for a GitHub source page and a different project's documentation. Neither was opened or used. Subsequent retrieval used the direct official URLs above. No GitHub source link from the documentation was followed, and no other project repository was accessed as an input.

## Frozen dependencies and assembly

The complete bundle includes the exact corrected primitive-affine body from `../resume2-primitive/PrimitiveSolubleAffine.lean`, SHA256 `d81532194c8499f4b465180db840a9d2c404ba6564c1dec43db0a66ad2045205`. That body itself contains the exact frozen affine helper `5cca41d5871d5747b736d88c438ba663fe787b06e56a03b13c33b308c1787bc4` and preserves the corrected H3 `Classical`/commutator scope. The primitive source passed independent ordinary-mathematics/source review at `../resume2-primitive-review/REVIEW.json`, SHA256 `e978cb8e953663d7e3216c01018b2244b99b44b29f99514f3af0d413603bae18`; that review makes no compiler claim.

The same-repository mathematical source remains H3 at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, blob `e37b5d863aa95c31b54984c8e6b60349c2e40626`, path `proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H3.lean`. The earlier package retains its exact copy and provenance. The arithmetic API examples from H2 are in the pinned A117547 proof inputs already reviewed in this session.

`build_bundle.py` verifies the three component hashes and copies their bodies exactly once, removing only the shared first `import Mathlib` line. It then adds the new standard-model composition theorem. Its paths are based on `__file__`; it invokes no Lean command, network operation, or external write.

## Remaining verification and structural work

The main new elaboration checks are the finite-basis API at the pinned revision, field-induced `Module.Free` and rank-condition instances, `LinearEquiv.trans` composition reductions, subgroup map/comap witness coercions, and the dependent `Fact`/module instance packaging in the final composition. Current documentation and source inspection do not settle those compiler obligations.

This package does not construct the full affine-container subgroup or the imprimitive wreath recursion. Other workers own those components. The final container-family and subgroup-counting assembly, including the retained large-orbit generator theorem and the applicable soluble-order input, remains separate. No exact H2 target acceptance or new theorem novelty is claimed.

The next action for this independently source-reviewed package is existing helper-verifier compilation with actual axiom reports. The author's next assigned task is independent review of the separately frozen wreath-action source; that review does not alter these candidates.
