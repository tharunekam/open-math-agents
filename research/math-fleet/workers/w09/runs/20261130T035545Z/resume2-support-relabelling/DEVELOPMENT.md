# Finite labels for the actual support groups

## Frozen candidate

`SupportRelabelling.inc` is frozen at SHA-256 `205ee236883ba31848ef36f8ae4362906239c09dee433913da63251fb3d66b5d`, 9,067 bytes, 193 lines, ten new public theorems and two definitions. The standalone bundle `SupportRelabelling.lean` is frozen at `5935e1e81df3a5a344bb5bbd8170cbd9080a6319dabba63405bacb59bd2558c9`, 229,879 bytes. The exact previously reviewed support-split body `fa8478a4…` appears once, followed by the new extension.

This package awaits independent source review and pinned Lean verification. No compiler, kernel, or actual axiom-report result is claimed. It creates no requests, guards, workflow changes, or remote writes.

## Closed integration interface

The exact target H2 supplies a local estimate only for a soluble subgroup of `Equiv.Perm (Fin m)`, with every library orbit cardinality below C. The support split produces actual permutation groups on finite support subtypes. This package proves the transport between those two concrete representations; it introduces no additional counting hypothesis.

The theorem `small_orbit_bound_of_fin` takes the literal H2 local premise and proves the same estimate for a soluble permutation subgroup on any finite type α, with degree `Nat.card α`. It assumes no `Nonempty α`, positivity of C, or nonnegativity of the error function g.

The specialization `actual_small_support_bound` uses the previously proved actual small-image solubility and the exact `MulAction.orbit` bounds. Therefore the local estimate needed by the kernel-lift reduction follows from the exact H2 hypothesis, including an empty small support.

## Proof components

`subgroup_map_bijective` proves by explicit map/comap membership that a bijective group homomorphism induces a bijection on actual subgroups. `mapOnto_injective` adds injectivity to the existing surjective map from H to `H.map f` when f itself is injective. Consequently both the group's cardinality and the cardinality of its subgroup type are unchanged by an injective embedding into its actual image. No finiteness assumption is needed for these cardinal-congruence statements.

`coordinateOrbitEquiv` is an explicit equivalence from the library orbit type of the conjugated group to the original orbit type. Its forward map is the coordinate equivalence and its inverse is the inverse coordinate equivalence. The existing conjugate-orbit characterization supplies the membership proofs. Thus the orbit cardinalities agree exactly.

`finiteLabel α` chooses one equivalence `Fin (Nat.card α) ≃ α` using the existing finite-cardinality pattern. On a zero-cardinality type this is still an equivalence; no point has to be chosen. Conjugation along this equivalence gives a soluble image on the required finite label set. The subgroup-cardinality equality and orbit-cardinality equality then allow the Fin-only hypothesis to be applied literally.

## Order transport and combined local theorem

`soluble_order_bound_of_fin` transports a separately proved Fin-only soluble-group order estimate to an arbitrary finite support type, using the actual group-cardinality equality. It does not prove or introduce an order estimate as an axiom.

`actual_support_product_order` applies that input to the two actual soluble support images and uses their proved degree sum. From `|A| ≤ 2^(2*d₁)` and `|B| ≤ 2^(2*d₂)`, it derives `|A||B| ≤ 2^(2*n)`.

The final `count_same_orbit_from_fin_hypotheses` concludes exactly

```lean
(Nat.card {D : Subgroup (Equiv.Perm (Fin n)) //
  D ≤ LabelledOrbitContainers.container n i ∧
  OrbitContainerAssembly.orbitRelation D =
    OrbitContainerAssembly.orbitRelation (LabelledOrbitContainers.container n i)} : ℝ)
  ≤ (2 : ℝ) ^ ((n : ℝ)^2 / 16 + g n)
```

Its inputs are the literal H2 local hypothesis, a separately proved Fin-order estimate, monotonicity of g, a common tuple length k with `32*k ≤ largeDegree`, and short generation only for subgroups of the actual large image whose permutation images retain the required large orbits. The exact support split, fixed-label transports, kernel-lift encoding, and exponent arithmetic are already supplied. The large-orbit generation input remains unresolved and explicit. The separate container-order development is responsible for proving the finite order theorem, so no external Dixon theorem is asserted here.

## Provenance and checks

All source reads were bounded to existing local files for the sole authorized `tharunekam/open-math-agents` project. The map-onto helper, coordinate conjugation, finite-label construction pattern, and cardinal APIs are present in the previously generated same-repository bundles. No other repository, private source, or new external documentation was read.

`INPUTS.json` records the exact source dependency and assembly. `SOURCE_CHECK.json` records byte hashes, theorem counts, a lexical delimiter check, the unchanged adapter's source-policy check, and the 262,144-byte source cap. The extension policy check prepends `import Mathlib`; the complete bundle contains that import once. These checks are not Lean parsing or elaboration.

The main remaining source-review points are the direction of the coordinate equivalence, reduction of library orbit membership to the explicit permutation witnesses, subgroup-map bijectivity, and natural/real coercions in the support-product order calculation. All frozen prior mathematics and both existing requests remain unchanged.
