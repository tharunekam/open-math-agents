# Independent review: canonical per-degree affine family

## Verdict and exact source identity

**Verdict: pass ordinary mathematics and source review only. No concrete correction requested.** The source bytes are unchanged, and no hash has been superseded.

| Reviewed artifact | SHA-256 | Bytes |
| --- | --- | ---: |
| `resume2-canonical-affine/CanonicalAffineFamilyExtension.lean` | `d590a24c4b40cbd965ff197011e5d8760eb89eabeec40f5db9f6c00244934ef4` | 7,930 |
| `resume2-canonical-affine/CanonicalAffineFamily.lean` | `8e1d3b6fc9b770792bfe7ee8b13b91dd8f176ad38b5f614cd2fcb4361a9eb82f` | 78,030 |
| `resume2-canonical-affine/INPUTS.json` | `6d35bdd265d434343902fa1c1ef8b29679b7bb6d665293179ea20931eff8b9ba` | 1,009 |

The new extension contains 11 public theorems, 4 definitions, 6 abbreviations, and 6 instances. Its assembled bundle contains 98 public theorems, 2 private supporting theorems, 32 definitions, 6 abbreviations, and 6 instances. Every new declaration body was read, as were the precise upstream theorem statements and relevant bodies used by the new composition.

This review is independent of the coordinator's authorship of the new extension. The reviewer previously authored the linear-cardinality component that is copied into the bundle; this is therefore **not** represented as a new independent proof review of all 98 inherited declarations. The scope is the 11 new theorems, their definitions and instances, the compatibility of their uses of the pinned interfaces, and exact assembly of the supplied previously reviewed inputs.

No Lean compiler, kernel check, or actual axiom-report execution was performed. Passing the unchanged adapter's lexical source policy and checking source-level proof steps do not establish elaboration. No verification request was added or modified, and neither the current 56-pair batch nor the next 58-pair batch was merged with this component.

## Family construction and finiteness

`Data` consists of a prime `p` and a positive exponent `d`. `Presentation n` filters this data by `p^d = n`. The input theorem `PrimePowerPresentation.presentation_subsingleton` proves that this type is subsingleton, using both primality and positivity of the exponent. Thus the family index cannot acquire an extra factor from different descriptions of the same prime power.

`Vector a` is the actual standard vector space `Fin d → ZMod p`; `Linear a` is its linear automorphism group. `LinearFamily a` is the subtype of actual subgroups of that group satisfying `Group.IsSolvable`. The final index is the dependent sum of these soluble linear subgroups over `Presentation n`.

The finite instances have concrete mathematical inference routes:

- The presentation type is finite because it is subsingleton, including when it is empty.
- The vector type is a function type between finite types. Its prime proof is recovered from `a.2.1` and installed for the finite-field instances.
- The linear group injects into the finite function type through `DFunLike.coe`.
- Its subgroup type, the soluble subgroup subtype, and the dependent sum over a finite presentation type are finite.

The `inferInstance` bodies use reducible aliases for these standard constructions. They do not mathematically assume their own desired finite conclusion. Whether every expected instance is selected by the pinned elaborator remains a runtime check; the review found no concrete circularity or missing mathematical finite hypothesis.

The actual family is `Set.range (container n)`. It is finite as the image of the finite `Index n`; the range-cardinality helper explicitly constructs the finite range instance from the surjective map onto the range. Independently, it is a subtype of the finite collection of subgroups of the finite permutation group on `Fin n`. Consequently the use of `Nat.card` here is a bound on a genuinely finite family, rather than a potentially vacuous zero cardinal of an infinite type. There is no named `family_finite` instance in the extension, but the result has these concrete inference/proof routes and no additional finiteness assumption is needed mathematically.

## Cardinal bounds

`vector_card` identifies the vector-space cardinal with `p^d` using finite function cardinality and the cardinal of `ZMod p`. `card_presentations_le_one` injects the presentation type into `PUnit`, justified by the supplied subsingleton instance.

For `card_linear_family_le`, the source first embeds the soluble subgroup subtype into all linear subgroups. It then applies the previously proved unconditional finite-field linear-automorphism subgroup bound. The desired exponent is obtained from the actual vector cardinal formula:

\[
|V|=|\mathbf F_p|^{\dim V}=p^d.
\]

The proof does not assume the desired subgroup inequality as an input. It avoids needing a separate syntactic `finrank (Fin d → ZMod p) = d` rewrite: `Module.card_eq_pow_finrank`, together with `vector_card`, directly identifies the power that occurs in the bound.

The dependent-sum estimate then gives

\[
|\mathrm{Index}(n)|
\le |\mathrm{Presentation}(n)|\,2^{64n}
\le 2^{64n}.
\]

`card_family_le` passes from the index type to its actual image family, so duplicate construction indices could only lower the family cardinal. There is no required injectivity of the map from linear subgroups to labelled affine containers.

Each presentation has one fixed chosen `label : Vector a ≃ Fin n`. The index does not enumerate these labels. Primitive coverage is allowed a final coordinate equivalence, so different primitive actions can use their own final relabelling into that same fixed family. This is the reason there is no factorial or conjugacy-class count hidden in the stated estimate.

## Containers are actually soluble and transitive

`container n i` is the image of `AffineContainer.affineSubgroup H` under conjugation by the inverse of the fixed vector-space label, where `H` is the soluble linear subgroup contained in `i`.

The nested projections are consistent:

- `i.1` is a presentation.
- `i.1.1` is its prime-power data.
- `i.1.1.1.1` is the prime `p`.
- `i.1.1.2.1` is the proof of `p.Prime`.
- `i.2.1` is the linear subgroup `H`.
- `i.2.2` is its solvability proof.

The prime `Fact` installed in all three container declarations therefore refers to the same field underlying the index's linear group. The base ring/module structures of the standard function space agree with the linear-equivalence types used by the affine wrapper; this remains a definitional-agreement check for the compiler.

`mapOnto` is a genuine homomorphism from a subgroup `H` onto its image under any group homomorphism. Its image-membership witnesses have the correct orientation `f y = x`. In `mapOnto_surjective`, `Subtype.ext hyx` proves precisely the required equality from such a witness. The one and multiplication fields similarly use the correct underlying homomorphism equalities.

`subgroup_map_isSolvable` applies the soluble-image theorem to this proved surjection. `container_isSolvable` obtains the solvability of the actual full affine subgroup from its soluble linear part, using the pinned affine-container theorem, then transfers it to the conjugated image. It does not merely assert that the embedded primitive subgroup is soluble, and it does not assume that the full affine container is soluble.

For transitivity, `AffineContainer.affineSubgroup_transitive` gives an element sending the inverse label of `x` to the inverse label of `y`. The proof maps that actual member through the coordinate homomorphism. The target pointwise equation reduces to

\[
\operatorname{label}(g(\operatorname{label}^{-1}(x)))=y,
\]

which follows from the chosen element's action and the label inverse law. The direction of conjugation is correct for the intended action on `Fin n`.

`family_properties` eliminates the range-membership witness and combines these two properties for every actual member of the family.

## Primitive coverage

The coverage theorem assumes an actual finite nontrivial domain, a concrete soluble permutation subgroup, and `PrimitiveSolubleAction.IsPrimitive D`, with a specified point and the equality between its finite cardinal and `n`.

The pinned `primitive_soluble_standard_model` theorem supplies:

1. A prime `p` with its `Fact` witness and an exponent `d ≥ 1`.
2. The actual equality `Fintype.card α = p^d`.
3. Coordinates `E : (Fin d → ZMod p) ≃ α`.
4. A linear homomorphism `A` whose actual range is soluble.
5. The affine formula for every original group element in those coordinates.

The extension uses the positive-exponent proof to construct the data value `a`, the cardinal equality to construct `t : Presentation n`, and the actual subgroup `A.range` with its supplied solvability proof to construct `i : Index n`. It neither assumes an affine embedding as a new hypothesis nor discards the solvability restriction in the index.

For each `g`, the exact affine formula gives membership of `inCoordinates E g` in `AffineContainer.affineSubgroup A.range`. The translation parameter is `E.symm (g x₀)` and the linear parameter is `A g`, with the range witness `⟨g,rfl⟩`. This matches the affine wrapper's membership theorem directly.

The final coordinates are

\[
e=E\circ\operatorname{label}^{-1}:\operatorname{Fin}(n)\simeq\alpha.
\]

The subgroup-map witness is `inCoordinates E g`. Its required equality states that transporting this permutation through the fixed label equals `inCoordinates e g`. After evaluation at a point, both expressions reduce to

\[
\operatorname{label}\bigl(E^{-1}(g(E(\operatorname{label}^{-1}(x))))\bigr).
\]

Thus the final `ext x; rfl` has a coherent definitional target. The dependent `letI : Fact p.Prime := hp` inside the upstream existential theorem is reinstalled after destructuring it; the same proof witness is used by the index. No concrete mismatch was found in that dependent setup.

The stronger joint affine-parameter injectivity supplied by the upstream theorem is not used by this coverage proof. This is appropriate: membership in a container only needs the actual coordinate equivalence and affine formula, while faithfulness of the relabelled action is already inherited from the concrete permutation action and the equivalence.

## Degree boundaries and recursive compatibility

The index uses only primes and positive exponents, so it has no elements at degrees zero or one. The corresponding family is empty; its cardinal bound and member properties remain valid. This file does not supply the singleton container needed for the degree-one base of the eventual transitive recursion. That base must remain the separate empty-chain construction, as already planned.

For a nontrivial primitive action, the upstream theorem forces its degree to be a positive prime power, so the empty families at other degrees do not weaken coverage. No nontrivial primitive action is silently excluded by an additional unproved numerical premise.

The interface fits the planned factorization counting scheme: each factor index `Index q` is finite and has cardinal at most `2^(64*q)`, while `container q i` is a soluble transitive group on a fixed `Fin q`. The remaining recursive construction must prove its common product labels, full iterated wreath containment, and the degree-list conditions. This source supplies the primitive per-degree family only; it does not by itself establish the final `2^(65*n)` transitive-container family or the larger H2 target.

The recursive-family author was sent these exact interfaces and hashes, with the degree-one base condition explicitly called out. No recursion proof was assumed in reviewing this component.

## Exact assembly and source-policy evidence

All four paths in `INPUTS.json` were read locally and checked against their full SHA-256 values:

| Input | SHA-256 |
| --- | --- |
| `PrimitiveStandardAffine.lean` | `f3616df9ca84023a7b22951303defff12d71cb16933917b74ee99e463a39a7d5` |
| `AffineContainerExtension.lean` | `f5412febf95ac5a2f9c7a434975e14aeb49107ec699ecfda6caed11c1b4da4d7` |
| `LinearAutomorphismSubgroupBound.lean` | `020c981aaca41ce522290a8fbed4e7545e48da0ca4aea1b58e350ad58e9634d9` |
| `FiniteDependentFamilyCount.lean` | `0b0ed85f73aed9476db752e904b39710fdf10cdb9659d09a1183465427ccfdda` |

The entire bundle was independently reconstructed from the fixed header, these four bodies in order, and the new extension. The documented transform removes only an initial `import Mathlib` when present and normalizes outer blank lines. Reconstructed bytes equal the supplied bundle exactly. Each normalized input body and the extension occur once. There is one import, `Mathlib`.

The unchanged helper adapter at SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf` passed the exact full bundle through its source policy. The extension was checked as part of those exact bundle bytes; it is intentionally not a standalone import-bearing compilation unit. This check rejects the adapter's forbidden tokens but is not a Lean parser or a compiler result.

`BYTE_AND_POLICY_CHECK.json` contains the complete source identities, input Git blobs, counts, byte reconstruction result, and policy evidence. No candidate secret values or private data were involved; all inputs are exact local generated work/source copies for the sole permitted `tharunekam/open-math-agents` repository. This review made no new remote reads and no remote writes.

## Remaining actual elaboration checks

The main concrete unexecuted checks are:

- Finiteness instance resolution through the reducible presentation, vector, linear-group, subgroup, and dependent-sum aliases.
- The prime `Fact` installations, including the nested index projections and dependent existential unpacking.
- `Module.card_eq_pow_finrank` and the finite-dimensional function-space instance at the pinned Mathlib version.
- `Nat.card_fun`, `ZMod.card`, and `Fintype.equivFinOfCardEq` with the inferred finite instances.
- Reducibility of subgroup-map witnesses and the direct coordinate extensionality proof in primitive coverage.

These are recorded as runtime obligations, not as observed failures. No source correction was justified by the review, and the original frozen source hashes remain the final reviewed hashes.
