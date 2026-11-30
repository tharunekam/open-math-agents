# Independent review: certificate transport and two-projection assembly

## Verdict and frozen source

**PASS for ordinary mathematics and source review only, with no concrete correction requested.** This is an independent review by `/root/counting_formalization` of code authored by `/root/live_proof_review`. No Lean elaboration, kernel acceptance, actual axiom report, or proof of the quantitative large-orbit generator theorem is asserted.

The core standalone source is `resume2-large-orbit-transport/NormalSeriesTransport.lean`, SHA256 `05923484271c56a24dbdb9dd300349a87453a0ea3dd8635df961c81a3425ea79`, 30,959 bytes / 724 lines. Its new extension is `NormalSeriesTransport.inc`, SHA256 `817f7e4d956197f02815d4b4a2c97bbda1cebc0d3c04e397bc9a13534ca81f0d`, 16,190 bytes / 377 lines.

The two-projection integration is `TwoProjectionCertificate.lean`, SHA256 `8e8bbf59dda4e8cd9f31f658e88e27550ebea55ef7fe1c1ae55b8ae53f75c45b`, 33,915 bytes / 792 lines. Its new fragment is `TwoProjectionCertificate.inc`, SHA256 `9d1a6da196fd088e7711d4bb567d1e2e98ebcb7e33ee0a5219882298037f3d47`, 2,956 bytes / 68 lines.

I read all nineteen new core theorem bodies and all twelve core definitions, including the definitions that construct certificates by proof and induction. I also read all three new integration theorem bodies and its certificate-returning definition. The resulting review covers twenty-two new theorem bodies and thirteen definitions. I read the underlying `AbelianLayer`, `Certificate`, concatenation, augmentation, and ordinary-tuple extraction interfaces in the already reviewed base. The base itself is preserved byte for byte at SHA256 `a27b570c4ae822691772e3733d61291d74f0fe256ac285315c4112e34571c240`, with root's independent review SHA256 `c7e6c3605da2718f5e0a7a1bccba014c2b84cc1e33834dd3bd064da207b89e12`.

## What the certificates assert

An `AbelianLayer L K` stores normality of both endpoints in the full ambient group, inclusion `L ≤ K`, an actual finite tuple in `K`, commutators of elements of `K` lying in `L`, and generation of `K` modulo `L` by all ambient conjugates of the stored tuple. The length is a natural number stored with that tuple.

A `Certificate L K c` is an actual finite constructor tree of those layers, with a normal reflexive endpoint as the zero-cost constructor. A step stores the upper layer first and adds its tuple length to the lower certificate's cost. The reviewed base extracts an ordinary generating tuple only from a certificate running from bottom to the whole ambient group. It does not identify ambient normal generation of a proper normal subgroup with ordinary generation of that subgroup.

The transport source retains this distinction. The restricted pullback keeps the certificate ambient group equal to the full source group `G`, even when the upper endpoint is a proper normal subgroup `T`. The two-projection construction likewise returns a kernel certificate in ambient `G` and uses it only in a final bottom-to-top assembly.

## Normality, joins, and conjugate closures

1. **`normal_comap_explicit`.** A conjugate in the source maps to the corresponding conjugate in the target. The target subgroup's explicit normality proof applies with argument order element, membership, ambient conjugator. Applying `map_mul` and `map_inv` proves source comap normality. No surjectivity is needed.
2. **`normal_inf_explicit`.** Both components of an intersection remain closed under the same full ambient conjugator. The proof directly pairs the two membership proofs.
3. **`normal_map_explicit`.** An image element is represented by an actual source member. The target ambient conjugator is lifted using surjectivity of the full map, after which normality of the source subgroup gives a valid conjugate witness. Surjectivity is retained explicitly; the source does not claim that arbitrary homomorphic images of normal subgroups are normal in an oversized codomain.
4. **`map_sup_explicit`.** The forward inclusion pulls the target join back to a subgroup containing both source subgroups; the reverse inclusion maps witnesses from each source factor into the source join. The actual image equations use the correct `π g = target` direction. This identity needs no surjectivity and is proved locally.
5. **`map_closure_conjugates_explicit`.** In the forward direction, a source conjugate `g*xᵢ*g⁻¹` maps to the target conjugate `π(g)*yᵢ*π(g)⁻¹`. In the reverse direction, each target conjugator is lifted through the surjective map; the chosen source tuple entries already satisfy `π(xᵢ)=yᵢ`. Thus the image of the actual source conjugate closure equals the target conjugate closure. Surjectivity is used for all ambient conjugators, not merely for the selected tuple entries.

These are the exact closure and normality facts needed for the subsequent constructions. Their conclusions are not left as unproved transport hypotheses.

## Restricted pullback inside a normal subgroup

6. **`pullback_generation_within`.** The hypotheses are a surjective ambient homomorphism `π : G →* B`, a normal source subgroup `T`, target subgroups `L ≤ K` with `K ≤ T.map π`, tuple lifts `xᵢ ∈ T` with images `yᵢ`, and target generation modulo `L` by conjugates of `y`.

Let

\[
S=(T\cap\pi^{-1}(L))\vee\langle\text{all }G\text{-conjugates of }x\rangle.
\]

Normality of `T` puts every conjugate of a tuple entry in `T`, so `S ≤ T`. For `b ∈ L`, the inclusion `L ≤ K ≤ π(T)` supplies a preimage in `T`; because its image is in `L`, that preimage lies in the lower term and hence in `S`. This proves `L ≤ π(S)`. The proved conjugate-closure image identity gives the other part of target generation, so `K ≤ π(S)`.

For `g ∈ T ∩ π⁻¹(K)`, choose `h ∈ S` with `π(h)=π(g)`. The source proof correctly uses the noncommutative difference `h⁻¹*g`. It belongs to `T`, and its image is the identity, which lies in `L`. Therefore it is in the restricted lower endpoint. The identity `h*(h⁻¹*g)=g` then places `g` in `S`. No commutation of `h` and `g` is assumed, and kernel elements inside `T` are absorbed by the lower endpoint rather than discarded.

The premise `K ≤ π(T)` is used for the lower-target lift and is mathematically sufficient. No stronger surjectivity of `T` onto the full codomain is required.

## Actual tuple lifts and layer construction

`liftTupleWithin` is an explicitly noncomputable pointwise choice of a witness to `yᵢ ∈ T.map π`.

7. **`liftTupleWithin_mem`.** The first component of `Classical.choose_spec` proves that the selected entry belongs to `T`.
8. **`liftTupleWithin_map`.** The second component proves that its actual image is the prescribed `yᵢ`. Both lemmas use the same witness proposition as the definition.

`pullbackLayerWithin` uses these exact selected entries to construct a layer from `T ∩ π⁻¹(L)` to `T ∩ π⁻¹(K)`. Normality comes from the proved intersection/comap facts. Endpoint inclusion follows from the original layer inclusion. Tuple membership combines membership in `T` with the image equation and original upper-endpoint membership. For commutators, the first component is the explicit iterated group-product membership in `T`; the second maps the commutator and applies the target layer's commutator field. The generation field is the just-proved restricted pullback theorem.

9. **`pullbackLayerWithin_length`.** The constructed record stores precisely the original natural length, so this equality is reflexive after unfolding.
10. **`pullbackLayerWithin_tuple_map`.** The tuple is the chosen pointwise lift. Its stated index type is `Fin layer.length`; the constructed layer's length reduces to that same natural number. The proof is the exact tuple-image lemma with the same covering witnesses. There is no padding, truncation, or extra generator.

Empty tuples are included. The pointwise witness choice has no inputs when the index is `Fin 0`; it never attempts to choose a nonexistent element at an impossible index.

## Certificate pullback and exact cost

`pullbackCertificateWithin` inducts on the actual certificate, after generalizing the upper-image-cover hypothesis. In the reflexive case it returns a reflexive certificate at the restricted comap endpoint and proves that endpoint normal. At a step it transports the upper layer and passes `layer.lower_le_upper.trans hcover` to the induction hypothesis for the tail. The new layer length is definitionally the old length, so the indexed total cost remains exactly `c`.

`pullbackCertificate` specializes to `T = ⊤`. It proves the top subgroup normal directly, obtains upper-image coverage from ambient surjectivity, and simplifies the two top intersections. It does not infer surjectivity onto the codomain from a weaker image hypothesis.

11. **`comap_bot_eq_kernel`.** Both membership predicates reduce to `π g = 1`.
12. **`comap_top_eq_top`.** Every source element maps into the target top subgroup; the proof establishes both inclusions.

`certificateOfKernelAndQuotient` pulls a target bottom-to-top certificate of cost `b` back to a source certificate from the actual kernel to top. It then concatenates a given source bottom-to-kernel certificate of cost `a`. The reviewed constructor convention makes the cost **`b + a`**, and the source's return type states that exact order.

13. **`generating_tuple_of_kernel_and_quotient_certificates`.** The assembled certificate has bottom and top as its endpoints, so the reviewed ordinary-generating-tuple extraction theorem applies at length `b + a`. The proof does not separately demand or derive an ordinary tuple for the kernel alone.

## Actual ranges and injective normal images

14. **`rangeRestrict_kernel_eq`.** Membership in the kernel of `π.rangeRestrict` is an equality of range-subtype values. Applying the subtype value map gives the original kernel equation. Conversely, subtype extensionality upgrades that original equation to equality with the range identity. Both directions preserve the exact underlying kernel.

`certificateOfKernelAndRange` changes the codomain ambient group to `π.range`, rewrites its kernel using this equality, and invokes the proved surjectivity of `rangeRestrict`. Its input image certificate is explicitly a certificate in that actual range group. The original codomain may be larger than the image.

15. **`generating_tuple_of_kernel_and_range_certificates`.** Bottom-to-top extraction from that certificate gives exactly `Fin (b + a)` ordinary generators, with no original-codomain surjectivity assumption.
16. **`inf_comap_map_self`.** The upper endpoint identity `T ∩ π⁻¹(π(T)) = T` follows from intersection projection in one direction and the image witness `g` for each `g ∈ T` in the other. No injectivity assumption is needed.
17. **`inf_comap_bot_of_injective_on`.** If `π` is injective on the subtype `T`, an element of `T` mapping to one equals the identity of `T`, because their images agree. Projection of that subtype equality proves the underlying element is one. Thus the restricted lower endpoint is bottom.

`certificateOfInjectiveNormalImage` combines these endpoint identities with restricted pullback. The source map is still surjective on the full ambient groups; it is only required to be injective on `T`. A certificate from bottom to `π(T)` in ambient `B` becomes a certificate from bottom to `T` in ambient `G`, preserving the exact cost. This is the needed action-preserving transport; it does not shrink the ambient conjugator group to `T` and does not turn normal generation into ordinary generation prematurely.

## Image and equivalence transport

`mapLayerSurjective` sends each stored tuple entry to its actual image and retains its natural length. Endpoint normality uses the proved surjective-image normality theorem. Endpoint inclusion and tuple membership use actual map witnesses. Two elements of the mapped upper subgroup have source witnesses in `K`; mapping their commutator produces a witness in the mapped lower subgroup. The generation field maps the original inclusion, then uses the locally proved map-of-join and map-of-conjugate-closure identities.

18. **`mapLayerSurjective_length`.** The stored length is unchanged by definition.
19. **`mapLayerSurjective_tuple`.** Every entry is exactly `π(layer.tuple i)` by definition.

`mapCertificateSurjective` transports the reflexive endpoint or each layer of a step by induction. The exact cost index remains `c`. Collapsed image layers are permitted: the source does not require strict endpoint inclusion, and the original tuple length may remain redundant after mapping.

`mapCertificateRange` first changes the codomain to the actual range and uses range-restricted surjectivity. `mapLayerEquiv` and `mapCertificateEquiv` apply the same constructions to `e.toMonoidHom` with the equivalence's actual surjectivity. Their endpoints are the mapped original subgroups, and their tuple/cost behavior is inherited from the explicit image construction.

## Two-projection integration

The additional fragment concerns two homomorphisms `π : G →* A` and `ρ : G →* B` whose pair map is injective. It does not assume joint surjectivity onto a direct product, or surjectivity of either map onto its original codomain.

20. **`kernel_normal_explicit`.** Applying `π` to an ambient conjugate of a kernel element and simplifying the kernel equation proves normality of `π.ker` directly.
21. **`second_projection_injective_on_first_kernel`.** If two elements of `π.ker` have the same `ρ` image, their `π` images are both one. Their pairs of images are equal, so the explicit joint-faithfulness premise implies equality of their underlying group elements. Subtype extensionality completes injectivity on the actual kernel.

`certificateOfTwoProjectionImages` consumes a bottom-to-top certificate of cost `a` in `π.range`, and a certificate of cost `b` in ambient `ρ.range` from bottom to the actual image `π.ker.map ρ.rangeRestrict`. Projecting a range-subtype equality gives the second-projection equality required by the preceding theorem, so `ρ.rangeRestrict` is injective on `π.ker`.

The injective-normal-image construction therefore returns a bottom-to-kernel certificate in ambient `G` of cost `b`. The first actual-range certificate is then combined with it through `certificateOfKernelAndRange`. In that helper, the upper/image certificate has cost `a` and the lower/kernel certificate has cost `b`; its `upper + lower` convention yields exactly **`a + b`**, as stated. No appeal to commutativity of natural addition is needed to hide a cost mismatch.

22. **`generating_tuple_of_two_projection_certificates`.** The constructed certificate runs from bottom to the full source group, so ordinary tuple extraction yields exactly `Fin (a + b)` generators. The theorem does not assert an ordinary generator bound for the proper normal kernel.

## Scope, boundary cases, and remaining mathematics

All the transport and integration declarations are generic group statements. They add no finite-group or solubility hypotheses, and none is silently required for the ordinary mathematical argument. Source and target group universes are independent. Normality and the upper-image-cover condition are explicit wherever restriction to `T` requires them.

Trivial groups, zero-cost reflexive certificates, empty tuples, and collapsed image factors are covered by the same constructions. A hypothetical cost-zero bottom-to-top certificate for a nontrivial group cannot be supplied without satisfying its actual generation fields; the code does not assert one exists.

The results consume actual certificates and preserve or add their exact natural costs. They do not construct a bounded certificate for every large-orbit group, provide the quantitative induced-module bound, prove a logarithmic generator estimate, or complete H2. The later orbit recurrence must still supply the two image certificates and prove its actual projection pair faithful. The certificate for the second image must retain the stated ambient group and normal-generation fields; replacing it with an unrelated rank assertion would not satisfy these interfaces.

## Independent byte, scope, and API evidence

`verify_sources.py` independently verifies all four frozen source hashes and the base hash. The exact core assembly is the byte concatenation of the unchanged base and core fragment; the exact integration assembly is the byte concatenation of the unchanged core bundle and the integration fragment. No import normalization or source-body editing is involved. Each preserved body occurs exactly once.

The script checks the complete new declaration inventories, one Mathlib import in each standalone bundle, conservative absence of admitted-proof/new-axiom/native-execution tokens, balanced delimiters, the existing source-byte limit, and unchanged 56-pair and 58-pair request hashes. These are byte and lexical checks only, not Lean parsing or execution of the official checker.

The same-repository cached H3 source confirms the exact `Normal.conj_mem` argument order and `rangeRestrict_surjective` interface already used by this work. Its source pin and observed locations are recorded in `API_EVIDENCE.json`. The new source proves the potentially delicate join, conjugate-closure, kernel and endpoint identities locally. No external page, other project repository, private input, or remote mutation was used in this review.

Actual pinned compilation remains required for dependent cost-indexed induction, reduction of the constructed layer length in tuple statements, proof/let reductions in `liftTupleWithin`, comap/bottom/kernel definitional conversions, range subtype coercions and surjectivity inference, the explicit `simp only` rewrites, and the group-normalization tactic. The review found no concrete failure at these points. Future type guards should cover the thirteen certificate/tuple-returning definitions as well as the twenty-two Prop-valued theorems, because the constructive definitions carry essential endpoint and exact-cost interfaces.
