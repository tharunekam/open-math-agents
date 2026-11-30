# Independent review: actual orbit coordinates and product containers

## Verdict and reviewed identities

**Pass ordinary mathematics and source review only. No concrete source correction requested.** The original source hashes remain final; no superseding source was created.

| Artifact | SHA-256 | Bytes |
| --- | --- | ---: |
| `ActualOrbitProduct.lean` | `aad997a7183eeb10858b8b5fad0e027c31a07e8bd180030588444a88fe9f5f26` | 30,686 |
| `OrbitProductExtension.lean` | `5c61433d52f952ae3eb0e03ccfa5e6eb9870d1b0ba162d3ecdce63af32786977` | 5,473 |
| `ActualOrbitCoordinatesExtension.lean` | `242c6585311b968f9c7f1a397a8ed9d38230900c95192bd7e33c54f9aa2fd79a` | 5,131 |

This reviewer independently read all 17 new theorem bodies, the nine new definitions, and the two new abbreviations. The product extension contributes seven theorems; the actual-orbit extension contributes ten. The complete bundle has 49 public theorems, 25 definitions, and two abbreviations, including the exact preserved translation-normalizer and labelled-partition bodies.

The new extensions were authored by `/root`; the independent reviewer is `/root/repository_scope_audit`. This report reviews the new proofs and their precise use of the pinned interfaces. It does not claim a fresh full review of the 32 inherited theorems, although their exact bodies and hashes were verified and the relevant coordinate/fiber interfaces were inspected.

**No Lean compiler, kernel validation, or actual axiom audit was run.** The exact standalone bundle passes the unchanged adapter's lexical source policy, which is a separate and weaker check than elaboration.

## Finite dependent-product solvability

`fin_pi_isSolvable` proves solvability of the dependent function group `∀ i : Fin n, G i` from solvability of every factor, without assuming solvability of that product.

At degree zero the function group has only one member; the proof shows its multiplication commutes by function extensionality and elimination of an index in `Fin 0`. At the successor step, the head inclusion puts an element of `G 0` at zero and the identity at every successor index. The tail projection maps a dependent function to its successor-indexed tail.

The use of `Fin.cases` is genuinely dependent: the value at zero has type `G 0`, and the successor branch has type `G j.succ`. The homomorphism proofs reduce to the corresponding group laws in those exact fibers. In the kernel proof, the tail-kernel equality gives

\[
f(j+1)=1.
\]

The witness for the head inclusion is `f 0`, so the required pointwise equality at a successor is `1=f(j+1)`. The proof correctly uses the symmetry of the evaluated tail-kernel equality. The resulting kernel inclusion has the orientation required by `Group.isSolvable_of_ker_le_range`.

`finite_pi_isSolvable` transports to a `Fin`-indexed family through an actual finite-index equivalence. Its homomorphism sends `f` to `j ↦ f(e.symm j)`. This avoids constructing a dependent inverse with manual casts. To prove injectivity, equality is evaluated at `e i`; simplifying `e.symm (e i)` recovers equality at the original index. The result then follows from the soluble-target injectivity theorem. The source's dependent simplification is mathematically correct; pinned elaboration of that simplification remains unexecuted.

Only the index type must be finite. The factor groups can be infinite soluble groups. No unsupported assertion about arbitrary infinite products is made, and the finite index set can be empty.

## Concrete product subgroup, faithful map, and membership

For a family of actual permutation subgroups `H i`, `fiberHom H` maps a dependent tuple of group elements to the permutation that applies its `i`th component inside the `i`th fiber of `Sigma β`. The one and multiplication laws preserve the index and reduce pointwise to the corresponding local action laws.

`fiberHom_injective` uses the inherited injectivity of `fiberPermutation` to recover all local permutations, then uses subtype extensionality to recover the local subgroup elements. No assumption that the fibers are nonempty is needed: the permutation group of an empty fiber is already trivial.

`productContainer H` is the actual range of this homomorphism. Its membership theorem is an exact characterization:

```lean
f ∈ productContainer H ↔
  ∃ p : ∀ i, H i, ∀ i x,
    f ⟨i,x⟩ = ⟨i,(p i : Equiv.Perm (β i)) x⟩.
```

The range witness expects `fiberHom H p = f`. In the reverse implication, the supplied action equation is oriented as `f point = fiberHom H p point`, so the proof correctly uses its symmetry after extensionality.

`productOnto` is the actual range-restricted homomorphism and is proved surjective. Its equality witness has the same correct image orientation. `productContainer_isSolvable` combines the newly proved dependent-product result with that surjection. It establishes solvability of the full product container, not just a subgroup already known to be soluble.

## The product's orbits are exactly its fibers

`productContainer_orbit_iff` assumes that each local subgroup is transitive on its own fiber. This is the precise local premise needed for the conclusion, not an assertion that an arbitrary subgroup has these fibers as its orbits.

For the forward direction, every product element has a range witness and preserves the first component of the dependent sum. Taking `Sigma.fst` of the action equality gives equality of the indices. The range equality is rewritten in the correct direction.

For the reverse direction, equality of the two indices identifies their fiber types. A local transitivity witness is placed at that index using the dependent `Function.update`; all other factors receive the identity. The source supplies classical decidable equality inside this proof, and the update-at-self identity gives exactly the selected local element. The resulting product element sends the first point to the second.

This handles empty index sets and empty unused fibers correctly. The theorem does not assert that a product with multiple nonempty fibers is globally transitive.

## Actual orbits of the original group

`orbitRelation D` is derived from the concrete action:

\[
x\sim y\quad\Longleftrightarrow\quad\exists g\in D,\ g(x)=y.
\]

Reflexivity uses the identity; symmetry uses the inverse; transitivity uses the product `h*g`, with `g` acting first. These directions agree with the multiplication convention for permutations.

`OrbitIndex D` is the quotient by this actual relation, and `OrbitFiber D q` is the subtype of original points whose class is `q`. `orbitFiber_nonempty` proves that every actual quotient class has a representative. No point, orbit partition, or local transitivity is supplied as an extra assumption.

The coordinate equivalence is canonical at the dependent-sum level:

\[
\left(\sum_{q\in\alpha/D}\operatorname{OrbitFiber}(q)\right)\simeq\alpha,
\qquad(q,x)\longmapsto x.
\]

Its inverse attaches to a point its own quotient class. The left inverse uses the fiber's class equality to identify the dependent index; the right inverse is immediate. No enumeration, orbit representative choice, or label factor is introduced here. `card_orbit_fibers` follows from that actual equivalence.

## Restriction to each orbit and derived transitivity

`orbitFiberPerm D q g` restricts an original group element to an actual orbit fiber. The membership proof correctly starts from

\[
[x]=[g(x)],
\]

obtained with `Quotient.sound`, reverses it, and composes with `[x]=q` to obtain `[g(x)]=q`. The same construction for `g⁻¹` supplies the inverse permutation. The subtype inverse laws match the inverse laws of the original concrete permutation.

`orbitFiberHom` is the restriction homomorphism, and `orbitImage` is its actual range. The explicit range-restricted map is surjective, so the image is soluble whenever `D` is soluble. No finiteness premise is required for this image-solvability result.

For transitivity, two points in the same fiber have equal quotient classes by `x.2.trans y.2.symm`. `Quotient.exact` gives precisely an original `g : D` taking the first point to the second. The image of that element is then a transitivity witness for the restricted image. Thus local transitivity is proved from the actual orbit relation, rather than postulated.

`orbitCoordinates_intertwines` identifies the coordinate-transported original action with these restricted permutations. The dependent indices need not be definitionally equal before the proof. Applying the coordinate equivalence's injectivity removes that issue; the inherited coordinate-intertwining theorem reduces both sides to the same original point.

## Coverage and the exact role of the overgroup premise

`covered_by_orbit_product` accepts actual local overgroups `C q` with the explicit inclusion

```lean
hC : ∀ q, orbitImage D q ≤ C q.
```

This is a local subgroup-containment premise. It is not the desired global product-containment conclusion. For an original element `d`, the source constructs its local component at each orbit by applying `orbitFiberHom D q d`; membership in `C q` follows by applying `hC q` to the genuine range witness `⟨d,rfl⟩`.

The previously proved coordinate equation supplies the product-membership formula for this tuple. Hence the source proves

\[
D.\mathrm{map}(\mathrm{inCoordinatesHom}(e))
 \le \mathrm{productContainer}(C),
\]

where `e` is the constructed actual-orbit coordinate equivalence. Every map witness and local subtype value has the correct group and fiber type.

Specializing to the actual images gives `covered_by_actual_orbit_images`. With finite `α` and soluble `D`, the product of those images is soluble. Its orbits are exactly the original orbit fibers, because the separately proved restricted-image transitivity supplies the product orbit theorem.

The coordinate conjugation is injective by the inherited `inCoordinates_injective` theorem, so this is a faithful relabelling of the original concrete action. No injectivity of each individual orbit restriction is assumed; those restrictions can have kernels.

This file does not yet construct a bounded universal family of the local overgroups `C q`, nor does it count the resulting global choices. Those are subsequent uses of the transitive-container family and the labelled partition/fiber counting results. The actual-image specialization alone is a `D`-dependent product construction, not a claim that all such products form a small family.

## Finite and empty-domain cases

`actual_orbit_product_isSolvable` needs finiteness of the orbit index. The reviewer checked the permitted current official Mathlib documentation for [`Quotient.finite`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/EquivFin.html#Quotient.finite): it supplies a finite quotient for a setoid on a finite sort. That matches `OrbitIndex D` under `[Finite α]`. This is current dependency-API evidence, not a check against the pinned runtime; the exact documentation scope is recorded in `API_EVIDENCE.json`.

The actual-orbit construction does not require `α` to be nonempty. If `α` is empty, its orbit index and dependent sum are empty, and the finite empty product is trivial. The coverage and orbit statements are still valid. If an orbit index exists, its fiber is explicitly nonempty, which is the needed boundary fact for applying a future positive-degree transitive coverage theorem to each orbit. Singleton fibers are included normally.

The general product theorem does not need finite fibers or nonempty fibers. Finiteness is required only of the index set for the solvability theorem. The finite original domain automatically supplies the intended finite orbit fibers for later cardinal estimates.

## Exact assembly and provenance

The full bundle was independently reconstructed from the four exact entries of `INPUTS.json`: the translation-normalizer source, the labelled-partition source, and the two new extensions. Each body occurs once after removal of an initial `import Mathlib` when present and normalization of its outer whitespace. There is a single Mathlib import, two line feeds between normalized bodies, and two line feeds at the end. The reconstruction matches all 30,686 bytes.

The two preserved source hashes are:

- Translation normalizers: `5cca41d5871d5747b736d88c438ba663fe787b06e56a03b13c33b308c1787bc4`.
- Labelled partitions: `23fe60aef00f829c01d5b495ce550e08f495e70aeced28cd595e0db1323db2c4`.

The unchanged lexical adapter at SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf` passes the exact full bundle. `BYTE_AND_POLICY_CHECK.json` records the full identities, Git blob computations, counts, exact body occurrences, and assembly result.

All project source inputs are local generated work/source copies for `tharunekam/open-math-agents`. No other project repository source was opened. The reviewer consulted only the permitted public documentation of the existing Mathlib dependency for the one finite-quotient API question; irrelevant search results were not used as source or proof evidence. No remote mutation or communication occurred, and no novelty claim is made.

## Remaining runtime and integration work

Pinned Lean elaboration must still check dependent `Fin.cases` motives, dependent simplification after the index equivalence, inference of quotient finiteness, subgroup range/subtype reductions, `Function.update` on the dependent group family, and the precise imported API versions. The review found no concrete source error in those steps; none of these checks is represented as an observed compiler result.

Subsequent structural work must select and transport actual small-family containers for the transitive orbit images, assemble a universal family across labelled partitions, and prove its cardinal/order consequences. This source provides the actual orbit decomposition, product subgroup, local properties, and global containment interface. It does not claim a completed H2 result or accepted proof submission.
