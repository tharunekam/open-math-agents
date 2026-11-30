# Independent review: actual labelled orbit-container family

## Verdict and exact scope

**PASS for ordinary mathematics and source-level review, with no correction requested.** This verdict concerns the frozen new extension authored by `/root/repository_scope_audit`. It does not assert Lean elaboration, kernel acceptance, an actual axiom report, or completion of the original H2 target.

Reviewed complete bundle: `resume2-labelled-orbit-containers/LabelledOrbitContainers.lean`, SHA256 `7eacdf8cb79441ead7d62f02d950bd86ab5f39074ee97ed4bb045d0a45caaafd`, 184,240 bytes / 4,536 lines. Reviewed new extension: `LabelledOrbitContainers.inc`, SHA256 `d6e479b8bd4c02bb45a9d50dd0db0cb38a8dc471d499e2d3e8c0109d77e6c181`, 12,407 bytes / 267 lines.

I read every one of the eighteen new public theorem bodies, all four definitions, the abbreviation, and the finite-instance proof. I also read the two orbit-product/coordinate dependency extensions and the exact inherited coordinate, coarse-coverage, counting, and subgroup-map-solvability interfaces used by this extension. The complete bundle has 252 public and six private theorem declarations; this review does not claim to be a fresh independent mathematical review of every inherited declaration.

Independence boundary: I authored the inherited `LabelledOrbitFamilyCount` source and several earlier structural helpers. Root independently reviewed the new counting extension, with exact review SHA256 `3850c4e684734d01d45c77193c9e9e3429c0616127996fd046cab1df9328244d`. The eighteen new container theorems and constructions reviewed here were authored by another agent. The actual orbit-product extensions were authored by root and already independently reviewed by the auditor, with review SHA256 `6ff7370851e8d6fd94b7f91e513a2643dd442f15369f48f47bfa2e552ae96458`.

## Concrete result and assumptions

For every natural number `n`, the candidate defines an actual finite family of soluble subgroups of `Equiv.Perm (Fin n)`, of cardinal at most

\[
n^n\,n!\,2^{65n}.
\]

Every soluble subgroup `D` is contained in a group in this family with exactly the same actual orbit relation as `D`. There is no global transitivity, nontriviality, or positivity assumption on `D` or `n`. Nonemptiness is needed only when applying transitive coverage to an actual orbit fiber, and is proved for every such fiber.

The family uses the exact already-counted index. Its partition is an actual `Setoid (Fin n)`; its local coarse choices are indexed by actual quotient fibers; and its remaining local choices are permutations of those fibers. Fixed labels and the canonical equivalence between the dependent sum of fibers and `Fin n` add no index factors. The family is the range of an actual subgroup construction, not a set of all soluble subgroups coupled with an assumed count.

## Coordinate orientation and subgroup membership

For `e : X ≃ Y`, the existing convention is

\[
\operatorname{inCoordinates}(e,g)=e^{-1} g e.
\]

Thus a subgroup on `X` is transported to `Y` by mapping through `inCoordinatesHom e.symm`, giving `e H e⁻¹`.

1. **`mem_conjugate_iff`.** The forward map-membership witness has equation `inCoordinates e.symm h = g`. Applying `inCoordinates e` and the inherited inverse-coordinate cancellation gives `h = inCoordinates e g`; rewriting by this equality proves membership in `H`. Conversely, the preimage witness is exactly `inCoordinates e g`. Applying the same cancellation with `e.symm` proves its image is `g`. Both `Subgroup.map` witness equations have the correct orientation.
2. **`conjugate_orbit_iff`.** A transported orbit witness on `Y` pulls back to the element `inCoordinates e g` acting on `e.symm x`. The equation reduces to `e.symm (g x) = e.symm y`. Conversely, mapping `h : H` forward gives `e (h (e.symm x)) = y`. The two proof bodies implement these equations directly. They need no finite, nonempty, or transitive assumption.

The definitions `localEquiv`, `localContainer`, and `container` use these directions consistently. If the fixed label is `ℓ : Fin m ≃ β` and the counted fiber permutation is `p`, the local equivalence is `p ∘ ℓ`. The local group on `β` is the selected degree-`m` coarse group conjugated through this equivalence. The global group is the dependent fiber product conjugated through `totalEquiv` from the sum of fibers back to `Fin n`.

## Solubility and exact orbits of each constructed group

3. **`localContainer_isSolvable`.** The source installs the proved solubility instance for the actual selected coarse container and applies the inherited proved subgroup-map-solvability theorem. The target unfolds to the defined local mapped subgroup.
4. **`localContainer_transitive`.** The proved transitivity of the selected coarse group is applied to the inverse images of two actual fiber points. `conjugate_orbit_iff` transports the witness to the local subgroup. There is no assumed transitivity of an arbitrary subgroup of the local container.
5. **`container_isSolvable`.** The local instances are supplied for every quotient element. The quotient is finite, so the proved finite dependent-product theorem applies. Mapping this actual product subgroup through the final coordinate equivalence preserves solubility.
6. **`container_orbit_iff`.** The product theorem identifies a product orbit with equality of the dependent-sum indices, using the proved local transitivity. The generic conjugation theorem transports this statement to `Fin n`. Because `totalEquiv.symm x` has first component `Quotient.mk s x`, the remaining equivalence is precisely quotient equality iff `s.r x y`, proved with `Quotient.exact` and `Quotient.sound`.
7. **`container_orbitRelation_eq`.** `Setoid.ext` packages the preceding pointwise equivalence as equality of the actual orbit relation with the indexed partition. It does not strengthen the claim to arbitrary subgroups of the constructed container.

The finite instance for `family n` is obtained from a surjection from the actual finite index. For `H` in the range, the stored equation `container n i = H` is oriented correctly to prove equality of subtype values. No separate ambient-subgroup finiteness assumption is introduced.

8. **`card_family_le`.** The family is definitionally the range required by the already-proved counted-index image theorem. Duplicated groups produced by different indices can only reduce the range cardinality.
9. **`family_isSolvable`.** A range witness rewrites a member to an actual constructed container and applies its proved solubility.

## Dependent local choices and actual-orbit conversion

10. **`fixed_label_absorbs_equiv`.** Given any `e : Fin m ≃ β`, the allowed fiber permutation is `ℓ.symm.trans e`, namely `e ∘ ℓ⁻¹`. The source proves

\[
\ell.\mathrm{trans}(\ell^{-1}.\mathrm{trans}(e))=e
\]

by pointwise cancellation. This absorbs the arbitrary coordinate map supplied by transitive coverage using exactly one already-counted permutation of `β`; it creates no additional factor in the cardinality bound.

11. **`totalEquiv_orbitRelation`.** The generic `Fiber (orbitRelation D) q` unfolds to

```lean
{x : Fin n // Quotient.mk (orbitRelation D) x = q}
```

which is also the reducible definition of `OrbitFiber D q`. The quotient indexing types likewise agree definitionally. Both equivalences send a dependent pair to its underlying point. `Equiv.ext` and `rfl` therefore prove the stated equality; no separate arbitrary bijection between different chosen fibers is hidden here.

12. **`covers_soluble_exact_partition`.** This is the substantive coverage theorem. The proof sets `s` equal to `D`'s actual orbit relation. For each `q : Quotient s`, the actual restricted image `orbitImage D q` is soluble and transitive. Nonemptiness is explicitly supplied from the actual-orbit fiber theorem, and finiteness follows from the finite labelled ambient set.

The call to `covers_transitive_natCard` returns a real coarse index `c q` and an equivalence `e q` with the needed membership statement for every element of the actual restricted image. The dependent `choose c e he` matches the quantified types: `c q` lies in the index at the cardinal of the actual fiber, and `e q` has domain `Fin` of that same cardinal. No global uniform cardinality of the fibers is assumed.

The proof then defines the counted permutation family by `p q = (fiberLabel s q).symm.trans (e q)` and constructs `i = ⟨s, c, p⟩`. Reduction of this dependent pair and `fixed_label_absorbs_equiv` give `localEquiv i q = e q`. Applying `mem_conjugate_iff` converts the local coarse-membership result into `orbitImage D q ≤ localContainer i q` for every orbit.

At the global step, the desired membership `g ∈ container n i` is pulled back through `totalEquiv`. Rewriting by `totalEquiv_orbitRelation` puts it in the exact coordinates expected by `covered_by_orbit_product`. The final witness `⟨g, hg, rfl⟩` is a membership witness for `D.map (inCoordinatesHom (orbitCoordinates D))`: it uses the original `g ∈ D` as preimage and proves that its map is the requested coordinate permutation. It does not mistakenly require `g` itself to be a permutation of the dependent sum.

The partition equality `i.1 = orbitRelation D` is reflexive after unfolding the local definitions. Coverage therefore preserves the original actual partition, rather than choosing an unrelated coarse partition and inferring false transitivity properties for subgroups.

## Consequences and packaged family

13. **`covers_soluble_exact_orbit_relation`.** The constructed container's orbit-relation equality is composed with the indexed partition equality from coverage, in the correct order.
14. **`covers_soluble_same_orbits`.** Rewriting the indexed relation by that same equality turns `container_orbit_iff` into the required two actual orbit predicates; taking its symmetric direction matches the theorem statement.
15. **`family_covers_soluble`.** The selected container is inserted into the actual range family with its defining range witness, retaining subgroup containment and exact orbit equality.
16. **`labelled_orbit_container_family`.** The source packages the finite family, cardinal bound, solubility of each member, and the universal coverage statement. The quantified `Group.IsSolvable D` instance is used only to invoke the already-proved coverage theorem. No desired family-existence or family-cardinality conclusion is assumed as a hypothesis.

These are the right conclusions for later counting with orbit-size conditions. Equality of the container's orbits and the particular covered subgroup's orbits must be retained by that later argument. The source and its development note correctly avoid claiming that every subgroup of a container has the same orbits as the container.

## Empty and singleton cases

Every actual quotient fiber is nonempty. When `n = 0`, there are no quotient elements; therefore the fiberwise coverage function is defined on an empty index type. The proof does not apply positive-degree transitive coverage to an empty fiber. The explicit global empty index comes from the counted-index package, and the existing zero-degree transitive index remains empty without contradiction.

17. **`container_zero_eq_top`.** Every permutation of `Fin 0` equals the identity by extensionality and elimination of an impossible point. Every subgroup contains that identity, so the constructed subgroup equals the top subgroup. This proof is independent of the particulars of the empty local choices.
18. **`card_family_zero`.** The explicitly constructed global empty index supplies an actual family member. Finiteness gives positive cardinality; the general numerical bound specializes to one, including `0^0 = 1` and `0! = 1`. The final arithmetic concludes exact cardinality one.

Singleton fibers are admitted without a nontriviality premise. The inherited transitive degree-one container uses the empty factorization chain and is covered by the general local construction and transitive-coverage theorem. There is no assumption that a fiber's cardinality is at least two.

## Exact assembly, scope, and remaining runtime obligations

The independent script `verify_sources.py` verifies the complete-source and extension hashes, independently reconstructs the full source from the exact count bundle, both exact orbit extensions, and the new extension, and checks each normalized body occurs exactly once. Only the shared initial `import Mathlib` and outer body whitespace are normalized. It also checks the new declaration inventory, explicit `Classical` scope, balanced delimiters, one shared Mathlib import, and absence of admission/new-axiom/native-execution tokens. These are lexical sanity checks, not Lean parsing or kernel verification.

The exact dependency hashes are:

- Count bundle: `84511bd355807e963c058342fc5517efd757ededdb12f1700cf8774a78a4b3d3`.
- Orbit-product extension: `5c61433d52f952ae3eb0e03ccfa5e6eb9870d1b0ba162d3ecdce63af32786977`.
- Actual-orbit coordinate extension: `242c6585311b968f9c7f1a397a8ed9d38230900c95192bd7e33c54f9aa2fd79a`.

The existing 56-pair request remains SHA256 `4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999`; the existing 58-pair request remains `c7460606bc59377efcd0c474114095d6262da53cf8c68ebf142b1f0f65e9be2e`. Neither source nor request was edited. This review used only the supplied same-project workspace files; there were no remote reads, other-project repository reads, or remote mutations.

Unexecuted elaboration checks remain: reduction of the nested dependent index and local definitions under `choose`, inference of finite/nonempty/soluble instances at the actual-orbit fiber, definitional conversion between generic and actual fibers, coercions from subgroup elements through mapped/range subgroups, `change` and `rw` in the coordinate cancellation steps, and finite-cardinality simplification at degree zero. The mathematical and source inspection found no concrete failure at any of these points. Their listing is an honest record of what still requires the existing pinned-runtime helper check.

The result is an actual bounded family of soluble orbit-preserving overgroups. Counting soluble subgroups inside those overgroups, the large-orbit generator input, and the final asymptotic target remain separate obligations.
