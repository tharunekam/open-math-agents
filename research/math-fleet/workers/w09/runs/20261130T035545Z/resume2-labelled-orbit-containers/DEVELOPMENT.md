# Actual labelled orbit-container family

## Status and exact source

This is a complete **ordinary mathematical and Lean-source candidate**, awaiting independent source review and compilation in the existing helper lane. No local Lean runtime was used. There is no compiler result, kernel acceptance, actual axiom report, or accepted target proof associated with this package.

The new extension is `LabelledOrbitContainers.inc`, SHA-256 `d6e479b8bd4c02bb45a9d50dd0db0cb38a8dc471d499e2d3e8c0109d77e6c181`, 12,407 bytes. It has 18 public theorems, four definitions, one abbreviation, and one finite-instance proof. The standalone bundle is `LabelledOrbitContainers.lean`, SHA-256 `7eacdf8cb79441ead7d62f02d950bd86ab5f39074ee97ed4bb045d0a45caaafd`, 184,240 bytes. It includes the new extension and the exact existing dependencies described by `INPUTS.json`.

The principal namespace is `LabelledOrbitContainers`. Its concrete family is `family n`, defined as the range of the actual subgroup builder `container n : LabelledIndex n → Subgroup (Equiv.Perm (Fin n))`.

## Exact mathematical result

For each natural number `n`, the candidate constructs a finite family of soluble subgroups of `Sym(Fin n)` with cardinal at most

\[
n^n\,n!\,2^{65n}.
\]

Every soluble subgroup `D ≤ Sym(Fin n)` is contained in a member of that family having **exactly the same orbit relation as D**. The strongest indexed interface is:

```lean
theorem covers_soluble_exact_partition {n : ℕ}
    (D : Subgroup (Equiv.Perm (Fin n))) [Group.IsSolvable D] :
    ∃ i : LabelledIndex n,
      i.1 = OrbitContainerAssembly.orbitRelation D ∧ D ≤ container n i
```

For every index, independently of a subgroup being covered:

```lean
theorem container_orbitRelation_eq (n : ℕ) (i : LabelledIndex n) :
    OrbitContainerAssembly.orbitRelation (container n i) = i.1
```

These imply `covers_soluble_exact_orbit_relation`, `covers_soluble_same_orbits`, and `family_covers_soluble`. The packaged theorem `labelled_orbit_container_family` supplies the finite family, cardinal bound, solubility of every member, and universal containment with equality of actual orbit relations. It assumes only that the subgroup being covered is soluble; it does not assume that a suitable family exists.

## Construction and counted choices

The index is exactly the counted `LabelledOrbitFamilyCount.Index n`. It consists of an equivalence relation `s` on `Fin n`, one coarse transitive-container index for each actual quotient fiber, and one permutation of each such fiber. No new choice coordinate is added in this package.

For a quotient class `q`, write `β = Fiber s q` and `m = Nat.card β`. The counting package fixes a single equivalence `ℓ : Fin m ≃ β`. Given the indexed permutation `p : Equiv.Perm β`, the local equivalence is `ℓ.trans p`; as functions, this is `p ∘ ℓ`. The selected coarse group `H ≤ Sym(Fin m)` acts on `β` by conjugation through this equivalence. This is `localContainer i q`.

Each local group is soluble and transitive because the coarse group is soluble and transitive and coordinate conjugation preserves both properties. The global `container n i` is the actual direct product of these groups acting separately on the dependent sum of fibers, transported back to `Fin n` by the fixed `totalEquiv s`.

The quotient is finite. The existing dependent finite-product theorem proves solubility of the product, and the existing subgroup-map theorem proves solubility after the final coordinate change. Local transitivity proves that the product's orbits are exactly its fibers. The final coordinate change turns equality of fiber indices into `s.r x y`, using `Quotient.exact` and `Quotient.sound`.

The family is the range of this actual builder. Its cardinal is at most the cardinal of the concrete counted index. The count package has already reduced that cardinal to `n^n * n! * 2^(65*n)`. Different indices may construct the same subgroup; range cardinality only decreases in that case.

## Coverage proof and fixed-label absorption

For a given soluble `D`, choose `s` to be its actual orbit relation. Every actual orbit fiber is nonempty. The restriction image of `D` on a fiber is soluble as a homomorphic image and transitive by the definition of the orbit relation.

The proved transitive-container coverage theorem supplies, for each fiber, an actual coarse index `c` and an equivalence `e : Fin m ≃ β` in whose coordinates that image lies in the corresponding coarse group. The allowed permutation choice is

```lean
(fiberLabel s q).symm.trans e
```

which is `e ∘ ℓ⁻¹`. The fixed-label identity proves `ℓ.trans (ℓ.symm.trans e) = e`. Thus every equivalence returned by transitive coverage is represented by the already-counted fiber permutation; a second label choice is unnecessary.

The exact coverage proof chooses these local data, proves containment of every actual orbit image in the selected local group, and applies `covered_by_orbit_product`. `totalEquiv_orbitRelation` identifies the generic quotient-fiber coordinates with the actual-orbit coordinates. Conjugating back proves `D ≤ container n i`. The index's first field is definitionally the actual orbit relation of `D`.

This last equality matters for later small/large orbit counting. A subgroup of a container can have smaller orbits than the container. The present theorem selects a container whose orbits agree with the particular subgroup being covered. Any later count restricted by designated block transitivity must retain that equality or the equivalent local transitivity conditions.

## Empty and singleton cases

No theorem here assumes `0 < n` or `Nonempty (Fin n)`. Each existing quotient fiber is nonempty, which suffices for the local transitive-coverage theorem. At `n = 0` there are no quotient classes, so the dependent local choices are empty functions. The counting package supplies an explicit `emptyIndex`. This package proves `container_zero_eq_top` and `card_family_zero = 1`; the numerical bound at zero is also one.

Singleton fibers use the coarse family's empty-chain degree-one container. No nontrivial-degree condition is introduced on local fibers.

## Exact inputs and provenance

All new source reasoning was developed from the already-generated local files for the single authorized repository, `https://github.com/tharunekam/open-math-agents`. This task performed no external reads and no remote writes.

The complete bundle is assembled from:

| Input | SHA-256 | Role |
| --- | --- | --- |
| `resume2-labelled-orbit-count/LabelledOrbitFamilyCount.lean` | `84511bd355807e963c058342fc5517efd757ededdb12f1700cf8774a78a4b3d3` | Concrete index and cardinal bound; includes exact coarse coverage `d89905b8…` and labelled-partition source `23fe60ae…` |
| `resume2-orbit-assembly/OrbitProductExtension.lean` | `5c61433d52f952ae3eb0e03ccfa5e6eb9870d1b0ba162d3ecdce63af32786977` | Actual dependent product action, solubility, and exact product orbits |
| `resume2-orbit-assembly/ActualOrbitCoordinatesExtension.lean` | `242c6585311b968f9c7f1a397a8ed9d38230900c95192bd7e33c54f9aa2fd79a` | Actual orbit relation, coordinates, transitive soluble restriction images, and original-subgroup inclusion |

Each normalized input body appears once. Only the count bundle's leading `import Mathlib` and outer whitespace are normalized during assembly; the output has one `import Mathlib`, two LF separators between bodies, and one final LF. No dependency body was edited. The original orbit-product source had a separate independent source review under `resume2-orbit-assembly-review`; the counting source is being independently reviewed in parallel. This package does not reclassify those reviews as compilation.

## Validation and remaining checks

`SOURCE_CHECK.json` records exact source and dependency hashes, byte and declaration counts, normalized body occurrence checks, and the existing adapter's lexical policy result. The extension is checked with an `import Mathlib` prefix solely for that policy check; it is a fragment intended for the complete bundle. The assembled source passes the unchanged lexical source policy and is below the adapter's source byte limit. No helper request or guards were created here.

Both existing request files, the frozen 56-pair batch and the frozen 58-pair batch, were independently rehashed unchanged.

Independent source review should focus on the direction of coordinate conjugation, the reducible identity between generic fibers and actual-orbit fibers, the dependent `choose c e he` family, the explicit local nonempty/soluble instances, and the `Subgroup.map` membership witnesses in the final coverage proof. These have been checked at the ordinary mathematical/source level by the author; actual elaboration, imported API availability in the pinned environment, termination acceptance of inherited sources, kernel checking, and actual axiom reports remain unperformed.

The result is a container-family theorem. It does not itself count all soluble subgroups inside those containers, supply the large-orbit generator theorem, or complete the target asymptotic bound.
