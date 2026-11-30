# Canonical per-degree affine family

## Result

`CanonicalAffineFamily.lean` is the self-contained source bundle. Its new `CanonicalAffineFamilyExtension.lean` section constructs an actual finite family of soluble transitive subgroups of `Equiv.Perm (Fin n)`, of cardinal at most `2^(64*n)`, and proves that every finite nontrivial primitive soluble concrete permutation action of degree `n` is contained in a member after one coordinate equivalence.

The bundle SHA-256 is `8e1d3b6fc9b770792bfe7ee8b13b91dd8f176ad38b5f614cd2fcb4361a9eb82f` (78,030 bytes). The extension SHA-256 is `d590a24c4b40cbd965ff197011e5d8760eb89eabeec40f5db9f6c00244934ef4` (7,930 bytes). The extension has 11 new public theorems, 4 definitions, 6 abbreviations, and 6 instances; the bundle has 98 public theorems and 2 private supporting theorems.

## Construction and counting

An index consists of a positive prime-power presentation `p^d=n` and an actual soluble subgroup of the linear automorphism group on `Fin d → ZMod p`. Prime-power uniqueness makes the presentation type subsingleton. The finite-field subgroup bound gives at most `2^(64*n)` choices of linear subgroup, and a dependent-sum bound gives the same bound for the complete index.

Each presentation has one fixed chosen equivalence of its vector space with `Fin n`. The container is the full affine subgroup with that linear part, transported through the fixed equivalence. The family is the actual range of this construction. It is finite, and passing to the range cannot increase its cardinal. Labels are not enumerated, so no factorial label factor is introduced.

Actual container solvability follows from the proved affine extension theorem and a surjective subgroup-image homomorphism. Translations give transitivity. Primitive coverage uses the derived standard affine model of the original group, its actual soluble linear image, and its proved affine action formula. The final coordinate equivalence absorbs the primitive model's labels into the fixed family label.

## Interfaces and boundary cases

The main namespace exports `Index n`, its finite instance, `card_index_le`, `container n i`, `container_isSolvable`, `container_transitive`, `family n`, `card_family_le`, `covers_primitive`, and `family_properties`.

Positive prime-power indices are empty at degrees zero and one. A later iterated-container construction must supply the singleton/empty-chain base separately. Primitive coverage assumes a finite nontrivial domain, an actual soluble subgroup of its permutation group, primitivity, a basepoint, and the exact cardinal equality with `n`. It does not assume the claimed affine containment or the family's cardinal inequality.

This component supplies the primitive per-degree family. Iterated wreath construction, coverage for arbitrary transitive soluble groups, labelled orbit-product assembly, and the final H2 quantitative composition remain separate.

## Exact inputs and provenance

`INPUTS.json` pins four exact generated same-repository inputs: the reviewed standard primitive-affine model, affine-container extension, linear-automorphism subgroup bound, and dependent-family count. The bundle includes each normalized input body exactly once, removing only an initial `import Mathlib` when present and normalizing outer blank lines. It has one `import Mathlib` and then the new extension. The complete assembly was independently reconstructed byte for byte.

All project material is from `tharunekam/open-math-agents` or newly generated work for that repository. Existing Mathlib dependency API documentation informed the inherited helpers as described in their provenance; no additional project repository or private source was used by this component. No novelty claim is made.

## Independent review and status

The extension author is `/root`; the independent reviewer is `/root/repository_scope_audit`. `resume2-canonical-affine-review/REVIEW.json`, SHA-256 `50fd69b430090d97b2618a80b3336639cfca16f04c0dedd3a13434a372fe5fe1`, records `pass_ordinary_mathematics_and_source_review_only` with no correction requested. The reviewer checked all new declarations and the pinned interfaces they use. The reviewer previously authored an inherited linear dependency, so the review explicitly does not claim a fresh independent proof review of every inherited theorem.

The exact bundle passes the unchanged adapter's lexical source policy. No Lean compiler, kernel validation, or actual axiom audit has run for this component in this work. Remaining elaboration checks include finite-instance inference through aliases, the nested prime `Fact` and existential `letI` structures, finite-dimensional function-space/cardinality APIs, subgroup-map witnesses, and the final coordinate extensionality reduction. No concrete source error was found by review.

The metadata does not modify either frozen source, any historical review, or the current 56-pair and structural 58-pair requests. This component is not included in those requests.
