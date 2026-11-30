# Independent review: concrete wreath action

## Verdict and exact source

**Pass for ordinary mathematics and source inspection only. No corrective edit is requested.** The source has not been elaborated or compiled in this review, no Lean kernel result was observed, and no actual axiom report was obtained. The independent review is suitable evidence for submitting these exact bytes to the existing unmodified verifier; it is not a replacement for that verifier.

Reviewed source: `../resume2-wreath/ConcreteWreathAction.lean`.

- SHA256: `291eb746fce100586830388f0313394fd85f80675b3f8112f4c6e8c6ca8c65d2`.
- Git blob: `bd57ee6d5e7b3a13feaaa77069922e4758f89bb3`.
- Size: 15,316 bytes, 416 lines.
- Inventory read in full: 26 public theorems, 3 private supporting theorems, and 9 definitions.
- Author: `/root/repository_scope_audit`; independent reviewer: `/root/counting_formalization`.

The sole import is `Mathlib`, and the declarations are confined to `ConcreteWreathAction`. The independent lexical check found no admitted proof, new axiom, native-decide shortcut, unsafe implementation, execution command, or `OMA.solution` declaration. These checks are lexical and source-level statements only. The source remained unchanged throughout the review.

## Actual subgroup and multiplication direction

For an input-indexed local family `p : β → P` and a top permutation `q : Q`, the action is

\[
A(p,q)(x,b)=(p_b(x),q(b)).
\]

Lean permutation multiplication here applies the right factor first. Direct substitution gives

\[
A(p,q)A(r,s)(x,b)
  =(p_{s(b)}(r_b(x)),q(s(b))).
\]

This is exactly the source's local family `fun b => p (s b) * r b` and top `q * s`. The inverse has local family `fun b => (p (q.symm b))⁻¹` and top `q⁻¹`, because the output block must first be pulled back through `q`. Thus `action_mul` and `action_inv` use the correct convention. The explicit inverse in the `Equiv` constructor has both cancellation laws in the intended order; neither proof requires commutativity.

The carrier of `wreath P Q` is the exact set of represented actions, with one global top permutation and one local permutation for each block. Identity, product, and inverse membership follow from the corresponding action equalities. The orientation of each existential equality is consistent with this carrier. The helper does not assume closure or replace the carrier by an unanalysed generated subgroup.

`mem_of_local_components` has the necessary quantifier order: the top element is chosen before the block, while the local permutation is chosen before the point in that block. Classical choice selects a local family from these witnesses; extensionality then yields equality with the actual action. This genuinely proves the requested membership from transporter data.

## Parameter recovery, projection, and kernel

`base_eq_of_action_eq` evaluates equality of actions at `(x,b)` and reads the first coordinate. Extensionality in `x`, then subtype extensionality and function extensionality, recovers the entire local family. It remains valid for empty `α`, because permutations of the empty type are equal by extensionality.

Top recovery uses a fixed point of `α`; its explicit `[Nonempty α]` assumption is necessary. When `α` is empty, different top permutations can induce the same action on the empty product. `top_eq_of_action_eq` has exactly the required additional assumption, and `action_parameters_injective` combines the two independently recovered coordinates correctly. No nonemptiness of `β` is silently assumed.

`chosenTop` and `chosenBase` choose witnesses from the subgroup membership predicate. Their representation equality is in the correct direction. `chosenBase_one` compares that representation to the all-identity action; it does not require the top coordinate to be recoverable.

For nonempty `α`, top uniqueness shows that the chosen top witness is independent of the representation. This proves `topProjection` preserves identity and multiplication. Its surjectivity witness uses the identity local family for each prescribed top element. The subgroup and permutation coercions in these arguments match the intended objects.

For `g` in the top kernel, its subtype property is the equality `topProjection g = 1`, so `kernel_representation` replaces the chosen top by one. The product of two such representations has pointwise local family multiplication. This yields the genuine homomorphism `kernelBaseHom` from the top kernel into `β → P`. Equality of its outputs reconstructs equality of the underlying permutations; the two subtype-extensionality steps correspond precisely to the kernel subtype and the wreath subgroup subtype. Hence the embedding is faithful. No assertion that the chosen local family is multiplicative on the entire wreath group is made or needed.

## Transitivity and coordinate transport

The transitivity proof chooses a local permutation taking the first point to the desired first point and a top permutation taking the block to the desired block. A constant local family then sends the chosen pair to the target pair. This works without finite types or decidable equality and has no inconsistent dependence on input versus output blocks.

For `e : (α × β) ≃ γ`, the definition `(e.trans g).trans e.symm` is the coordinate permutation `e⁻¹ ∘ g ∘ e`. The intertwining equality therefore reads `e (coordinate e g z) = g (e z)`. The homomorphism proof cancels the adjacent `e ∘ e⁻¹` in a product. Injectivity is obtained by evaluating at preimages of arbitrary points of `γ` and applying `e`, so faithfulness of the original concrete permutation action is preserved.

`coordinate_mem` turns the supplied transporter equation into the exact local-components formula by applying injectivity of `e`. `coordinate_subgroup_le` correctly unpacks a subgroup-map witness, obtains the top/local data for that source element, and proves membership. `transporterHom` then packages this membership in a subgroup-valued homomorphism. Its injectivity reduces to coordinate conjugation injectivity after taking the value of the target subtype.

The same local subgroup `P` occurs for every block. The source assumes an actual coordinate equivalence and the explicit transporter formula; it does not assume the desired wreath inclusion or injectivity. It does not by itself construct a block system or prove that a minimal block action is primitive. Those are honest upstream structural interfaces.

## Solvability derivation

The finite-function-group result is proved rather than supplied as an assumption or hidden typeclass requirement.

For `Fin 0 → G`, the source constructs a constant homomorphism from the soluble group `G`. Its surjectivity is proved by function extensionality over the empty domain. This covers the zero-factor case explicitly.

For the successor step, `headInclusion` places a group element at index zero and the identity at successor indices. `tailProjection` reads only successor entries. Both respect multiplication by pointwise evaluation. If a function lies in the tail kernel, every successor coordinate is one; the function is therefore the image under `headInclusion` of its value at zero. In the successor branch of the equality proof, the kernel equation gives `f j.succ = 1`; taking its symmetry supplies the required `1 = f j.succ`. The range-witness orientation is correct.

The extension theorem is applied to these two actual homomorphisms, with the given soluble `G` and the induction hypothesis as the soluble endpoint groups. Surjectivity of the tail projection is not required by this theorem. `finite_function_isSolvable` then transfers the Fin-indexed result through a finite indexing equivalence using an explicitly surjective precomposition homomorphism.

`isSolvable_of_kernel_embedding` obtains solvability of the actual kernel from its injective map into the soluble group `K`. It applies the extension theorem to the kernel subtype inclusion and the original projection. The proof of kernel containment in the inclusion's range uses the original kernel element as its witness, so no exactness premise is missing. The target `B` is assumed soluble, which is sufficient even if the projection is not surjective.

Finally, when `α` is nonempty, the actual top projection and kernel embedding discharge this generic theorem with `K = β → P`. When `α` is empty, the product domain is empty, and the source proves that a constant homomorphism from `Q` onto the wreath subgroup is surjective by permutation extensionality and contradiction from an alleged `x : α`. This branch avoids using the unavailable top-projection faithfulness. Thus `wreath_isSolvable` has exactly the stated hypotheses `[Finite β]`, soluble `P`, and soluble `Q`; no finiteness of `α`, `P`, or `Q` is needed.

An empty `β` is also covered: the function group has zero factors, the product domain is empty, and all extensionality arguments remain valid. The transitivity statement is the source's explicit universally quantified pointwise property, which is vacuous on an empty domain. A later nonempty finite-degree application must supply its own positive-degree hypotheses.

## API and provenance evidence

The reviewer independently checked the exact same-repository H3 input already in the workspace. Its SHA256 is `c93eaba51600544589ef550a38e3b3638f8289cb2869dc216d0f30bfda0d8d31`, Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626`, from repository `tharunekam/open-math-agents` at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`. Existing uses of `Group.isSolvable_of_surjective` occur there. No other project repository was opened.

The reviewer also directly opened the permitted official [Mathlib solvable-group API documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Solvable.html), without following its source links. The documented `Group.isSolvable_of_ker_le_range` takes the two homomorphisms and the kernel-to-range containment, with soluble endpoint groups. `Group.isSolvable_of_isSolvable_injective` infers the homomorphism from the injectivity proof and requires a soluble target. `Group.isSolvable_of_surjective` requires a soluble source. These interfaces agree with the source's applications.

This documentation is current public dependency documentation. It does not establish that the pinned project runtime has elaborated these applications. The source and documentation evidence are recorded separately from compiler status.

## Remaining verifier obligations

No concrete mathematical or source correction was identified. Actual Lean checking must still establish all elaboration and instance details, especially:

- Constructor reduction and simplification in the explicit inverse and permutation/function-group identities.
- Definitional reduction of subgroup carrier membership for `Classical.choose`, and of kernel membership to the top-coordinate equality.
- Nested subtype coercions in kernel multiplication and identity, and subgroup-map/range witness elaboration.
- Dependent `Fin.cases` motive inference and the expected `Fin 0` elimination types.
- Universe and finite-instance inference in `Fintype.equivFin`, plus the documented solvability APIs in the pinned dependency.

These are unexecuted compiler obligations, not observed failures. The review performed no runtime installation, Lean invocation, remote write, target lease, or change to the existing helper request. The candidate proves useful algebraic construction and solvability interfaces; it does not claim the full recursive coarse-container theorem or the original H2 target.
