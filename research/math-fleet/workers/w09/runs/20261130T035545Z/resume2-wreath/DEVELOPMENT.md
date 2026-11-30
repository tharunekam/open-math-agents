# Concrete wreath action, transporter inclusion, and solvability

## Outcome and source status

`ConcreteWreathAction.lean` is a complete standalone source candidate with 26 public theorems, 3 private supporting theorems, and 9 definitions. Every declaration has a body. It defines the actual permutation subgroup, proves its action properties and faithful transporter inclusion, constructs the top projection and a kernel embedding, and derives solvability from the local and top groups using a proved finite-product argument.

Frozen source SHA-256: `291eb746fce100586830388f0313394fd85f80675b3f8112f4c6e8c6ca8c65d2`.
Git blob: `bd57ee6d5e7b3a13feaaa77069922e4758f89bb3`.
Size: 15,316 bytes, 416 lines.

**No Lean compilation, kernel validation, or actual axiom audit has been performed.** The unchanged helper adapter's lexical source policy passes. Independent source review is queued separately. The existing frozen helper request and every earlier source are unchanged; this component is outside that request.

## Exact action and subgroup

For subgroups `P : Subgroup (Equiv.Perm α)` and `Q : Subgroup (Equiv.Perm β)`, a local family `p : β → P` and top element `q : Q` act by

\[
A(p,q)(x,b)=(p_b(x),q(b)).
\]

The local family is indexed by the input block. Consequently the proved multiplication and inverse formulas are

\[
A(p,q)A(r,s)
 =A\bigl(b\mapsto p_{s(b)}r_b,\;qs\bigr),
\]

\[
A(p,q)^{-1}
 =A\bigl(b\mapsto(p_{q^{-1}(b)})^{-1},\;q^{-1}\bigr).
\]

`action` constructs the permutation and its inverse explicitly. `wreath P Q` has carrier consisting of the permutations with such a representation. The subgroup's identity, multiplication, and inverse fields are proved by these formulas. In particular the implementation does not take subgroup closure as an extra hypothesis or replace the intended carrier by a larger generated subgroup.

`mem_of_local_components` takes a global top element and one local permutation per block, with all local permutations in the same `P`. Its quantifier order is significant:

```lean
∃ q : Q, ∀ b : β, ∃ p : P, ∀ x : α,
  g (x, b) = ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)
```

The top element is independent of the block, and each local permutation is independent of the point within that block. Classical choice assembles the local witnesses into one function `β → P`; extensionality then proves actual membership in the concrete subgroup.

## Faithful parameters, top projection, and kernel

Equality of two actions determines their local families by evaluating the first coordinate at every `(x,b)`. This proof needs no nonemptiness hypothesis. To recover the top permutation, the proof uses one fixed `x₀ : α` and reads the second coordinate at `(x₀,b)`. Therefore `action_parameters_injective` and the top projection require `[Nonempty α]`.

This restriction is necessary for the full parameter representation: if `α` is empty and `Q` has distinct elements, the product domain is empty and every top element gives the same permutation. The source does not silently infer a point of `α` from a permutation group structure.

For a member of the wreath subgroup, `chosenTop` and `chosenBase` select a representing pair. `chosen_representation` records the exact equality with its action. Top uniqueness proves that `topProjection : wreath P Q →* Q` respects identity and multiplication, independently of the chosen witnesses. Every `q` occurs using the all-identity local family, so `topProjection_surjective` is proved.

For an element in the top kernel, its representation has top coordinate one. Composition then reduces to pointwise multiplication of the local families. The source constructs

```lean
kernelBaseHom : (topProjection P Q).ker →* (β → P)
```

and proves it injective by reconstructing the underlying permutation from the local family and the trivial top coordinate. No finite-cardinality argument is used for this embedding.

## Transitivity and transporter coordinates

The transitivity theorem takes the explicit pointwise hypotheses

```lean
∀ x y : α, ∃ p : P, (p : Equiv.Perm α) x = y
∀ b c : β, ∃ q : Q, (q : Equiv.Perm β) b = c
```

and proves the corresponding statement on `α × β`. Given `(x,b)` and `(y,c)`, choose `p` sending `x` to `y` and `q` sending `b` to `c`, then use the constant local family with value `p`. No finite index set or decidable equality on blocks is needed.

For an arbitrary action domain `γ`, the source defines coordinate transport along `e : (α × β) ≃ γ`. It proves that transport is a homomorphism and injective. A transporter formula

```lean
∀ g : D, ∃ q : Q, ∀ b : β, ∃ p : P, ∀ x : α,
  (g : Equiv.Perm γ) (e (x, b)) =
    e ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)
```

then proves `D.map (coordinateHom e) ≤ wreath P Q`. It also constructs a genuine injective homomorphism `transporterHom : D →* wreath P Q`. The hypothesis supplies local transporter action data; it does not assume the asserted wreath membership, subgroup inclusion, or injectivity.

The same `P` occurs for every block in this interface. The helper supplies the concrete final embedding step once block-transporter coordinates are established. It does not choose a block system, identify a primitive bottom action, or construct those coordinates from a minimal block.

## Actual solvability proof

The conclusion is

```lean
theorem wreath_isSolvable [Finite β]
    [Group.IsSolvable P] [Group.IsSolvable Q] :
    Group.IsSolvable (wreath P Q)
```

There is no assumed solvability of the wreath subgroup, its kernel, or the function group `β → P`.

First `fin_function_isSolvable` proves solvability of `Fin n → G` from solvability of `G`, by induction on `n`:

- At zero, every function has empty domain. A constant homomorphism from `G` is surjective, so the established soluble-image theorem applies.
- At `n+1`, `headInclusion : G →* (Fin (n+1) → G)` puts the supplied element at zero and the identity at all successor indices. `tailProjection` restricts a function to successor indices. A member of the tail kernel is the image under `headInclusion` of its value at zero. Thus the kernel lies in the head inclusion's range, and the solvability-extension theorem applies to the already soluble endpoint groups.

`finite_function_isSolvable` transports this result along `Fintype.equivFin` using a proved surjective precomposition homomorphism. It assumes `[Finite β]` explicitly and does not rely on an undocumented Pi-solvability instance.

The generic `isSolvable_of_kernel_embedding` next transfers solvability to the actual kernel through an injective homomorphism, then applies the extension theorem to the kernel subtype inclusion and the original projection. Applied to `kernelBaseHom` and `topProjection`, it yields the nonempty-local-domain case.

Finally, if `α` is empty, the product domain is empty and the wreath permutation subgroup is trivial. The proof gives an explicit surjective constant homomorphism from the soluble group `Q`. Hence the final solvability theorem covers the empty-local-domain case as well.

## Finite, universe, and degenerate cases

- The action, subgroup laws, local parameter recovery, transporter inclusion, and transporter injectivity work for arbitrary types and do not assume finiteness.
- The top parameter, top homomorphism, and kernel embedding carry the explicit `[Nonempty α]` hypothesis required for that particular representation.
- The final solvability theorem needs only `[Finite β]` in addition to the two soluble-group instances. No finiteness of `α`, `P`, or `Q` is required.
- An empty `β` is included by the zero-factor finite-product argument. The action domain is then empty.
- The transitivity result uses the stated pointwise definition. On an empty product domain this quantified assertion is vacuous. Applications requiring a nonempty transitive action should supply the nonempty factor types from their degree assumptions.
- The source uses full local families `β → P`. The finite-degree application has finite `β`; no restricted-support infinite wreath construction is involved.

## Provenance and API evidence

All project source inputs are from the sole permitted repository or newly generated work for that repository. No other repository, account, or workspace was accessed for this component, and no remote write was performed.

The supplied same-repository H3 input is Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626` at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, path `proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H3.lean`. It supplies the soluble-image invocation `Group.isSolvable_of_surjective f.rangeRestrict_surjective` and the existing finite/subgroup proof context. Coordinate transport uses the elementary construction also reviewed in the locally generated `TranslationNormalizerAffine.lean`, frozen SHA-256 `5cca41d5871d5747b736d88c438ba663fe787b06e56a03b13c33b308c1787bc4`; this candidate imports neither that file nor its target dependencies.

The coordinator supplied two exact API signatures after consulting the public documentation for the already-used Mathlib dependency:

- [`Group.isSolvable_of_ker_le_range f g hfg`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Solvable.html#Group.isSolvable_of_ker_le_range), with `hfg : g.ker ≤ f.range` and soluble endpoint groups.
- [`Group.isSolvable_of_isSolvable_injective hinj`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Solvable.html#Group.isSolvable_of_isSolvable_injective), with the homomorphism inferred from its injectivity proof and a soluble target.

These are coordinator-provided current documentation checks, not a claim of pinned-runtime elaboration. This author did not access a different project repository. The concrete action, kernel embedding, transporter interface, head/tail finite-product derivation, and their composition were developed here from ordinary group reasoning. No novelty claim is made.

## Remaining checks and integration work

The following require actual Lean elaboration: constructor reductions for permutations and function-group homomorphisms; reducibility of the subgroup representation predicate under `Classical.choose`; subtype coercions in `topProjection` and its kernel; equality orientation in range membership; dependent `Fin.cases` proofs; `Fintype.equivFin` at general universes; and availability/signatures of the two documented solvability APIs in the pinned runtime.

The next structural integration must supply the transporter equation from a chosen block system with a common primitive local group, then recurse on the top action. Choosing canonical finite labels, assembling and counting the iterated family, and composing with the affine and quantitative components remain separate. This file does not claim a completed coarse-container theorem, H2 target, or kernel acceptance.
