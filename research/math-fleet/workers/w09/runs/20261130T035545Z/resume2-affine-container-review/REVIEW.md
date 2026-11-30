# Independent review of the affine-container construction

## Verdict and exact scope

**Pass for ordinary mathematics and Lean source review after one targeted rewrite-order correction.** No further correction was found. This is an independent review by `/root/live_proof_review` of the 22-theorem frozen affine base written by `/root/counting_formalization` and the nine new container theorems written by `/root`. All 31 public theorem bodies, the 17 supporting definitions, the hypotheses, and the cardinality conclusion were read. No Lean compilation, kernel acceptance, or actual axiom-report check was performed.

This review binds the following corrected source bytes. A new immutable source commit was not supplied to the reviewer, so these are exact local byte identities rather than an assertion of remote existence.

| Source | SHA-256 | Git blob | Bytes |
|---|---|---|---:|
| `resume2-affine-container/AffineContainer.lean` | `2e32a88b8546e87a214580c7263017dc5e36875e89cf807843f1adc9667eccdd` | `dab4eebf9e58738987a853240f1fc34e747b107b` | 22,685 |
| `resume2-affine-container/AffineContainerExtension.lean` | `f5412febf95ac5a2f9c7a434975e14aeb49107ec699ecfda6caed11c1b4da4d7` | `c01a9f6bf0a7f38781adf08aa57bad128987b4f7` | 6,755 |
| Preserved `resume2-affine/TranslationNormalizerAffine.lean` | `5cca41d5871d5747b736d88c438ba663fe787b06e56a03b13c33b308c1787bc4` | See machine-readable check | 15,828 |

The standalone bundle contains the entire frozen affine body exactly once, after removal of its initial import and following blank line, and the corrected extension exactly once. The only other bytes are one `Mathlib` import, the standalone-status comment, and blank lines. The public theorem count is exactly 22 + 9 = 31.

## Correction history

The initially supplied bundle had SHA-256 `fd94daf8111d364abb65386281c09c799915476c3dd0385d663385840dfd0bc3`, and its extension had SHA-256 `c110b8de3b4553d4d3a5f63c75e16055f4f10a4e8268916c091e60ae548d8b64`.

The last calculation step of `AffineContainer.linearProjection_kernel_comm` originally used:

```lean
_ = b.1.1.1 (a.1.1.1 x) := by rw [hfb, hfa]
```

At that point the left side is already `b.1.1.1 0 + (a.1.1.1 0 + x)`. The unrestricted forward rewrite can encounter the applications at zero on the left before reaching the intended composed application on the right. The reviewer requested explicit arguments:

```lean
_ = b.1.1.1 (a.1.1.1 x) := by
  rw [hfb (a.1.1.1 x), hfa x]
```

Root applied the same change on one line. The two specialized rewrite lemmas target the right-side `b(a x)` and then `a x`, leaving identical expressions. Replacing this one corrected text occurrence with the old one independently reproduces both original source hashes. There were no other source changes.

This is a source-level rewrite-order finding. No compiler failure was observed, and the corrected source has not been compiled in this workspace.

## Review of the copied affine base

The first additive section works over an arbitrary `AddGroup`, rather than relying prematurely on commutativity. A left translation is the permutation sending `x` to `a + x`. Evaluating the conjugation equation at `g x` gives the intertwining identity with the correct multiplication orientation. Conversely, an intertwining identity proves the conjugation equation by evaluation at `g.symm x`.

For a translation normalizer, the chosen additive part is `g x - g 0`, with the offset on the right. This is the correct convention even for a noncommutative additive group. Its inverse is explicitly `g.symm (y + g 0)`. The proof of additivity uses the translation-intertwining identity and its specialization at zero; cancellation and associativity suffice. The inverse-normalizer proof then uses this actual additive automorphism. Thus the original one-direction conjugation condition is enough to construct an automorphism; no unjustified equality of translation subgroups or finite-set argument is needed.

The prime-torsion section constructs an actual `Module (ZMod p) V`. It represents a residue by its natural value and uses the stated p-torsion hypothesis to eliminate the multiple of p in quotient-and-remainder decompositions. The corresponding `ZMod.val_one`, product/sum residue, and repeated-addition patterns occur in the cached same-repository H3 source listed below. This is source evidence for those interfaces, not a fresh compilation result.

In the prime-field section, scalar action is reduced to repeated addition, so every additive automorphism becomes linear over `ZMod p`. This relies on the prime-field scalar choice, rather than an unjustified claim about arbitrary extension fields. The linear part has the advertised formula, and its uniqueness follows by cancellation of the translation term. The homomorphism calculation for a composition removes the image of zero and distributes the additive part over subtraction. The parameter pair consisting of translation vector and linear part determines the permutation by extensionality.

The coordinate section transports permutations by the equivalence and proves both the multiplication law and injectivity. In the regular-normal section, an abelian transitive subgroup of a concrete permutation group is regular: an element fixing the base point fixes every orbit point by commuting with a transporter, and equality of actual permutations forces that element to be the identity. The use of `b⁻¹ * a` gives the required equality orientation. Normality supplies the conjugate `g * a * g⁻¹`; the resulting coordinate action intertwines translations correctly.

Finally, `exists_soluble_affine_coordinates` constructs the commutative group structure without changing the underlying subgroup group operations, constructs the prime-field module, and supplies the orbit equivalence and linear homomorphism. The value of the orbit equivalence at zero is the base point by definition. The faithful parameter statement follows from the previously proved injections. Solvability of the linear range follows from a surjective image of the soluble source group. Neither an affine representation nor solvability of the whole translation-normalizer group is assumed.

## Review of all nine new container theorems

### Actual subgroup construction and membership

`linearPreimage H` is the comap of the given linear subgroup along `linearPartHom`. `affineSubgroup H` is its image through the normalizers' subtype homomorphism into `Equiv.Perm V`. Both definitions therefore construct actual subgroups.

`mem_affineSubgroup_normalizer` unfolds this mapped-subgroup membership into a translation-normalizer witness and membership of its linear part in H. The reverse implication constructs that precise subtype witness; the forward implication retains the same underlying permutation.

`mem_affineSubgroup_iff` identifies membership with a full affine formula `g x = b + L x`, with `L ∈ H`. In the reverse direction, the formula at zero identifies `b = g 0`. Additivity of L supplies the translation-normalizer condition, and the explicit linear-part formula identifies the recovered part with L. The equality transport of the H-membership proof has the correct direction.

### Translations and transitivity

`translation_mem` uses the identity linear automorphism, which belongs to every subgroup H. `affineSubgroup_transitive` explicitly chooses translation by `y - x`, whose application at x is y. No transitivity hypothesis on H and no finite-dimensionality hypothesis are used.

### Kernel commutativity and solvability

`linearProjection H` has domain `linearPreimage H` and codomain H. Its output membership is exactly the comap proof, so the projection does not demand an extra invariant-subgroup assumption.

For `linearProjection_kernel_comm`, an element of the kernel has identity linear part. The affine formula therefore reduces its action to translation by its value at zero. Composing two such translations commutes because V is an additive commutative group. The three nested `Subtype.ext` steps remove, in order, the kernel, the linear preimage, and the normalizer subtype. Permutation extensionality then leaves the stated pointwise equality. The specialized final rewrite described above completes the intended source argument without the unrestricted first-match hazard.

`linearPreimage_isSolvable` first obtains solvability of the kernel from the proved commutativity. It then applies `Group.isSolvable_of_ker_le_range` to the inclusion of that kernel and the projection into H. The remaining inclusion is witnessed by the element itself. The codomain's solvability is exactly the theorem's `[Group.IsSolvable H]` hypothesis; solvability of the preimage is the conclusion being derived. The current [Mathlib Solvable documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Solvable.html#Group.isSolvable_of_ker_le_range) supports this extension interface. That page was independently inspected, but it is not pinned-runtime evidence.

`toAffine` preserves the underlying permutations and is a homomorphism. `toAffine_surjective` reconstructs a preimage from the normalizer membership equivalence. `affineSubgroup_isSolvable` transfers solvability across this explicit surjection. The current [commutativity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Solvable.html#Group.isSolvable_of_comm) and [surjection](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Solvable.html#Group.isSolvable_of_surjective) interfaces agree with these uses; the latter also appears in the cached H3 proof.

### Cardinality of the actual soluble affine family

`card_soluble_affine_family_le` counts the range of the build function on the subtype of linear subgroups satisfying `Group.IsSolvable H`. This soluble-subgroup filter remains in the actual family being counted.

When V is finite, a linear automorphism injects into the function type `V → V`, so the linear automorphism group and its type of subgroups are finite. The soluble-index type D is a subtype of that finite subgroup type. The proof defines an explicit surjection from D onto the build function's range, supplies finiteness of the range, and uses the surjective cardinal inequality. The final inequality is the subtype inclusion of D into all linear subgroups. Both cardinal inequalities have the correct direction.

This bound does not require distinct indices to produce distinct containers. The construction would still be valid as an upper bound if several H gave the same subgroup. It does not assume the desired affine-family cardinal inequality as an input.

## Boundaries and precise resulting interface

A singleton module and the trivial linear subgroup are covered. V is already inhabited by its additive identity, so an empty-type exception is not hidden in the proofs. The translation and solvability results do not require V to be finite. Only the final cardinal theorem introduces `[Finite V]`, and it does not need a separately stated finite-dimensionality instance.

The new final numerical statement is an upper bound by the number of all linear subgroups. It does not itself declare the later numerical `2^(64 * degree)` consequence. The existing linear-subgroup counting helper is a separate input for such a composition.

The frozen base provides an affine coordinate formula for a soluble source with a regular normal elementary abelian subgroup. The new membership equivalence makes the subsequent containment composition available, but this bundle does not separately declare that final source-action containment theorem. No general permutation-group structural covering theorem or full target conjecture is claimed by this review.

## Source, API, and execution evidence

The unchanged local helper adapter was loaded from `resume2-helper-request/adapter/verify.py`, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. Its actual `check_source_policy` passed on the frozen affine base and the corrected standalone bundle. The extension is checked through its exact occurrence in that bundle. The policy or workflow was not edited.

Same-repository API evidence came from cached H3 at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, path `proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H3.lean`, Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626`. Its local bytes independently reproduce that blob. Observed patterns include the prime-field module construction, repeated-addition linearity, surjective solvability transfer, and finite injection through `DFunLike.coe`.

The only newly consulted external reference was the root-specified public dependency documentation page for solvability. No other repository source was opened, and no runtime or dependency was installed. The current frozen 56-pair request and its final manifest were hash-checked and remain unchanged.

The remaining gate is elaboration of these exact corrected bytes in the established pinned runtime, including section parameters, local typeclass instances, nested subtype coercions, and availability of the documented extension APIs at that pinned revision. Actual source and guard axiom reports require a later authorized verifier run. No such run or report is claimed here.

`BYTE_AND_POLICY_CHECK.json` records source bytes, source identities, the exact one-replacement history, all 31 declaration names, assembly preservation, and the policy result. `REVIEW.json` records this review's disposition and limits.
