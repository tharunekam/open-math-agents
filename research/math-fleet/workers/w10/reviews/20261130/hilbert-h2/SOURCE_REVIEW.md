# Independent source review: Hilbert5 finite-kernel H2

## Verdict

**Source review passes: no semantic blocker found.** The proof is a complete assembly for the exact catalog reduction step `Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2`. It is not a proof of the whole Hilbert fifth problem. This review did not compile the file, run the official checker, or observe the transitive axiom result; those are separate gates being run by the submission-progress worker.

The audited proof has SHA256 `92402afbb3df0f1a50a28b4c7b4722c73e0e85e556d92efd7c54a6eb4c9b3c0e` (91,214 bytes). Its supplied parent reduction has SHA256 `2be1082af553bc8d6398647f9c2805a8f15fef38f4a5b6e5ebda93c5260ee709` (10,876 bytes). All inspected source inputs and hashes are in `source-review.json`.

## Exact mathematical scope

For a connected Hausdorff topological group H, compact normal subgroups K2 <= K1, and real-analytic Lie group presentations of H/K1 and H/K2 with equal finite dimensions, the theorem proves that K1 / (K2 subgroupOf K1) is finite. The ambient group H is not assumed to be a Lie group. The Lie group presentations are continuous group isomorphisms with the actual quotient groups, not unrelated chosen group structures.

The final `OMA.solution` is explicitly typed as the imported parent H2. It supplies `sol_h1`, `sol_h2`, and `sol_h3` to the inlined internal reduction. No extra premise or restricted dimension is added. The internal reduction agrees with the existing local reduction file modulo comments and whitespace.

## Why the assembly establishes that statement

The natural continuous surjection H/K2 -> H/K1 becomes a continuous surjective homomorphism between the two analytic Lie group presentations. Connectedness of H descends to the source presentation; its finite-dimensional Euclidean charts give local compactness. The proved sigma-compactness lemma then gives the countable chart cover required by the local-injectivity argument.

The Cartan component proves C1 regularity of a continuous Lie-group homomorphism. The long local proof builds a normalized bump and the identity Psi(f(x))=H(x) by an explicit change of variables. It establishes the required integrability, local Lipschitz domination, and differentiability under the integral. The derivative of Psi lies within norm 1/2 of the identity and is invertible, so a local inverse recovers differentiability of f. The local group law supplies a continuous derivative. For unequal dimensions, a product-group endomorphism F(x,y)=(1,f(x)) reduces to the local equal-space argument. Translation extends the result from the identity to all group elements.

For a surjective C1 homomorphism between equal-dimensional Lie groups, the proof covers the source by countably many chart domains. If all coordinate derivatives were singular, the pinned Mathlib theorem `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` would make every chart image null. A countable union of them cannot cover the nonempty open target chart. A regular point therefore exists; the inverse function theorem yields local injectivity there, and group translation moves this neighborhood to the identity. This avoids assuming second countability separately. Dimension zero is included.

The image of K1 in H/K2 is compact and lies in the kernel of the induced homomorphism. Every translate of the interior of a locally injective identity neighborhood intersects this compact image in at most one point. Compactness gives a finite subcover, so the image is finite. The kernel of K1 -> H/K2 is exactly K2 subgroupOf K1. `QuotientGroup.quotientKerEquivRange` then gives the required finite quotient. The supplied compactness assumption on K2 is unused by this particular proof, which does not weaken the target.

## Trust and dependency inspection

The 1,448-line proof contains no `sorry`, `admit`, new axiom, `unsafe`, `native_decide`, `ofReduceBool`, `implemented_by`, `extern`, `run_elab`, `run_tac`, opaque declaration, or custom elaborator. It has no section variable commands that could leave implicit additional premises on the final declaration. Its only option changes are heartbeat limits. Ordinary `decide` uses discharge small arithmetic/order propositions; they are not native unchecked computation.

The exact parent and two local ancestor reductions contain no textual `sorry`. The transitive formal-conjecture statement file does contain five sorry-based declarations, including the root theorem. The reviewed proof does not explicitly invoke those statements as proved facts; ancestor reductions refer to the root type through `type_of%`. The official checker must still confirm that `OMA.solution` has no transitive `sorryAx` or other forbidden axiom. Static inspection does not certify that gate.

The analytic library declarations were read at Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; formal-conjectures is pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The primary definition `LieGroupPresentation` was also inspected and contains no missing proof or additional conjectural field.

## Small documentation issue

The introductory comments give textbook theorem numbers "from memory." Their precise numbering was not verified and should not be repeated as authenticated citations. This is a documentation issue; the proof does not invoke those references as assumptions.

## Reporting and next action

Combine this positive source review with the separate exact-source official verdict and axiom output. Until those are observed, say "source review passed; kernel gate pending." If they pass, report verification of this existing finite-kernel reduction step. Do not call it a new solution of Hilbert5, create a duplicate PR, or infer that upstream has merged it. No proof files, runtime files, remote branches, or submissions were modified by this reviewer.
