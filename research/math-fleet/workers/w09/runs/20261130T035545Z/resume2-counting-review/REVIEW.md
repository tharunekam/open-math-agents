# Independent source review: kernel-plus-lifts counting

## Verdict and exact scope

**PASS for ordinary mathematics and source-level review.** No concrete mathematical or source-level defect was found in the frozen candidate. **Lean elaboration, compilation, and kernel verification were not run.** This verdict is not formal acceptance and does not assert that the file compiles.

Reviewed artifact: `resume2-counting/KernelLiftCounting.lean`

- SHA-256: `9e98d91b0311de3e3573fc33d8e0f74109069c2f9321257e79bfa64e14148974`
- Git blob: `7ab4100a0e0b0af734ac1375811c711fe1942206`
- Size: 11,103 bytes; 270 lines.
- The author froze these bytes before the final review and confirmed no later Lean-source edits were needed. The hash was recomputed before recording this verdict.

The reviewer inspected all theorem statements and proof bodies. No external reads, other-repository access, GitHub mutation, or Lean execution occurred during this review. The prior repository-provenance audit report was preserved unchanged.

## 1. Noncommutative reconstruction

`eq_inf_ker_sup_of_lifts` has sufficient hypotheses: `L ≤ K` and a witness in L for every projected element of K. For `g ∈ K`, the selected `l ∈ L` satisfies `π l = π g`. The element `g * l⁻¹` lies in both K and the kernel; multiplying it on the right by l recovers g. This order is correct without commutativity. The reverse inclusion follows from both summands lying in K.

The source's rewrite orientation is consistent: `map_mul`, `map_inv`, and `π l = π g` turn the kernel goal into `π g * (π g)⁻¹ = 1`. The product simplifies using associativity and `l⁻¹ * l = 1`.

The lattice membership applications are also coherent at source level. `le_sup_left` and `le_sup_right` are subgroup inclusions used as membership implications; `sup_le inf_le_left hLK` proves the reverse subgroup inclusion.

The map-equality wrapper uses an image witness of the form `⟨g, hg, rfl⟩`. Rewriting `K.map π` to `L.map π` yields exactly a witness `l ∈ L` with `π l = π g`, rather than the reverse equality.

## 2. Projected generators, lifting, and padding

`eq_inf_ker_sup_closure_of_projected_generators` first places the closure of the lifted tuple inside K. It then proves that its image contains every projected generator and hence all of `K.map π`. The reconstruction lemma only needs this image containment and tuple membership; no quotient classification or map-closure identity is assumed.

`exists_lifted_generators` derives membership of each y(i) in the image from the closure equality, chooses one actual lift in K, and transfers the generating equality using pointwise equality of the projected tuple. The existential witnesses use the same map-membership orientation throughout.

`exists_pad_generating_tuple` sets y(i) to x(i) when the index is less than j and to the identity otherwise. Both closure inclusions are proved:

- Every padded entry is either an original generator or the identity.
- Each original index i embeds into `Fin k` because `i < j ≤ k`; the corresponding padded entry equals x(i).

The dependent-if witness and the embedded `Fin` index are compatible. After selecting the positive branch, proof irrelevance and the structure's projection/eta behavior identify the reconstructed index with i. This is a coherent source proof; exact elaboration of the tactic sequence remains untested.

The construction covers j = 0, k = 0, and arbitrary empty indexing types. It does not require a nonempty generating tuple. When k = 0 the image-generation assumption says the actual image is trivial, and reconstruction reduces to the kernel seed.

## 3. Finite-family injection and cardinality

`card_family_le_seed_mul_pow` chooses one seed and one length-k tuple for each subgroup in the family. Its decoder sends a code to the join of that seed and the tuple closure. Decoding the selected code recovers the subgroup, so equality of codes gives equality of subgroup values; `Subtype.ext` then identifies family members.

The seed map need not be injective. The argument counts selected parameter pairs and only uses reconstruction for their injectivity on family members. The family also need not contain every subgroup obtained by decoding an arbitrary pair.

The finite assumptions are mathematically sufficient: a finite group has finitely many subgroups, its subtypes are finite, and `Fin k → G` is finite. `Finite T` ensures the parameter type is finite. The cardinal simplification has the intended form
`Nat.card T * (Nat.card G)^k`.

The source relies on Mathlib's finite-subgroup, subtype, product, and function instances and on `Nat.card_le_card_of_injective`, `Nat.card_prod`, `Nat.card_fun`, and `Nat.card_fin`. Those exact instances and API elaborations have not been exercised by a compiler in this review.

Empty-family cases are sound. If T is empty, the representation premise forces the family to be empty. Classical choice of a function from that empty family does not require an inhabitant of T. Likewise, an empty admissible-kernel family forces an empty counted family. Groups themselves are nonempty, and k = 0 gives the expected one empty tuple.

The generic kernel-counting theorem does not require B to be finite; only G and the counted parameter types enter its right-hand cardinality. The product specialization correctly requires both factors finite.

## 4. Product kernel and final family bound

`firstHom` is the homomorphism a ↦ (a,1), and `secondHom` is the second projection. Their multiplication fields have the correct equality direction. `firstKernel K` is exactly the subgroup of A whose embedded elements lie in K.

In `inf_secondKer_eq_firstKernel_map`, an element p of the kernel has p.2 = 1, so the embedded p.1 equals p. Conversely an embedded first-factor element lies in the second-projection kernel by definition. The source's witness equality `firstHom A B p.1 = p` uses `hpker.symm`, the correct orientation.

The specialized lift theorem substitutes this kernel identity into the general reconstruction and reverses the resulting equality as needed by the decoder. The projected-tuple equality reduces definitionally to the second coordinate equality.

`card_product_subgroup_family`, its all-kernels version, and the shorter-generators version therefore express the intended finite bound. The generator hypothesis concerns **each actual second projection of a subgroup in P**. It is never propagated from a container to arbitrary subgroups, and P retains any application-specific orbit/transitivity predicate.

The arbitrary predicates P and Q need no closure properties or decidability assumptions for the stated mathematical result. The development uses polymorphic carrier/index types; no mathematical step identifies G, B, or the seed type. Successful universe and typeclass elaboration is part of the outstanding compiler check.

## 5. Review disposition and remaining work

No corrective edit was requested. The reviewer sent the author and coordinator the concrete findings above and confirmed the frozen source hash.

After removing comments, a static token screen found no `sorry`, `admit`, new `axiom`, `unsafe`, `native_decide`, `#eval`, `run_cmd`, or `run_elab`. This screen is supplementary evidence and does not replace kernel checking or dependency inspection.

The file remains a generic helper candidate in the `BoundedOrbitCounting` namespace. It declares no `OMA.solution`, claims no catalog closure, and does not prove the complete bounded-orbit transfer H2. The group-theoretic inputs, action/orbit restriction and relabelling, application-specific counting, and final transfer remain separate work.

Before treating this as formal evidence, compile these exact bytes under the permitted repository's pinned Lean/Mathlib toolchain, resolve any resulting API or elaboration failures, and inspect the resulting theorem dependencies. Any source change requires a new hash and a review of the changed proof.
