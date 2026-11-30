# Independent review of FiniteGroupGeneratorBound.lean

**Verdict: pass for ordinary mathematics and source review; compilation, kernel acceptance, and an actual axiom audit remain pending. No concrete correction is requested.**

The reviewed source is `resume2-counting/FiniteGroupGeneratorBound.lean`, 8,357 bytes, SHA-256 `35a58cdb63aa80097e303d8be9b15040f04f087726b33d0b00b8653d05b2936e`. The reviewer is `/root/live_proof_review`, independent of the proof author. The candidate is a separate helper; this review does not change or claim the H2 catalogue target and does not change the earlier frozen helper request.

## Mathematical content

For a finite group G, if `Nat.card G <= 2^t`, the main result states that every subgroup H has a generating tuple `Fin t -> G`, whose closure is exactly H. It then counts all subgroups by the surjective function from such tuples to their generated subgroups, giving `Nat.card (Subgroup G) <= (Nat.card G)^t`.

The proof is complete as ordinary finite-group mathematics. It uses a direct two-coset injection and a greedy construction; it does not assume a bound on generator rank, a maximal-subgroup result, quotient classification, or the conclusion it intends to prove.

### Tuple operations and identity padding

`prepend` uses `Fin.cases` to put the new element at index zero and the old tuple at successor indices. The closure lemmas establish all three needed facts: the new element belongs to the new closure; the old closure is contained in the new closure; and if the old closure and new element lie in H, the new closure also lies in H.

Prepending the identity therefore preserves the closure exactly. The padding induction starts at the original length j and repeatedly prepends the identity until length t. The order of equality composition is correct: the new tuple's closure equals the previous tuple's closure, which equals the original closure. This handles j = t, j = 0, and the empty tuple.

### Two-coset injection

For `K <= L`, `g in L`, and `g not in K`, the map sends `(0,a)` to a and `(1,a)` to g*a. Both images lie in L.

The same-side cases use equality of underlying subgroup elements and cancellation of the common left factor g. In a mixed case, `a = g*b` with a,b in K implies `g = a*b^(-1)` lies in K, a contradiction; the other mixed case is symmetric. The code retains the correct multiplication order. It uses associativity and multiplication by an inverse, without assuming commutativity or normality of K.

This proves the injection `Fin 2 x K -> L` and hence `2*|K| <= |L|`. All subgroup types are finite because G is finite.

### Greedy growth invariant

After t choices, the tuple closure K lies in H and either K = H or `2^t <= |K|`. At t = 0 the empty tuple lies in H and its generated subgroup contains the identity, so its order is at least one. No explicit cardinal formula for the trivial subgroup is needed.

If generation is already complete, prepending the identity preserves equality with H. Otherwise, the proof chooses g in H outside K, forms the new closure L, and applies the two-coset injection. This yields `2^(t+1) <= |L|` while preserving `L <= H`. The source correctly uses the actual growing subgroup, not an ambient upper bound that would lose the doubling argument.

### The final length bound and its endpoints

The subgroup-specific theorem applies the growth invariant at exactly t. If its closure K were still proper in H, another unused element of H would give

`2 * 2^t <= 2 * |K| <= |H| <= 2^t`.

Since `2^t >= 1`, this is impossible. Thus the tuple of length t already generates H. There is no off-by-one loss: the hypothetical extra element is used only to derive a contradiction, not to lengthen the final generating tuple.

For t = 0, the order assumption forces H to have order one, and the same argument proves that the empty tuple generates it. Equality `|H| = 2^t` is permitted. The theorem imposes no nontriviality assumption and does not omit the trivial subgroup.

The ambient theorem uses the inclusion injection H -> G to pass from the bound on G to the bound on H. Finally, every subgroup is the image of some tuple under the closure function, so the cardinality inequality has the correct direction. `Nat.card_fun` and `Nat.card_fin` identify the tuple count with `|G|^t`; at t = 0 this is one.

## Lean source and API review

All ten public theorem bodies and the two private support proofs were read. The source imports only Mathlib, remains inside its own namespace, and contains no target declaration, placeholder proof, added axiom, native_decide, external theorem assumption, or invocation of an unproved parent.

The following API patterns were independently checked against the same-repository H3 source at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, Git blob `e37b5d863aa95c31b54984c8e6b60349c2e40626`:

- `induction n, h using Nat.le_induction` with `base` and `succ k hk ih` cases.
- `have h1 : 1 <= 2^k := Nat.one_le_two_pow`, including its no-explicit-argument use.
- `rw [pow_succ']` for left multiplication by the base.
- `Fintype.card_pos_iff.mpr` applied to an explicit nonempty witness.

Source: [same-repository H3](https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/proofs/Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H3.lean).

In particular, the apparent API uncertainty around `Nat.one_le_two_pow` was resolved by finding two exact instances of the same no-argument pattern in that source. No speculative edit is justified for that point.

The tuple and coset code is coherent at source level. `Subtype.ext`, left cancellation, membership witness orientation, and equality composition are correctly directed. Let-bound K, L, and the tuple are used only through reducible definitions, so the intended elaboration does not require a new mathematical equality. The finite cardinality arguments match the previously reviewed same-repository counting patterns.

The remaining compiler obligations are genuine unverified execution details: `Fin.cases` motive inference and simplification on zero/successor indices; `fin_cases` elaboration in the subtype-valued injection; automatic finite instances for subgroups and function spaces; exact cardinality-lemma elaboration; and the actual transitive axiom sets. Source inspection does not certify those obligations. A pinned Lean run with explicit type guards and complete axiom reports is still necessary.

## Scope and preservation

The earlier KernelLiftCounting and CoarseContainerArithmetic files, the frozen helper request, and its packet manifest were rehashed and found unchanged. No proof, workflow, verifier, request, control record, or repository branch was modified. No runtime was installed, no other repository was accessed, and no compilation was performed.

This helper supplies the elementary order-to-generators and subgroup-counting step of the coarse-container argument. It does not supply the affine representation, wreath embedding, structural container construction, large-orbit generator theorem, or final catalogue H2 proof. Its statements should be compiled and audited as a separate reviewed helper in a subsequent owner-coordinated request; the existing frozen request should remain unchanged.
