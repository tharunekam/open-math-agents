# Independent review: global soluble-subgroup counting transfer

## Verdict and exact scope

Pass for ordinary mathematics and Lean source review only. I found no concrete correction and made no source changes.

Reviewed source hashes:

- GlobalSolubleCountTransfer.lean: 4762ecfdd6199b03dbdd1d1c8a4e2adf58259b509f77ae574acc3d69958af351, 202,228 bytes.
- GlobalSolubleCountTransfer.inc: d0bf669eaeccfe7eb8460cda9868215540e7f8fff5732ba59894d942b8d0b611, 10,113 bytes.
- ElementaryContainerOverhead.lean: 220972c5d8d61e55624fbe4a3df87559c294fd591bed14ecc3de389edd4f5ab9, 3,548 bytes.

I read all eleven new global theorem bodies, all five elementary arithmetic theorem bodies, the two finite-instance proofs, the two abbreviations, and the two premise definitions. I checked the exact interfaces of the inherited coverage and index-count theorems and the inherited exponent absorption theorem.

The full bundle's inherited bodies were independently byte-checked against their frozen sources and prior review records. This report does not claim a fresh line-by-line review of every inherited proof in the 202-kilobyte bundle. It also does not claim Lean compilation, kernel acceptance, or actual axiom-report inspection.

The conclusion remains conditional on GlobalSolubleCountTransfer.PerContainerTransfer C. This is not an unconditional proof of the catalog H2 obligation.

## Exact assembly and statement fidelity

The complete bundle equals the four expected bodies in order: labelled orbit containers, bounded-orbit exponent arithmetic, the new elementary overhead, and the new global fragment. Each body occurs once. Only their initial shared Mathlib imports and surrounding whitespace are normalized. The resulting file has one import.

I independently compared the conclusion of conditional_target_H2 against the pinned target's H2 definition, after removing whitespace only. They match. The additional hypothesis PerContainerTransfer C is outside that conclusion and remains explicit. The target copy has SHA-256 a1dd496150dc4c80083fef30c8eacaaf2383a80ffc4997f309982b26d237e6c5 and Git blob 6794c43a04cce6cfdead924756ed42efa19fc949.

The existing unchanged adapter's lexical source policy passes for both the complete bundle and the standalone elementary file. The script check_review_inputs.py performs these byte/interface checks without invoking Lean or the official checker. BYTE_AND_INTERFACE_CHECKS.json records the results.

## Finite families and the selected-container injection

SameOrbitSubgroups C is exactly the subtype of ambient permutation subgroups D satisfying D<=C and equality of their actual orbit equivalence relations. Its ambient subgroup type is constant; the index-dependent part is only the predicate.

SolubleSubgroups n is the exact subtype counted by the target. The two finite instances use the finite ambient permutation group on Fin n, finite subgroups, and finite subtypes. They do not assume that the selected family has already been counted.

The inherited covers_soluble_exact_orbit_relation theorem supplies a containing index whose container orbit relation equals D's orbit relation. The new proof reverses this equality in the correct direction and installs the soluble-group witness only to invoke that coverage theorem.

The selected code stores both the index and D itself. A projection from its dependent Sigma target to the underlying ambient subgroup is well typed because that ambient type does not depend on the index. Equality of codes therefore yields equality of D's underlying subgroup values; Subtype.ext supplies equality of the soluble-subgroup values. No uniqueness of the chosen covering container is required.

The cardinal comparison then uses this actual injection. Finiteness of the target dependent sum follows from the existing finite labelled-index instance and the new finite-fiber instance.

The local family has no extra solubility predicate. This causes no counting problem: the local bound is explicitly for this whole same-orbit family, and each actual container is soluble in the inherited construction. The injection itself needs only containment and orbit equality.

## Real cardinal sum and index multiplication

card_sigma_real_le_const first introduces Fintype instances for the finite index and its finite fibers. The Sigma cardinal identity, followed by natural-to-real cast distribution over the finite sum, gives the sum of the real fiber cardinalities. Pointwise upper bounds by M sum to card(index)*M.

The claim needs no integrality or nonnegativity assumption on M. An empty index gives zero on both sides even if M is negative. With a nonempty index, the fiber-cardinality hypotheses already force the relevant nonnegative-cardinality comparisons. The proof only adds inequalities at this stage.

card_soluble_le_index_mul subsequently replaces the actual index cardinal with the proved bound n^n*n!*2^(65*n). This is where multiplication by M needs a sign, and the theorem includes exactly the premise 0<=M. In the exponential application, M is positive for every real exponent, independently of the sign of the error offset.

## The five elementary arithmetic proofs

1. **factorial_le_self_pow.** The current official Nat.factorial_le_pow interface has the explicit natural argument and the claimed n!<=n^n conclusion. It includes n=0, with both sides equal to one.

2. **logb_two_le_four_sqrt.** The proof obtains 1/2<=log(2) from the lower logarithm inequality at 2, hence a strictly positive denominator. Applying log(x)<=x to x=sqrt(n), and the nonnegative-input logarithm-of-square-root identity, gives log(n)<=2*sqrt(n). Multiplying the denominator lower bound by 4*sqrt(n)>=0 gives 2*sqrt(n)<=4*sqrt(n)*log(2). Division by the positive denominator proves the result. The two logarithm APIs used permit a nonnegative argument, so the n=0 case is included under Mathlib's total logarithm convention. No numerical approximation of log(2) is used.

3. **nat_power_eq_two_rpow_logb.** The assumption n>=1 supplies the positive argument required by the real base-two logarithm inverse. Replacing n by 2^(log_2 n), then using the real-power multiplication and natural-cast power identities, gives the exact equality for every natural k, including k=0. The real-power rewrite is specifically instantiated and matches the right-hand real exponent; it does not incorrectly rewrite the natural outer power.

4. **labelled_overhead_nat_le.** Multiplying n!<=n^n by n^n and then by 2^(65*n) gives the inequality. The two powers combine by exponent addition, and n+n=2*n. At n=0, 0^0=1 is handled by the natural power definition.

5. **labelled_overhead_le_two_rpow.** The natural inequality is cast to reals. The preceding exact natural-power identity applies to n^(2*n), while Real.rpow_natCast handles the base-two natural power. Reverse use of Real.rpow_add joins the factors. The theorem correctly requires n>=1, so no invalid logarithmic inversion at zero is used.

## Positive-degree global bound

count_of_per_container_positive multiplies the actual labelled-index bound by the local exponential estimate. Both multiplicative factors used for order comparison are nonnegative, regardless of the real offset a.

The two base-two real powers combine to the exponent

    n^2/16 + a + 2*n*log_2(n) + 65*n.

The corrected, unchanged BoundedOrbitExponent.absorb_container_overhead theorem applies with the newly proved logarithm estimate. For n>=1, its use of sqrt(n)>=1 absorbs the linear term, and the exact coefficient is 65+2*4=73.

No sign condition on a or g is introduced, and the quadratic coefficient remains exactly 1/16.

## Zero degree and arbitrary real error functions

subgroup_fin_zero_eq_top proves every permutation of Fin 0 is the identity by function extensionality on an empty domain. Hence every ambient subgroup is top. A constant map to PUnit is therefore injective on the soluble-subgroup subtype, proving that its cardinal is at most one.

The small-orbit hypothesis at n=0 applies to the bottom subgroup without any condition on C: its pointwise orbit condition is vacuous. The bottom group is proved soluble directly from commutativity of permutations of an empty domain.

Its subgroup type is finite and inhabited by bottom, so its cardinal is at least one. Thus the given small-orbit premise itself yields 1<=2^(g 0). This supplies the needed zero-degree bound. The proof never assumes 0<=g 0 or invokes the positive-degree logarithmic inversion.

For a negative g 0 incompatible with that inequality, the inconsistency belongs to the supplied premise. The theorem still quantifies over arbitrary real-valued monotone functions g; it does not silently restrict the quantifier.

## Exact conditional target and remaining obligation

SmallOrbitBound C g matches the target's hypothesis literally: it quantifies over every natural degree and every soluble permutation subgroup, tests the cardinal of each actual orbit against C, and bounds all subgroups of that group.

PerContainerTransfer C quantifies over every monotone g satisfying this hypothesis, then demands the exact same-orbit per-container bound at positive degrees only. Its C is fixed before g and n are chosen.

transfer_with_constant_73 separates degree zero and positive degrees as described above. conditional_target_H2 chooses that same C and the nonnegative real constant 73, independent of g and n, and supplies the exact target conclusion.

The new source therefore provides the conditional counting transfer, including actual family coverage, selected injection, real finite sum, overhead, and zero-degree treatment. It does not discharge PerContainerTransfer C. In particular it does not prove the remaining large-orbit generating-tuple theorem, assign the required short tuple to each actual large-orbit image, or close H2.

## API evidence and verification limits

I independently opened the current official documentation for:

- [Natural factorial basics](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Factorial/Basic.html).
- [Real logarithm basics](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Log/Basic.html).
- [Logarithms in a specified base](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/SpecialFunctions/Log/Base.html).

These support the inspected factorial, logarithm, and real-power inversion signatures. The real-power rewrite pattern was also compared with the exact same-repository target reduction. No documentation source link to another repository was opened. Current documentation is not evidence of successful elaboration against the pinned Mathlib revision.

Remaining runtime obligations include dependent choice/projection elaboration, finite Sigma instance synthesis, cast and finite-sum simplification, the elementary arithmetic tactic calls, and the empty-domain solubility proof. These are verification limits, not observed compiler failures. No concrete mismatch was found that warrants editing the frozen source.

No external mutation, workflow change, verification-request change, or source edit was made by this review.
