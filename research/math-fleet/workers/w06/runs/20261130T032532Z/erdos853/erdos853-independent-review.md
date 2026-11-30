# Independent review: Erdős 853, reduction H1

**Status: PASS for the ordinary mathematical proof and static Lean source review.** No compiler or kernel execution was performed by this reviewer. The repository checker must still validate the exact file in its pinned environment and audit its actual axiom dependencies.

## Exact reviewed artifact

- File: `Erdos853.erdos_853.parts.i.R1.H1.lean`
- SHA256: `e2666d1065219ad065b970a579a8f69dcc3dcae2c7f7deb2b2f0eb92b3766672`
- Size: 3600 bytes; 97 lines.
- Declared theorem: `OMA.solution : OMA.R_Erdos853_erdos_853_parts_i_R1.H1`.
- Pinned repository source: `528f38f78a24a16b211dc1bb4b27fe3e1b376221`; source hashes and official API URLs appear in the companion JSON.

## Statement fidelity

The exact existing obligation assumes that every positive even integer occurs as the difference between consecutive primes. It concludes that the least positive even gap missing from the observed prefix tends to infinity. The final theorem adds no assumptions and proves this entire conditional obligation. It does not discharge the gap-occurrence premise or establish either unconditional Erdős 853 conjecture.

## Proof review

1. **Consecutive-prime indices.** For primes p<q with no intermediate prime, the count of primes below q is the count below p plus one. The hand induction includes p and excludes q correctly. Applying `Nat.nth_count` twice identifies p and q at adjacent indices. The official dependency source confirms that global `primeGap n` is the forward difference between these adjacent primes.

2. **The least missing value exists.** For any finite prefix of an arbitrary natural-valued function g, let M be its finite maximum. The positive even number 2(M+1) exceeds every prefix value. Consequently the missing-even set is nonempty before `Nat.sInf_mem` is used; the infimum of an empty set cannot create a false zero value.

3. **A finite threshold exists for each bound.** Select one occurrence index f(t) for every positive even t, extending by zero on other values. For a bound b, let X be the maximum of these indices for t<b. If x>=X and the least missing value m were below b, the chosen occurrence f(m)<=X<=x would contradict its missingness. This proves the exact atTop convergence criterion. Using `Finset.range b` is sufficient, including b=0.

4. **The hypothesis applies to every required t.** Positivity and t mod 2=0 imply that k=t/2 is at least one and 2k=t. The premise provides consecutive primes p and p+2k. The indexing lemma yields a prime gap equal to their difference, which is t. The natural subtraction is safe because p<=p+2k.

5. **Assembly.** The final theorem unfolds H1 and the definition of r, then applies the generic convergence lemma to global `primeGap` with the occurrence fact just obtained. The set and index bound n<=x are unchanged.

## Dependency review

The imported Erdős 853 source contains placeholder proofs of the root conjectures. The candidate does not reference either declaration. Its helpers use ordinary prime-count identities, finite suprema, natural infimum membership, the atTop limit criterion, and arithmetic/logic tactics. No `sorry`, `admit`, explicit `axiom`, `unsafe`, `native_decide`, or `sorryAx` occurs in the reviewed code. Classical choice is used to choose occurrence indices and is expected to appear among standard dependencies. Static source review is not a replacement for the checker’s actual axiom audit.

## Source references

- [Pinned reduction](https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/reductions/Erdos853.erdos_853.parts.i.R1.lean)
- [Official global primeGap definition](https://google-deepmind.github.io/formal-conjectures/src/FormalConjecturesForMathlib/NumberTheory/PrimeGap/)
- [Natural infimum API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Lattice/Nat.html)
- [Finite supremum API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Lattice/Fold.html)
- [atTop convergence API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Filter/AtTopBot/Basic.html)
- [Natural count API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Count.html)
- [Natural nth API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Nth.html)
