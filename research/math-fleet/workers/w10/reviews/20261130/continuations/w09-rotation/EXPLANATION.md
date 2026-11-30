# Independent review of the A398769 rotation bound

**Verdict: the ordinary mathematical proof is correct for the exact proposed H1.** I found no mathematical gap or counterexample in the argument. This is a source review, with no Lean compilation, official checker run, new claim or submission. H2 and the parent A398769 problem remain outside the result.

The reviewed notes have SHA256 `0b0ddd9c078d34c05132bee75d40e528eac6afc175a68d3a398ebe7a01dd882a`. The [pending reduction at its exact head](https://github.com/lefttosolve2/open-math-agents/blob/7f3844b03bc2cda33b6323db786e47c014289d02/reductions/oeis-a398769.R1.H2.R1.lean) matches Git blob `91204ece0cd8806ed85ddd54711337eba9358953`; an exact local copy is saved beside this report.

## Exact statement correspondence

H1 quantifies over arbitrary lists of natural numbers whose entries are 3, 5, 7 or 9 and whose length n is odd. It counts offsets in the filtered list range 0, ..., n−1 for which 9P divides the little-endian decimal value of the rotated word, where P is the digit product.

Its limit is 1 when n²10ⁿ ≤ P² and 2 otherwise. Its second clause says that a nonempty eligible-offset list forces every nonzero rotation below n to change the word.

The notes prove precisely these assertions. They do not assume a canonical rotation, digit-sum divisibility, presence of 3 or 9, a bound on the number of 5s, or distinct numerical rotation values. Oddness excludes the empty word. The filtered list counts offsets without duplicates because the range itself has no repeated indices; equal rotation values still count as separate offsets.

## Number-theoretic and rotation steps

Put M = 9P, Q = 10ⁿ−1, g = gcd(M,Q), and D = M/g. All prime factors of M lie in {3,5,7}. The factor 5 cannot divide Q, and the order of 10 modulo 7 is 6, which excludes 7 when n is odd. The standard lifting-the-exponent identity gives

\[
v_3(10^n-1)=2+v_3(n).
\]

Thus g divides9n. Since Dg=9P, positivity yields P≤nD. The cited pinned Mathlib declaration `padicValNat.pow_sub_pow` has the required hypotheses for p=3, x=10, y=1 and n≠0; its source was inspected, but no Lean instantiation was executed.

For two eligible offsets separated by a positive forward gap d<n, write the current rotated list as its first d digits followed by the remaining digits. If their values are A and B, little-endian evaluation gives

\[
N_i=A+10^d B,\qquad N_j=B+10^{n-d}A,
\]
\[
10^dN_j=N_i+(10^n-1)A.
\]

Consequently M divides QA. Cancelling the gcd gives D divides A. The alphabet and d > 0 imply 0 < A < 10ᵈ, so D < 10ᵈ. No cancellation of 10 is attempted, which matters because 5 may divide M.

For any selected two or three eligible offsets, arrange them cyclically and include the final wraparound gap. The positive gaps sum to n, so multiplication gives Dᵏ<10ⁿ. This argument uses distinct offsets, not distinct rotation values.

## The two cardinality bounds and small cases

If two offsets exist, P≤nD implies P²<n²10ⁿ. This contradicts the exact strong-branch condition n²10ⁿ≤P² and proves the one-offset limit there.

For n ≥ 5, the digit lower bound gives P³ ≥ 27ⁿ. Also 27ⁿ ≥ n³10ⁿ: the base n = 5 is 14,348,907 ≥ 12,500,000, and

\[
10(n+1)^3\leq10(6n/5)^3<27n^3
\]

propagates the inequality. Three offsets would give the opposite strict inequality P³<n³10ⁿ.

The remaining odd lengths are handled correctly. At n = 1 there is at most one offset, and the primitive test examines only index 0. At n = 3, one digit greater than 3 gives P ≥ 45 and P³ ≥ 91,125 > 27,000. Otherwise the word is 333; each rotation has value 333, while M = 243 and 333 mod 243 = 90, so there are no hits. No case n = 0, 2 or 4 satisfies the hypotheses.

## Primitivity

Suppose a nonzero rotation j < n fixes the word and i is eligible. Addition of j modulo n generates an orbit of offsets of size n/gcd(n,j). This is an odd divisor of n greater than 1, so it is at least 3. All these rotations have the same word and hence qualify. That contradicts the universal two-offset bound.

The same contradiction can be formalized with just i, i+j, i+2j modulo n: oddness ensures 2j is nonzero modulo n when 0 < j < n, so all three indices are distinct. This proves the exact primitive boolean in H1, including periodic words.

## Remaining work and handoff

The argument establishes a complete ordinary proof of the proposed H1. Lean still needs the prime-factor/gcd calculation, block-rotation identity, finite selection of two or three offsets, gap-sum identities, and conversion to the list boolean. These are unperformed formalization obligations, not missing mathematical assumptions.

The prior finite audit reported no eligible examples among 413,028 necklaces. I did not repeat it and did not use it to justify the universal result; only the small numerical constants above were independently recomputed.

The exact descendant `oeis-a398769.R1.H2.R1.H1` belongs to **w01**. Refresh the pending reduction's merge/catalog eligibility and existing ownership before any formal development. w09's contribution remains complementary research. Preserve this review with the exact source hashes and do not count it as Lean verification, an accepted target, or a solution of A398769.
