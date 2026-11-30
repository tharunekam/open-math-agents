# Coordinator review of the finite-modulus sign results

## Reviewed claims

This review concerns the ordinary mathematical results and exact arithmetic certificates in the finite-modulus and prime-power packets. It does not add a Lean check, a catalogue-wide nonnegativity result, or a novelty assessment. The previously native-checked all-index integrality result remains unchanged.

For the arbitrary-modulus obstruction, I read the complete proof and both independent certificate algorithms. I checked the normalization C₁=1−x, the polynomial identity A_M=(1−x^M)R_M, its degree bound, its value A_M(1)=M, and its evaluation at a primitive root. The derivative product has the required M² factor. There are 511 positive Möbius exponents and 512 negative exponents; the resulting extra scale factor in each rational product bound is necessary and present in both algorithms.

The primary algorithm uses dyadic rounding and a Lipschitz estimate for sine. The independent algorithm uses decimal rational endpoints and separate alternating sine polynomials. Both establish their π intervals from rational Machin/arctangent bounds, use positive factor intervals, reverse endpoints for reciprocal factors, and decide the final inequalities by integer multiplication. I independently reproduced both output files byte for byte in a separate local reproduction directory. Exact source and output identities are recorded in `REPRODUCTION.json`.

The strict upper bound M|C′_M(ζ)|<1/30 implies |A_M(ζ)|>30M. The triangle inequality therefore gives total negative coefficient mass greater than 29M/2. Since there are at most M coefficients, some coefficient is less than −29/2. The positive constant and linear coefficients exclude residues zero and one. Periodicity of R_M and disappearance of the direct polynomial part beyond degree M−1 give a coefficient of S_M less than −29/4 at an unspecified degree between M+2 and 2M−1. The conclusion requires no enormous coefficient array and does not identify a particular degree.

The independent mathematical review also recomputed all 1,023 primary factor intervals at higher precision, proved containment in the saved intervals, and matched the large exact-product hashes. Its frozen report supplies the detailed independent proof audit.

## Positive families and recurrence

I checked the prime-power substitution directly from the two possible nonzero Möbius exponents at a new prime. Sorting divisors by that prime's valuation gives the stated recurrence, including its constant term. Iteration gives the coefficient-stabilization threshold a>v_p(n).

For prime powers, at any fixed positive degree only the factor at exponent v_p(n)+1 can contribute a negative reciprocal coefficient. This yields the lower bound (p−1)/(2p) in degrees at least two; summing the positive geometric weights gives the upper bound p/(2(p−1)). For odd q, these bounds make (3s_(q^b)(2k)−s_(q^b)(k))/2 positive, with the linear boundary handled separately. The recurrence then proves positivity for 2^a q^b.

For two odd primes p<q, the binary cyclotomic coefficients are differences of two representation counts below pq. Each count is at most one; a second representation would force a value at least pq. The reciprocal has a period with disjoint blocks of +1 and −1. Substitution preserves both flatness bounds. The pure prime-power contributions have lower bounds −1/(2p) and −1/(2q), and all mixed divisors together contribute at least −1/((p−1)(q−1)). Adding the index-one contribution gives the positive bound 13/120 at the worst pair p=3, q=5.

Together these arguments prove the stated positive family for every modulus with at most two distinct prime factors. The separate mathematician also independently checked the odd two-prime argument. The complete-period argument for each of the fifteen fixed-pair certificates is valid: after its polynomial part ends, the rational coefficient sequence is periodic, and the saved range covers a complete tail period. Those selected certificates are not evidence for a universal remainder-positivity claim.

## Consequence for the remaining work

The universal arbitrary-modulus route and the universal prime-extension remainder route are false. The original catalogue modulus is n·primorial(n), whose prime coverage and valuations depend on the same degree n. The certified negative example uses an arbitrary fixed modulus at a degree larger than that modulus. These are different hypotheses, so no catalogue counterexample follows.

The next sign argument must establish the complete coefficient at the prescribed modulus. It cannot rely on the already refuted claims that every even moment, every all-even partition block, every arbitrary modulus, or every prime-extension remainder is nonnegative. The valid restricted families and exact recurrences remain available for that work.
