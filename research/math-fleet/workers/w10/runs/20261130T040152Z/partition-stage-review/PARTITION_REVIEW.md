# Independent review: finite partition parity and the coefficient bridge

## Scope and finding

The new source interfaces are mathematically consistent with the literal A086811 expression. No omitted multiplicity factor, unsupported global squarefree assumption, incorrect endpoint value, or hidden parity assumption was found.

Two different source stages must remain distinct:

| Stage | Exact commit | Established status at this review snapshot |
|---|---|---|
| 154-target finite-partition bundle | e58d580d4b9968762a997f25470607a1a381349c | All 22 modules and the complete 154-target axiom audit pass; the exact n=3 literal guard compiles. |
| Separate all-index coefficient-bridge candidate | fa72b48cb0952efd84735743f7e7c5915cbb94bc | Five source modules, 44 named declarations, reviewed as a candidate. They are outside the active 154-target verification manifest and have no native result in this snapshot. |

The native-checked 154-stage final integrality theorem is explicitly conditional on a coefficient identity. The later candidate supplies proof scripts intended to discharge that identity. Neither stage is recorded here as a completed native all-index result. General nonnegativity, official catalogue acceptance, and novelty are outside this review.

## Exact finite multiplicity expansion

FinitePartitionExpansion uses the part sizes 1 through n, indexed by Fin n. A vector m assigns each part a multiplicity from 0 through n. Its weighted degree is exactly the sum of part size times multiplicity; partitionVectors retains precisely the vectors of degree n.

This represents multiplicity partitions, not ordered compositions. Each choice of one monomial from each finite factor occurs once in the product expansion. No multinomial or permutation factor is missing. Multiplicities greater than n cannot contribute at degree n because every part is positive.

The coefficient proof expands the finite product of finite sums, multiplies monomials by adding their degrees and multiplying their coefficients, and retains exactly degree-n vectors. Zero multiplicities contribute factorCoeff z 0 = 1, so replacing the full product by the positive-multiplicity support is exact. The paired coefficient is the sum of symmetrizedContribution over those vectors.

The identity holds for the defined finite table at arbitrary integer values of the exponent function. Interpreting the table as powers of 1−X^j requires exponents 0, 1, or −1. The first stage correctly leaves that cyclotomic identification separate; the later bridge explicitly proves the Möbius exponent range.

## Partition-dependent prime and square factors

For each supported partition of n≥5, the established prime-avoidance theorem supplies an odd prime p≤n avoiding every supported part. The sum of supported part sizes is at most the weighted sum n because every supported multiplicity is positive. The selection may depend on the partition: the proof first establishes evenness for each fixed partition, then interchanges two finite sums. It does not require one prime to work for every partition.

Set M=n·primorial(n). On the actual divisor slice where M/d is odd, the admissible subset consists of d with p²∤d. The toggle removes p when p divides d and adjoins p otherwise. Since p divides M, this map stays among divisors of M. Removing an odd factor multiplies the quotient by p; adjoining it divides an odd quotient by p. Both operations preserve the odd-weight slice.

The restricted map is an involution without fixed points. The proof only excludes p² from the summation divisor d; it does not exclude p² from M. Higher powers in M are therefore permitted. For example, the partition 5=2+3 selects p=5, while 5² divides M=150. Its odd-weight slice is {2,6,10,30,50,150}; the admissible pairs are 2↔10 and 6↔30, and 50,150 contribute zero. This case would be excluded by an incorrect global squarefree assumption. Outside the admissible subset, p² divides d. For a supported part j avoided by p, either j∤d and its exponent is zero, or p² still divides d/j and the Möbius value is zero. A positive supported multiplicity then annihilates both products of the symmetrized contribution. Nonempty support follows from the positive weighted degree.

On the admissible subset, adjoining or removing p negates every supported Möbius exponent, including cases where other repeated prime factors make both exponents zero. Negating the exponent vector interchanges the two products, so the two contributions are equal over the integers and their sum is even. This establishes unconditional parity of the finite model on the odd-weight slice for n≥5.

## Conditional boundary and exact n=3 endpoint

EulerPartitionParity.scaledCyclotomic_is_int_of_finiteEuler_expansion requires

    ∀ d ∈ oddWeightDivisors (n * primorial n),
      cyclotomicPair n q d = finiteEulerPairCoefficient n d.

PartitionGuards retains this requirement explicitly while writing the rational catalogue formula in full. The absence of separate q-primality or q>n assumptions in this conditional theorem is consistent: the supplied coefficient identity already suffices. Its conclusion must not be reported as an unconditional odd-index or all-index theorem.

For n=3, M=18. The exact divisor table is:

| d | 1 | 2 | 3 | 6 | 9 | 18 |
|---|---:|---:|---:|---:|---:|---:|
| Cyclotomic coefficient pair | 1 | −1 | 1 | −1 | 0 | 0 |
| M/d | 18 | 9 | 6 | 3 | 2 | 1 |

For every prime q>3, reciprocal polynomial prefixes through degree three supply these coefficients; q divides none of the six divisors. Independent exact polynomial multiplication confirms all five reciprocal-prefix identities used for d>1. The weighted numerator is 18−9+6−3=12, hence the rational value is exactly 6. This is a symbolic argument for arbitrary allowed q, not sampling finitely many primes.

## Review of the subsequent true coefficient bridge

The separate candidate normalizes C₁=1−X and C_d=Φ_d otherwise. Every constant coefficient is 1, making each normalized polynomial a formal power-series unit. The ordinary divisor product becomes 1−X^d; multiplicative Möbius inversion in the group of units gives the exact divisor product with exponent μ(d/j).

SeriesPrefix proves coefficient agreement through degree n is preserved by sums and products and proves uniqueness of an inverse through that degree. SeriesEulerFactor handles the three Möbius exponents directly. For exponent −1, the finite geometric product leaves its first remainder in degree j(n+1)>n. The n=0 and j>0 boundaries are explicit.

CyclotomicPartitionBridge extends the finite divisor product to a common range, adds only exponent-zero nondivisors, and drops factors of index greater than n only after proving their coefficient prefixes are 1. It then applies the finite-factor identities. The artificial unit at j=0 is 1 and introduces no coefficient contribution.

For Φ_(dq), q>n ensures q avoids every part 1≤j≤n; q∤d yields opposite Möbius exponents. Normalization at d=1 is handled correctly: agreement with Φ₁ is invoked only for the requested degree n≥2, where both coefficients vanish, not as an equality of their whole prefixes.

AllIndexIntegrality discharges the conditional identity on the actual odd-weight slice using d>0 and q∤d derived from d|M and q>n. Its final theorem has only n≥2, q.Prime, and n<q. The exhaustive split uses the new argument for n≥5 and the existing n=2, proposed exact n=3, and verified even n=4 results. No coefficient, prime-availability, pairing, numerator-parity, or sign hypothesis remains in this candidate final signature.

The source chain is coherent. Native compilation of this chain, a literal root-qualified all-index guard, and a complete declaration/axiom audit remain required before assigning a successful native result.

## Observed native evidence and source binding

The initial c67c5fbc87b087ff08bea6bb4641153636297f2d run 46358322828 failed at the unavailable name Polynomial.coeff_monomial_apply. Its direct child d0827b0d3e59b28e98a31c5b8f4caff438c43ebf changes only that reference to Polynomial.coeff_monomial and the corresponding source hash within the verification bundle. That second run, 46358960342, compiled the three new core modules but stopped at two unevaluated equalities 3 * primorial 3 = 18 in SmallIndexThree.

The final repaired commit e58d580d4b9968762a997f25470607a1a381349c changes exactly those two closed equality proofs from norm_num to ordinary kernel decide, plus the manifest hash. All eight endpoint theorem signatures are unchanged. No statement, hypothesis, or coefficient table was weakened.

[Run 46359691452](https://github.com/tharunekam/open-math-agents/actions/runs/46359691452), job 141651820741, is bound to that repaired commit, branch research/math-fleet/w07, and a push event in tharunekam/open-math-agents. All 22 modules plus AxiomAudit exit zero, including SmallIndexThree and PartitionGuards. The adapter reports kernel_checked_helpers, exit 0, and official_checker_run = false.

I independently parsed 154 unique raw axiom reports. They match the manifest target set and verification JSON exactly, with no missing or extra declarations. Every set is contained in {propext, Classical.choice, Quot.sound}; the finite-model parity theorem, exact n=3 value, and conditional integrality theorem have exactly those three. The targets include definitions and support declarations. The five new anonymous guards are covered by successful PartitionGuards compilation, while their named source theorems are explicitly axiom-audited.

The manifest SHA256 is 23daa53a7b3fecedba4acb2cbd523ac0c2af79f2fb26f22cdfe2f561a7624ad0. Artifact 15349373381 has upload-reported ZIP SHA256 ce6642d0e161a825fd4d4dfeb994f087b006b88c0132ad5a4c3b49d963ffb713. The archive was not independently downloaded in this review; decoded report and raw audit text were preserved.

The observed runtime is Lean 4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Existing dependency imports were reused; this review does not attest an independent clean rebuild. No second local Lean run was performed.

Exact Git blobs and SHA256 values for the new stage and candidate sources accompany the JSON review. The 17 previously verified source modules are unchanged in both blob identity and manifest hash. All local source/evidence writes were read back. No source repair, repository or control write, CI rerun, target claim, or external-project refresh was performed.
