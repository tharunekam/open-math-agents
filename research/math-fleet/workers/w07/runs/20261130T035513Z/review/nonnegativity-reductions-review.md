# Independent review of the nonnegativity reductions

**Verdict:** the exact reductions and both partial positivity results pass ordinary mathematical review. The full sign conjecture remains unresolved, and the note has no Lean verification.

Source: `math/NONNEGATIVITY_REDUCTIONS.md`, SHA256 `89387d1401d5552ac591641dd754c1b6cc1af61bf3ad57157660f14189b83ee4`. The JSON review records the precise checks, all source identities, and the limits of the finite evidence.

## Exact normalization and moment factors

For n>=2 and prime q>n, M*D_n=n*Q_n, so e_n=b(n,q)/(n*Q_n). The normalized C_1=1-X handles the exceptional first cyclotomic polynomial at these degrees. Formal logarithms and the even exponential expansion give exactly e_n=sum E_(r,n) over even orders2..n. The composition-to-partition denominator is z_lambda.

The author corrected one quantifier: v_p(M)=v_p(n)+1 holds for p<=n. Primes above n are added as unit factors. The local moment formula then follows from the complete nonzero Ramanujan support through exponent min_i v_p(k_i)+1.

## Proved partial positivity

At order2, every local kernel is strictly positive: 1/(p+1) for unequal valuations, and (p^(a+1)+1)/(p+1) for equal valuations. Thus E_(2,n)>0, with the stated harmonic lower bound. It is a bound for this component alone.

The binomial partitions with at least two ones and distinct prime other parts also have a strictly positive aggregate at every degree n>=2. Their generating series is X^2/[2(1-X)] times product_p(1-X^p/(p+1)). Its normalized logarithmic derivative has strictly positive coefficients because p/(p+1)^(m/p)<p/m and the distinct prime divisors of m have sum<=m. The coefficient recurrence proves positivity at every degree. This ordinary proof does not depend on finite sampling.

## The remaining sign gap

Individual mixed logarithmic moments can be negative: the degree10 partition(1,3,3,3) contributes-5/648. Entire binomial partition blocks can also be negative: (p,1^(n-p)) contributes-1/[2(p+1)] for prime p<=n-2. At n5,p3 this is-45 in b. These are different partition expansions.

The complement of the proved positive group can have negative total. At n5, the group is5/24, the full e5 is1/8, and the complement is-1/12. Dropping it is invalid. The remaining theorem needs a cancellation bound for the higher even moments or for the complementary binomial partitions.

## Finite evidence and the failed root shortcut

The stored n2..30 probe contains225 nonnegative even-order groups. Its exact arithmetic formulation and partition enumeration logic were reviewed; the enumeration was not rerun. The additional order4 challenge covers only13 named cases and190656 partitions. Its hashes and recorded counts were checked, but that additional source and enumeration were not independently reviewed here. Neither sample proves a universal inequality.

The degree10 real-root shortcut is false. Scaling its quartic by3628800 gives coefficients1,690,45633,147860,508896. An independent exact discriminant calculation gives-35001573893171399171289600. Hence it has exactly two real roots, both negative since all coefficients are positive, and one nonreal conjugate pair. This refutes that proposed mechanism without refuting coefficient positivity.

No source proof was edited by this reviewer, and no remote mutation was made.

