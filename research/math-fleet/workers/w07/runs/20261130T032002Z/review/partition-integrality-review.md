# Independent review: uniform partition proof of A086811 integrality

**Verdict: pass in ordinary mathematics.** The frozen argument proves integrality of the exact repository quantity for every $n\ge2$ and every prime $q>n$. Its prime-distribution dependency is Bertrand's postulate; the stronger two-prime lemma used by the earlier odd-index proof is unnecessary for this route.

**No Lean verification is asserted. Nonnegativity is still unproved, so the full catalogue conjunction remains incomplete.**

The reviewer did not author or edit the proof. This file records an independent check of its logic, boundary cases, and exact source identity.

## Frozen source

- Author: /root/cyclotomic_integrality.
- Reviewer: /root/github_status.
- Source: ../odd/PARTITION_INTEGRALITY.md.
- Size: 10,419 bytes.
- SHA-256: 87b627a0749727f90537748f1a83126bd7c6d8a8fa0a35c18d614c5a5ce73b7a.
- Computed Git blob identity: bb0765e1eab5f6ee87ab39305914df3ee9cd5055.

The byte count and both hashes were computed independently after the author announced the source was frozen.

The exact target is [statements/oeis-a086811.lean](https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/statements/oeis-a086811.lean), statement blob 31c3f3fbfa261b0c95488b7a0810278c0473b284. The result reviewed here supplies its integrality assertion, and also independence from the permitted choice of $q$. It does not supply its nonnegativity assertion.

## 1. Normalization and the exact numerator

The index-one convention is correct and necessary. With

$$
C_d(X)=\prod_{j\mid d}(1-X^j)^{\mu(d/j)},
$$

one has $C_1=1-X$ and $C_d=\Phi_d$ for $d>1$. Every $C_d$ has constant coefficient one.

For $d\mid M=n\,\operatorname{primorial}(n)$, no prime factor of $d$ exceeds $n$. Thus $q>n$ is coprime to $d$, and

$$
C_{dq}(X)=C_d(X^q)/C_d(X)
\equiv C_d(X)^{-1}\pmod{X^{n+1}}.
$$

At $d=1$, this is the valid identity $(1-X)\Phi_q=1-X^q$. For $n\ge2$, both $C_1$ and $\Phi_1=X-1$ have zero coefficient at degree $n$. The source therefore obtains the correct equality

$$
A_d=[X^n](C_d+C_d^{-1})
$$

for every positive divisor, including one. No erroneous inverse-series sign is introduced.

Every $A_d$ is an integer and every $M/d$ is an integer. The numerator

$$
N=2b=\sum_{d\mid M}(M/d)A_d
$$

is integral. Restricting to the divisors with odd weight is correctly expressed as a congruence modulo two. It is not asserted as equality over the integers.

## 2. The odd-prime-sum lemma uses only Bertrand

The final source uses strong induction, which checks as follows.

For $n=5,6,7,8,9$, the sums of odd primes at most $n$ are $8,8,15,15,15$, respectively. For $n\ge10$, Bertrand supplies a prime $p$ with $n/2<p\le n$. Such a prime is at least seven. Therefore $p-1\ge6$ and $p-1<n$, so the induction hypothesis applies at $p-1$.

Since the prime sum is integer-valued,

$$
S(p-1)>p-1\quad\Longrightarrow\quad S(p-1)\ge p.
$$

Adding the prime $p$ gives $S(n)\ge2p>n$. The source's conversion from the usual integer form of Bertrand to the half-interval form is valid for both parities of $n$.

There is no unproved strengthened prime-gap assertion hidden in this step.

## 3. The avoiding-prime argument is valid

For a partition with positive support $J$, let $g=\gcd J$ and $L=\operatorname{lcm}J$. The relations

$$
g\mid n,\qquad L/g=\operatorname{lcm}_{j\in J}(j/g),
\qquad \sum_{j\in J}m_j(j/g)=n/g
$$

are all valid. The support is nonempty because the partitioned number is positive.

The bound used for a positive integer $t$ is also correct: the sum of its distinct odd prime divisors is at most $t$. Their product divides $t$, and their product is at least their sum. The latter is immediate for zero or one prime and follows inductively from $ab\ge a+b$ for integers $a,b\ge3$.

If every odd prime at most $n$ divided $L/g$, each would divide at least one normalized support element $j/g$. Covering those primes by the normalized support therefore gives

$$
S(n)\le\sum_{j\in J}\sum_{\substack{p\mid j/g\\p\text{ odd prime}}}p
\le\sum_{j\in J}j/g
\le\sum_{j\in J}m_jj/g
=n/g\le n.
$$

This contradicts the prime-sum lemma. Hence an odd prime $p\le n$ avoiding $L/g$ exists for every partition when $n\ge5$.

The selected prime depends on the partition, not on the divisor subsequently paired. This is the correct arrangement for a single involution on the divisor set.

## 4. The coefficient expansion and admissible domain are exact

The generalized-binomial convention is used correctly:

$$
B(z,m)=(-1)^m\binom zm=[X^m](1-X)^z.
$$

Only $z=-1,0,1$ occurs. For positive $m$, the source gives the correct values: $B(-1,m)=1$, $B(0,m)=0$, and $B(1,m)$ equals $-1$ at $m=1$ and zero afterwards. At $m=0$, all three values are one.

For each divisor $d$, multiplying the finitely many relevant series with indices $j\le n$ gives the coefficient sum over all multiplicity vectors satisfying $\sum jm_j=n$. Factors with $j>n$ cannot affect degree $n$, even when inverted. Replacing $C_d$ by its inverse negates all its exponents, so the two products defining $F_d$ are exactly the required symmetrization. No sign or multiplicity factor is missing.

If a support index $j$ fails to divide $d$, or if $d/j$ is not squarefree, its exponent is zero. Since $m_j>0$ on the support, both products vanish. This justifies restricting to the admissible divisor set.

The source correctly treats admissibility as a domain restriction. It does not claim that every admissible contribution is nonzero; cancellations or zero binomial values can still occur there.

## 5. The divisor toggle preserves every required condition

Let $a=v_p(g)$. Because $p\nmid L/g$, the minimum and maximum $p$-valuations of support elements agree:

$$
v_p(j)=v_p(g)=v_p(L)=a\qquad(j\in J).
$$

For an admissible divisor, the squarefreeness of every quotient $d/j$ forces $v_p(d)$ to be either $a$ or $a+1$.

The source toggles these two exponents by multiplying or dividing $d$ by $p$. Each preservation claim is valid:

| Required property | Why it is preserved |
|---|---|
| Divides $M$ | Since $g\mid n$ and $p\le n$, $v_p(M)=v_p(n)+1\ge a+1$; other prime exponents do not change. |
| Every support $j$ divides the new divisor | Each support index has exponent exactly $a$, and the new exponent is at least $a$. |
| Every quotient remains squarefree | Only its $p$-exponent changes, between zero and one. |
| The weight $M/d$ remains odd | The toggled prime $p$ is odd. |
| Applying the map twice gives the original divisor | The two exponent cases interchange. |
| There is no fixed point | A positive integer cannot equal its multiple or quotient by a prime greater than one. |

The capacity bound in the first row is especially important. Merely knowing $p\le n$ would not suffice without using the common support exponent and $g\mid n$.

For every support $j$, the operation inserts or removes exactly one coprime factor $p$ in $d/j$. Möbius multiplicativity therefore gives

$$
\nu_{T(d)}(j)=-\nu_d(j)
$$

simultaneously for all support indices. This swaps the two products defining $F_d$ and proves

$$
F_{T(d)}=F_d
$$

as an equality of integers, not merely a congruence.

Thus each two-element orbit contributes an even integer. Non-admissible terms are already zero. Exchanging the finite partition and divisor sums is legitimate, and establishes evenness of $N$.

## 6. The small cases are correct for every allowed q

The previously established inverse-series identity removes dependence on $q$ before the small computations. The source's tables are therefore universal over primes $q>n$, rather than checks at one selected prime.

| $n$ | Divisors in order | Coefficient-pair values | Weighted numerator $N$ | $b$ |
|---:|---|---|---:|---:|
| 2 | 1, 2, 4 | 1, 1, 0 | 6 | 3 |
| 3 | 1, 2, 3, 6, 9, 18 | 1, −1, 1, −1, 0, 0 | 12 | 6 |
| 4 | 1, 2, 3, 4, 6, 8, 12, 24 | 1, 1, −1, 1, −1, 0, 1, 0 | 32 | 16 |

The reviewer independently checked these coefficient values and weighted sums. In particular, the $n=4$ numerator is $24+12-8+6-4+2=32$.

## Result and limits

No mathematical defect was found in the frozen proof, and no proof change is required.

The argument proves ordinary all-index integrality with a weaker prime-distribution input than the separately reviewed two-prime route. The earlier reviews remain valid. The new route trades that prime input for a finite partition expansion and a partition-dependent divisor involution, which may be a different formalization workload.

The ordinary result is presented by the author as known mathematics; this review makes no originality claim and does not compare the proof with Gong's original argument.

The sign condition is untouched. Equal paired contributions can be negative; the argument establishes parity, not positivity. At $n=3,q=5,d=2$, the integer numerator contribution is $-9$ even though the total is $12$. No catalogue completion follows from this integrality result alone.

No Lean compiler, exact-statement guard, axiom report, official checker, or new finite auditor was run by this reviewer. Formalization still needs the normalized cyclotomic identity, the exact rational/integer bridge, the coefficient expansion over finite partitions, the prime-sum and covering lemmas, the valuation-preserving divisor involution, the Möbius sign flip, and the small cases. The source identity and the review JSON were checked mechanically; the mathematical verdict is an ordinary independent review.

Result ledger: one additional ordinary-mathematical review; zero new Lean checks, catalogue obligations closed, submissions, or acceptances.
