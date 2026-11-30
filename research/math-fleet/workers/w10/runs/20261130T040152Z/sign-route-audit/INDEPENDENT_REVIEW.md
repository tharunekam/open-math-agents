# Independent review: Ramanujan moment positivity route

**Reviewer role:** Independent mathematical reviewer  
**Date:** 2026-11-30 UTC  
**Repository scope:** `tharunekam/open-math-agents`  
**Verdict:** The negative moment and negative partition contributions are correct. They disprove the proposed positivity of every individual even-length partition contribution. They do not disprove nonnegativity of the complete coefficient average. The complete example has value **1116**.

## Scope and exact inputs

This review covers the formal power series identity, its exceptional index, the stated general moment formula, and independent exact arithmetic for the example. It does not review other project proofs or claim a Lean formalization of these calculations.

The reviewed input bytes were:

| Input | SHA-256 |
| --- | --- |
| `check_moments.py` | `46ee29967b4b5593afa1c28908e510a8a2c30ee50f34ea3c57876fdaf55da1ed` |
| `EXACT_ARITHMETIC.json` | `502426a7b782a0b570c09efa4e05599772340419b9df2d1bfac92ad710b4d76a` |

Both inputs were read without modification. The input script was inspected but was not executed, since its main routine rewrites the arithmetic JSON. Independent calculations were executed separately.

## 1. The power series and Bell expansion

For a positive integer \(d\), define the unit formal power series over \(ℚ\)

\[
G_d(x)=\prod_{r\mid d}(1-x^r)^{\mu(d/r)},\qquad
c_d(k)=\sum_{r\mid\gcd(d,k)}r\mu(d/r).
\]

Formal logarithms give

\[
\log G_d(x)
=\sum_{r\mid d}\mu(d/r)\log(1-x^r)
=-\sum_{k\ge1}\frac{c_d(k)}{k}x^k.
\]

This is an identity of formal power series; it needs no analytic convergence assumption. For each coefficient, only finitely many terms contribute.

If \(q\) is prime and \(q\nmid d\), splitting the divisors of \(dq\) into \(r\) and \(qr\), with \(r\mid d\), proves

\[
G_{dq}(x)=\frac{G_d(x^q)}{G_d(x)}.
\]

Consequently, for \(n<q\),

\[
G_{dq}(x)\equiv G_d(x)^{-1}\pmod{x^{n+1}}.
\]

For \(d>1\), the usual monic cyclotomic polynomial satisfies \(\Phi_d=G_d\). The exceptional case is

\[
\Phi_1=x-1,\qquad G_1=1-x,\qquad \Phi_1-G_1=2x-2.
\]

Thus, for \(M>0\), prime \(q\nmid M\), and **\(2\le n<q\)**, every divisor \(d\mid M\), including \(d=1\), satisfies

\[
[x^n](\Phi_d+\Phi_{dq})=[x^n](G_d+G_d^{-1}).
\]

Let

\[
B_{M,n,q}=M\sum_{d\mid M}\frac{[x^n](\Phi_d+\Phi_{dq})}{2d}.
\]

Writing \(S_d=\sum_{k\ge1}c_d(k)x^k/k\), we have \(G_d+G_d^{-1}=e^{-S_d}+e^{S_d}\). If a partition of \(n\) has multiplicities \(m_k\), its contribution vanishes when its length \(\sum_k m_k\) is odd. For even length, the factor \(2\) from the two exponentials cancels the denominator \(2\) in \(B\). The resulting exact identity is

\[
B_{M,n,q}
=M\!\sum_{\substack{\sum k m_k=n\\\sum m_k\text{ even}}}
\frac{\displaystyle\sum_{d\mid M}\frac{\prod_k c_d(k)^{m_k}}d}
{\displaystyle\prod_k k^{m_k}m_k!}.
\]

There is no additional \(n!\) factor in this multiplicity form of the Bell expansion.

### Exceptional low degrees

For \(n=0\) or \(n=1\), the same displayed partition expression requires the correction

\[
M\bigl(\mathbf 1_{n=1}-\mathbf 1_{n=0}\bigr).
\]

Indeed, only \(d=1\) contributes the discrepancy \(2x-2\). The uncorrected identity must not be used in degree \(1\). As an independent finite check at \(M=2100,q=11\), the actual average has constant coefficient \(4844\), compared with normalized constant coefficient \(6944\); its degree-one coefficient is \(2100\), compared with normalized degree-one coefficient \(0\). These differences are exactly \(-M\) and \(M\).

## 2. A general negative moment

For any positive \(M\) and prime \(p\mid M\), set

\[
H_M(p)=\sum_{d\mid M}\frac{\mu(d)c_d(p)^3}{d}.
\]

Since \(c_d(1)=\mu(d)\), this is exactly the moment associated with the partition \((1,p,p,p)\). The factor \(\mu(d)\) removes every nonsquarefree divisor. Multiplicativity in \(d\) then gives an Euler product with only exponents \(0,1\). At a prime \(r\ne p\), \(c_r(p)=-1\), so the local factor is \(1+1/r\). At \(p\), \(c_p(p)=p-1\), so its local factor is \(1-(p-1)^3/p\). Therefore

\[
H_M(p)=\left(1-\frac{(p-1)^3}{p}\right)
\prod_{\substack{r\mid M\\r\text{ prime},\ r\ne p}}
\left(1+\frac1r\right).
\]

The formula is unaffected by prime powers in \(M\). Every factor outside the parentheses is positive, and the parenthesized factor is negative for every odd prime \(p\ge3\). Hence \(H_M(p)<0\) for those primes. For \(p=2\), that factor is \(1/2>0\).

Whenever the coefficient degree is \(n=1+3p\), the length-four partition \((1,p,p,p)\) has negative contribution

\[
\frac{M H_M(p)}{3!p^3}.
\]

This is a structural obstruction to ungrouped termwise positivity, not merely a rounding effect in one numerical example.

## 3. Exact example at degree 10

Take

\[
n=10,\quad M=2100=2^2\cdot3\cdot5^2\cdot7,
\quad q=11.
\]

The 36 positive divisors of \(M\) were enumerated independently. For \((1,3,3,3)\), the local factors are:

| Prime | Local factor |
| --- | ---: |
| \(2\) | \(3/2\) |
| \(3\) | \(-5/3\) |
| \(5\) | \(6/5\) |
| \(7\) | \(8/7\) |

Their product is \(-24/7\). The partition denominator is \(1!3!\,1\,3^3=162\), giving

\[
\frac{2100(-24/7)}{162}=-\frac{400}{9}.
\]

The second negative contribution is also confirmed:

| Partition | Moment | Expansion denominator | Contribution |
| --- | ---: | ---: | ---: |
| \((1,3,3,3)\) | \(-24/7\) | \(162\) | \(-400/9\) |
| \((2,2,2,4)\) | \(-32/7\) | \(192\) | \(-50\) |

There are exactly 22 even-length partitions of 10. These are the only two with negative contributions in this example. The positive contributions sum to \(10894/9\), and the negative contributions sum to \(-850/9\), so their total is

\[
\frac{10894-850}{9}=1116.
\]

Because every prime factor of \(M\) is at most \(10\), the formal-series argument makes this coefficient total independent of the chosen prime \(q>10\). The direct polynomial computation below uses \(q=11\).

## 4. Independent computation and cross-checks

The separate computation used Python exact `Fraction` arithmetic and SymPy 1.14.0. It differed from the supplied script in the following ways:

1. Divisors were enumerated directly by testing divisibility for integers from \(1\) through \(2100\).
2. Ramanujan values were computed using the prime-power formula, rather than the supplied Möbius divisor sum. For \(v=v_r(k)\),
   \[
   c_{r^a}(k)=
   \begin{cases}
   r^{a-1}(r-1),&a\le v,\\
   -r^{a-1},&a=v+1,\\
   0,&a>v+1,
   \end{cases}
   \]
   followed by multiplication over prime powers of \(d\).
3. Multiplicity dictionaries from SymPy's partition enumeration were used instead of the input script's recursive partition routine. **All 22 rows** of the input JSON matched independently in partition, moment, denominator, and contribution.
4. A separate calculation constructed the **72 full cyclotomic polynomials** \(\Phi_d\) and \(\Phi_{11d}\), for the 36 divisors \(d\mid2100\), using `sympy.cyclotomic_poly(..., polys=True)`, and extracted their degree-10 coefficients. This did not use the input script's truncated Möbius-product routine.

In that direct calculation, the coefficient pair \([x^{10}](\Phi_d+\Phi_{11d})\) was \(+1\) at

\[
d\in\{1,2,5,10,25,50,75,105,150,175,210,350,525,1050\},
\]

was \(-1\) at

\[
d\in\{3,4,6,20,28,140\},
\]

and was zero at the other 16 divisors. The associated positive weighted sum is \(2001\), and the absolute negative weighted sum is \(885\). Thus the direct coefficient average is independently \(2001-885=1116\).

All independent calculations completed successfully with exact rational values. No floating point approximations were used.

## 5. Conclusion and limitations

The stated example and general formula are mathematically valid. The even-length Bell expansion requires the \(d=1\) correction in degrees \(0\) and \(1\); its uncorrected use at degree \(10\) is valid. The supplied exact arithmetic agrees with independently recomputed moments and full polynomial coefficients.

The conclusion is precisely that **every individual even-length partition contribution need not be nonnegative**. Regrouping contributions or proving an inequality for their total remains possible. This review neither establishes nor refutes the general nonnegativity of the full average, and the example itself has a positive total. The formal-series derivation is an ordinary mathematical argument; this review and these arithmetic checks have not been verified by Lean.
