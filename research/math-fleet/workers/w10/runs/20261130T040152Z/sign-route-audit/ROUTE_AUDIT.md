# A negative Ramanujan moment blocks termwise positivity

## Result and scope

The Ramanujan/Bell expansion of the cyclotomic average does **not** have
nonnegative individual partition contributions. This is a route obstruction,
not a counterexample to A086811. At index 10 the full value is 1116,
while two individual even-length partition contributions are negative.

This ordinary mathematical argument and its independent exact-arithmetic
review are separate from the Lean-checked integrality helpers. No Lean
verification, official catalogue result, or mathematical novelty is claimed
for this note.

The current w07 sign-reduction note independently contains the same degree-10
negative moment and the same even-order formulation. This packet therefore
serves as independent corroboration and a reusable audit, not an additional
fleet discovery. The precise reconciliation is in OWNER_RECONCILIATION.json.

## Expansion and endpoint

Write
\[
R_d(k)=\sum_{r\mid\gcd(d,k)}r\mu(d/r),\qquad
G_d(x)=\prod_{r\mid d}(1-x^r)^{\mu(d/r)}.
\]
Over rational formal power series,
\[
\log G_d(x)=-\sum_{k\ge1}\frac{R_d(k)}k x^k.
\]
Adding the exponential of this series to the exponential of its negative
removes odd-length terms. A partition with multiplicities \(m_k\), total
weight \(n=\sum k m_k\), and even length \(\sum m_k\), contributes
\[
\frac{2}{\prod_k k^{m_k}m_k!}\prod_k R_d(k)^{m_k}
\]
to \([x^n](G_d+G_d^{-1})\).

For \(d>1\), \(G_d=\Phi_d\). If \(q\) is prime, \(q\nmid M\), and \(n<q\),
the low coefficients of \(\Phi_{dq}\) agree with those of \(G_d^{-1}\)
for every \(d>1\) dividing \(M\).
The divisor \(d=1\) needs a separate check: \(G_1=1-x\), whereas
\(\Phi_1=x-1\). For **\(n\ge2\)** and \(n<q\), both
\([x^n](\Phi_1+\Phi_q)\) and \([x^n](G_1+G_1^{-1})\) equal 1.
The equality fails at \(n=1\); that endpoint is excluded here.

Thus, for \(n\ge2\), the rational sum
\[
B(M,n,q)=\frac M2\sum_{d\mid M}
  \frac{[x^n]\Phi_d+[x^n]\Phi_{dq}}d
\]
is the sum, over even-length partitions of \(n\), of
\[
C_M(\lambda)=
\frac{M}{\prod_k k^{m_k}m_k!}
\sum_{d\mid M}\frac{\prod_kR_d(k)^{m_k}}d.
\]

The standard cyclotomic product and Ramanujan logarithm formulas are
discussed in Gallot, Moree and Hommersom,
[Value distribution of cyclotomic polynomial coefficients](https://arxiv.org/abs/0803.2483),
Section 2. The exceptional divisor is checked explicitly above.

## A generic negative-moment identity

Let \(M>0\) and let the odd prime \(p\) divide \(M\). Then
\[
\boxed{\;
\sum_{d\mid M}\frac{R_d(1)R_d(p)^3}{d}
=\left(1-\frac{(p-1)^3}{p}\right)
 \prod_{\substack{r\mid M\\r\ \mathrm{prime},\,r\ne p}}
 \left(1+\frac1r\right)<0.
\;}
\]

Since \(R_d(1)=\mu(d)\), nonsquarefree divisors contribute zero.
For squarefree \(d\) omitting \(p\), \(R_d(p)=\mu(d)\), so the numerator
is 1. For squarefree \(d=pe\), the divisor formula gives
\(R_d(p)=(p-1)\mu(e)\) and \(\mu(d)=-\mu(e)\).
Its numerator is therefore \(-(p-1)^3\).
Pairing the squarefree divisors \(e\) and \(pe\) leaves
\[
\left(1-\frac{(p-1)^3}{p}\right)
\sum_{\substack{e\mid M\\e\ {\rm squarefree}\\p\nmid e}}\frac1e.
\]
The finite sum factors into the displayed product. Every product factor
is positive, and \((p-1)^3>p\) for \(p\ge3\).

For every odd prime \(p\), take \(n=3p+1\) and
\(M=n\prod_{r\le n,\ r\ {\rm prime}}r\).
Then \(p\mid M\) and the even-length partition \((1,p,p,p)\) occurs.
Its denominator is the positive number \(3!p^3\), so its contribution
is negative. The obstruction therefore forms an infinite family.

## Exact example at index 10

Take \(M=10(2\cdot3\cdot5\cdot7)=2100\) and \(q=11\).
For \(\lambda=(1,3,3,3)\), the prime-local factors are

| Prime | Local moment factor |
| --- | ---: |
| 2 | \(3/2\) |
| 3 | \(-5/3\) |
| 5 | \(6/5\) |
| 7 | \(8/7\) |

Their product is \(-24/7\). The contribution is
\[
\frac{2100}{3!\,3^3}\left(-\frac{24}{7}\right)=-\frac{400}{9}.
\]
The other negative partition at this index is \((2,2,2,4)\);
its moment is \(-32/7\) and its contribution is \(-50\).

The file check_moments.py uses exact integer and rational arithmetic.
It enumerates 36 divisors and all 22 even-length partitions, then compares
the total with a separately implemented truncated cyclotomic product:
\[
\sum_{\lambda,\ {\rm even\ length}}C_{2100}(\lambda)
=B(2100,10,11)=1116.
\]
The full table is in EXACT_ARITHMETIC.json.
The independent reviewer additionally used a prime-power Ramanujan
calculation and all 72 full SymPy cyclotomic polynomials, obtaining the
same total. See INDEPENDENT_REVIEW.md for the precise review scope.

## What this rules out

A proof of total nonnegativity must control cancellation between partition
contributions or use another representation. Negative individual terms
do not imply a negative complete average. This audit neither proves nor
refutes the full sign conjecture.

Integrality remains separate: Gong's
[On a problem regarding coefficients of cyclotomic polynomials](https://doi.org/10.1016/j.jnt.2009.04.008)
proves integrality of the scaled averages. That result does not supply a
sign proof for this work.

## A separate bounded check of regrouping

The file grouped_probe.py evaluates the exact prime-local formula after
grouping all partitions of each fixed even length. It found no negative
group for indices 2 through 32. At index 10, every individual contribution
matches the independently checked full-divisor calculation above.
These results are in GROUPED_PROBE.json. They corroborate the owner's
existing bounded probe through 30; the extra two indices are not a
universal proof or a new mathematical milestone.

The generic negative-moment identity alone does not refute the grouped route.
A subsequent separate investigation has now produced an independently
reproduced negative **complete fourth-order group at index 106**. The exact
counterexample and its formula/scaling review are in the sibling
fourth-order-counterexample packet. The bounded results through 32 remain
correct, but the proposed universal fourth-order inequality is false.
