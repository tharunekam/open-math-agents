# Exact 2-adic transfer for the complete even-order polynomial

## Result

Let

\[
F_n(t)=\sum_{\substack{2\le r\le n\\r\text{ even}}}E_{r,n}t^r
\]

be the complete even-order polynomial from the existing normalized moment reduction. Define \(A_n(t)\) by the same coefficient average using only odd divisors and the odd-prime normalizer, as specified below. Then, for every \(n\ge1\),

\[
\boxed{F_{2n}(t)-\frac12F_n(t)
=A_{2n}(t)-\frac13A_n(t).}
\tag{1}
\]

For odd \(m\), \(F_m(t)=A_m(t)/3\). More explicitly, if \(n=2^a m\), \(m\) is odd and \(a\ge1\),

\[
\boxed{F_{2^a m}(t)=A_{2^a m}(t)
+\frac13\sum_{j=1}^{a-1}2^{-j}A_{2^{a-j}m}(t)
-\frac{A_m(t)}{3\cdot2^a}.}
\tag{2}
\]

These are exact polynomial identities. They combine all even orders; neither identity asserts positivity. In particular, the all-even-part block at degree \(2m\), even after summing all orders, can be negative: the explicit degree-14 example below is \(-25/9216\).

## Definitions and source lineage

Use the normalized cyclotomic product

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},
\qquad H_d(x,t)=\cosh(t\log C_d(x))-1.
\]

All identities take place in \(\mathbb Q[t][[x]]\). Every \(C_d\) has constant coefficient one, including \(C_1=1-x\), so the formal logarithm is defined. The coefficient of any positive degree in \(H_d\) is a polynomial in \(t\); its even orders agree with the existing moment definition.

For \(n\ge1\), put

\[
M_n=n\prod_{p\le n}p,\quad D_n=\prod_{p\le n}(1+1/p),
\]

\[
O_n=\operatorname{oddpart}(n)\prod_{3\le p\le n}p,
\quad D_n^{\rm odd}=\prod_{3\le p\le n}(1+1/p).
\]

The products range over primes. Define

\[
F_n(t)=\frac1{D_n}\sum_{d\mid M_n}\frac{[x^n]H_d(x,t)}d,
\qquad
A_n(t)=\frac1{D_n^{\rm odd}}\sum_{d\mid O_n}\frac{[x^n]H_d(x,t)}d.
\tag{3}
\]

Both values are zero at \(n=1\), since \(H_d\) has order at least two. For \(n\ge2\), (3) is the established polynomial \(F_n\). The coefficient normalization and moment expansion come from the public [nonnegativity reduction](https://github.com/tharunekam/open-math-agents/blob/73d94c27c5b29b2a1b3be86110e3b24dc54e4656/research/math-fleet/workers/w07/runs/20261130T035513Z/math/NONNEGATIVITY_REDUCTIONS.md). The reviewed [fourth-order counterexample](https://github.com/tharunekam/open-math-agents/blob/4b975a949271ed3f354c75fb25891e224b587d54/research/math-fleet/workers/w10/runs/20261130T040152Z/fourth-order-counterexample/COUNTEREXAMPLE.md) supplies the earlier orderwise dilation identity. These source snapshots are unchanged.

## Proof of the full transfer identity

### 1. Exact prime-power substitution

For odd \(d\) and \(v\ge1\), the Möbius product gives

\[
C_{2^vd}(x)
=\frac{C_d(x^{2^v})}{C_d(x^{2^{v-1}})}
=C_d(-x^{2^{v-1}}).
\tag{4}
\]

Indeed, only divisors with 2-adic exponent \(v-1\) or \(v\) contribute to the product. For each odd \(j\mid d\), their ratio is \((1-x^{2^vj})/(1-x^{2^{v-1}j})=1+x^{2^{v-1}j}\). This includes \(d=1\) without an exceptional sign. Formal logarithm and cosh commute with the substitution, so

\[
H_{2^vd}(x,t)=H_d(-x^{2^{v-1}},t).
\tag{5}
\]

### 2. Stabilization when the odd-prime cutoff changes

More generally, let \(u\mid n\) be positive. The degree-\(u\) normalized odd-divisor average over \(O_n\) equals the average over \(O_u\). To see this, for odd prime \(p\), \(p\nmid d\), and \(v\ge1\), the same Möbius-product argument gives

\[
C_{p^vd}(x)=C_{pd}(x^{p^{v-1}}).
\]

If \(v>v_p(u)+1\), then \(p^{v-1}\nmid u\), so the degree-\(u\) coefficient of \(H_{p^vd}\) vanishes. Thus all excess prime-power exponents in \(O_n\) can first be removed without changing the coefficient sum. For primes \(p>u\), only exponents zero and one can remain.

For each such extra prime \(p\), and any divisor \(d\) of the previous odd modulus, \(p\nmid d\) and

\[
C_{pd}(x)=\frac{C_d(x^p)}{C_d(x)}.
\]

Modulo \(x^{u+1}\), the logarithm of this ratio is \(-\log C_d(x)\), because \(p>u\). Cosh is even, hence

\[
[x^u]H_{pd}(x,t)=[x^u]H_d(x,t).
\]

Adding the prime multiplies the divisor-weight sum by \(1+1/p\); the normalizer gains exactly the same factor. Repeating this proves

\[
\frac1{D_n^{\rm odd}}\sum_{d\mid O_n}\frac{[x^u]H_d(x,t)}d=A_u(t).
\tag{6}
\]

The remaining odd-prime exponents and cutoff are exactly those in \(O_u\). No limiting argument or change of infinite sums is involved. In particular, (6) applies to every rescaling \(u=n/2^j\) needed below.

### 3. Sum the 2-adic exponents

For \(n\ge2\), write \(n=2^am\) with \(m\) odd. Then \(M_n=2^{a+1}O_n\) and \(D_n=(3/2)D_n^{\rm odd}\). Split the divisor sum in (3) by its 2-adic exponent. The exponent-zero term contributes \(2A_n(t)/3\). For exponent \(v=j+1\), (5) contributes only when \(2^j\mid n\), and its coefficient is

\[
(-1)^{n/2^j}[x^{n/2^j}]H_d(x,t).
\]

Using (6), the complete result is

\[
F_n(t)=\frac23A_n(t)
+\frac13\sum_{j=0}^{v_2(n)}2^{-j}(-1)^{n/2^j}A_{n/2^j}(t).
\tag{7}
\]

For odd \(n\), the two terms give \(A_n(t)/3\). For even \(n=2^am\), the sign is positive until the final term \(j=a\), which has negative sign. Combining the \(j=0\) term with \(2A_n/3\) proves (2). Subtracting one-half of the formula at the preceding degree on the same 2-adic chain proves (1). At degree one both polynomials vanish, so all displayed identities extend to \(n=1\). ∎

An equivalent formal-series form, with \(F(x,t)=\sum_{n\ge1}F_n(t)x^n\) and \(A(x,t)=\sum_{n\ge1}A_n(t)x^n\), is

\[
F(x,t)=\frac23A(x,t)
+\frac13\sum_{j\ge0}2^{-j}A(-x^{2^j},t).
\tag{8}
\]

Each positive-degree coefficient uses finitely many terms. Consequently

\[
3F(x,t)-\frac32F(x^2,t)
=2A(x,t)+A(-x,t)-A(x^2,t).
\tag{9}
\]

## Isolate the all-even block across all orders

Let \(m>0\) be odd. The previously proved dilation factor for order \(r\) is \((3-2^{r-1})/2^r\). Summing the finite even-order polynomial gives the exact all-even-part block

\[
B_{2m}(t)=3F_m(t/2)-\frac12F_m(t).
\tag{10}
\]

The complementary block, consisting of partitions with at least one odd part, is

\[
P_{2m}(t)=A_{2m}(t)-A_m(t/2).
\tag{11}
\]

To prove (11), a non-all-even partition of the even integer \(2m\) has a positive even number of odd parts. Its local normalized moment at 2 is one, so its full moment equals its odd-prime moment. Within \(A_{2m}\), doubling all parts preserves every odd-prime moment and multiplies the partition denominator by \(2^r\). Thus the all-even part of \(A_{2m}(t)\) is \(A_m(t/2)\). Removing it proves (11).

The complete decomposition is therefore

\[
\boxed{F_{2m}(t)=P_{2m}(t)+B_{2m}(t)
=A_{2m}(t)-\frac16A_m(t).}
\tag{12}
\]

## A complete cross-order block is still negative

The seven elementary partition contributions at degree seven give

\[
F_7(t)=\frac{19}{720}t^2+\frac1{36}t^4+\frac1{720}t^6.
\]

Hence \(F_7(1)=1/18\), \(F_7(1/2)=77/9216\), and (10) yields

\[
\boxed{B_{14}(1)=3F_7(1/2)-\frac12F_7(1)
=-\frac{25}{9216}<0.}
\tag{13}
\]

The separate `independent_review/DEGREE14_OBSTRUCTION.md` gives all seven contributions and the direct prime-local verification. This is the all-even-part block after **all even orders have already been summed**. Its negativity is not the sign of \(F_{14}(1)\).

## Remaining sign obligation

The identities account exactly for the 2-adic weights and cross-order cancellation. They do not prove the complete average nonnegative. At odd degrees the sign question is that of \(A_m(1)\). At even degrees, (1) compares the two full odd-divisor averages, and (12) requires the complementary block to offset any negative all-even block. At degree 14 that offset must be at least \(25/9216\).

Thus simply grouping all orders within the all-even 2-adic block does not yield nonnegative blocks. The cross-order comparison remains a genuine inequality to prove. No broad numerical scan, integrality formalization, full sign solution, or Lean verification is claimed here.
