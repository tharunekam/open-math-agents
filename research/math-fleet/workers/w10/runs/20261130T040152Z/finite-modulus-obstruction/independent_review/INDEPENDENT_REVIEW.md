# Independent review of the finite-modulus Fourier obstruction

## Verdict and exact scope

**The ordinary mathematical obstruction is valid, and its numerical inequality has been independently certified by exact integer arithmetic.** The proposed positivity statement for every arbitrary finite modulus is false.

For

\[
M=100280245065=3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31
\]

and the constant-one normalized cyclotomic polynomials

\[
C_1(x)=1-x,\qquad C_d(x)=\Phi_d(x)\quad(d>1),
\]

define

\[
S_M(x)=\frac12\sum_{d\mid M}\frac{C_d(x)+C_d(x)^{-1}}d.
\]

There exists an integer degree \(n\) satisfying

\[
100280245067\le n\le200560490129,
\qquad [x^n]S_M(x)<-\frac{29}{4}<0.
\]

The proof does not identify a particular such degree. It proves existence by an exact root-of-unity estimate and a finite coefficient-mass argument. This is **not** a counterexample to the A086811 specialization \(M_n=n\operatorname{primorial}(n)\). The fixed modulus above is not substituted for that degree-dependent catalogue modulus. The result does not change the separately checked all-index integrality theorem.

This is an ordinary proof supported by exact arithmetic, not a Lean kernel result. No novelty or priority claim is made.

## Reviewed identities and sign implication

Put

\[
P_M(x)=\sum_{d\mid M}\frac{C_d(x)}d,
\qquad R_M(x)=\sum_{d\mid M}\frac1{dC_d(x)},
\qquad A_M(x)=(1-x^M)R_M(x).
\]

The standard cyclotomic factorization, with the sign at index one normalized as above, gives

\[
\prod_{d\mid M}C_d(x)=1-x^M.
\]

Every summand \((1-x^M)/(dC_d(x))\) is therefore a rational polynomial. Its degree is \(M-\deg C_d<M\), since each \(C_d\) has positive degree. Thus

\[
A_M(x)=\sum_{r=0}^{M-1}a_r x^r\in\mathbb Q[x].
\]

The formal identity \(R_M=A_M/(1-x^M)\) shows that its coefficients are periodic from the start:

\[
[x^{tM+r}]R_M(x)=a_r
\qquad(t\ge0,\ 0\le r<M).
\]

For \(M>1\), every direct polynomial \(C_d\), \(d\mid M\), has degree less than \(M\). Consequently

\[
[x^{M+r}]S_M(x)=\frac{a_r}{2}.
\]

At \(x=1\), all summands defining \(A_M\) except \(d=1\) vanish. The remaining quotient is \((1-x^M)/(1-x)\), so

\[
\sum_r a_r=A_M(1)=M.
\]

The first two coefficients are positive:

\[
a_0=\sum_{d\mid M}\frac1d>0,
\qquad
a_1=\sum_{d\mid M}\frac{\mu(d)}d
=\frac{\varphi(M)}M>0.
\]

For the latter identity, the degree-one coefficient of the defining Möbius product for \(C_d\) is \(-\mu(d)\); reciprocal inversion changes that sign. The usual finite expansion of \(\prod_{p\mid M}(1-1/p)\) gives the displayed divisor sum. No squarefreeness assumption is needed for these identities.

Now let \(\zeta=\exp(2\pi iK/M)\), where

\[
K=37327641992,\qquad\gcd(K,M)=1.
\]

This is a primitive \(M\)-th root. For \(d<M\), \(C_d(\zeta)\ne0\), so its summand in \(A_M(\zeta)\) is zero. The sole surviving summand has \(d=M\). Cancelling the simple root gives

\[
A_M(\zeta)=-\frac{\zeta^{M-1}}{C'_M(\zeta)},
\qquad |A_M(\zeta)|=\frac1{|C'_M(\zeta)|}.
\]

The independently certified inequality is

\[
\frac{26672938146}{10^{12}}
\le M|C'_M(\zeta)|
\le\frac{26672938147}{10^{12}}
<\frac1{30}.
\]

It follows that

\[
\sum_r |a_r|\ge |A_M(\zeta)|>30M.
\]

Writing \(N_-=-\sum_{a_r<0}a_r\), the sum of the coefficients yields

\[
M+2N_-=\sum_r|a_r|>30M,
\qquad N_->\frac{29M}{2}.
\]

There are at most \(M\) coefficients. If every negative coefficient were at least \(-29/2\), their total negative mass could not exceed \(29M/2\). Hence some coefficient satisfies \(a_r<-29/2\). The positivity of \(a_0,a_1\) forces \(2\le r\le M-1\). Taking \(n=M+r\) gives the claimed range and \([x^n]S_M<-29/4\).

This argument checks the normalization, the factor \(1/d\), the derivative scale, the coefficient range, and the final factor \(1/2\) explicitly.

## Independent numerical certificate

The candidate integers \(M,K\) were supplied for review. The reviewer then wrote and ran `verify_obstruction.py` **before reading the author's certificate source or factor table**. The calculation uses only Python integers, `Fraction`, factorials, and hashing; it uses no floating-point value or precomputed trigonometric table.

Differentiating the single vanishing factor \(1-x^M\) in the Möbius product gives

\[
M|C'_M(\zeta)|
=M^2\prod_{\substack{e\mid M\\e>1}}
\left(2\sin\frac{\pi r_e}{e}\right)^{\mu(e)},
\quad r_e=\min(K\bmod e,\ e-(K\bmod e)).
\]

The factorization and coprimality checks use integer arithmetic. All 1,023 nontrivial divisors are generated from the ten distinct primes. There are 511 positive Möbius exponents and 512 negative exponents. Every reduced angle lies strictly between zero and \(\pi/2\).

The independent enclosure has these steps:

1. Obtain rational bounds for \(\pi=16\arctan(1/5)-4\arctan(1/239)\) using 32 and 10 terms of their alternating series. Round outward to denominator \(10^{42}\).
2. For each reduced angle, evaluate a sine lower polynomial through index 17 at its rational lower endpoint and a sine upper polynomial through index 16 at its rational upper endpoint. These are degrees 35 and 33 respectively. The endpoints are verified to lie in the increasing sine interval \((0,\pi/2)\).
3. Round every individual rational Taylor term in the safe direction in units of \(10^{-30}\). Alternating-series bounds apply because the endpoint is below 2 and the term magnitudes decrease from the first term.
4. Multiply the 511 direct and 512 reciprocal factor intervals with reversed endpoint choices for reciprocals. The excess reciprocal factor leaves one scale factor in the numerator. Exact integer comparisons establish both \(1/40<M|C'_M(\zeta)|<1/30\) and the shorter rational enclosure above.

Machin's identity is independently justified algebraically. If \(a=\arctan(1/5)\) and \(b=\arctan(1/239)\), then \(\tan(2a)=5/12\), \(\tan(4a)=120/119\), and \(\tan(4a-b)=1\). The alternating first bounds show \(4a-b>0\), while \(4a-b<4/5<\pi/2\). Thus \(4a-b=\pi/4\). The quadrant assertion uses \(\pi/2=2\int_0^1(1+t^2)^{-1}dt>1\).

The output is `INDEPENDENT_CERTIFICATE.json`. It contains all factor intervals and the exact product identities by hash. The product integers are reconstructed from the table when the script runs; their hashes are identifiers, not substitutes for the integer inequalities.

## Verification of the saved author certificate

After the independent result succeeded, the reviewer inspected the author's source and corrected mathematical note. The author uses 192-bit dyadic rounding, 80-term arctangent sums, a 40-term sine lower sum, and a Lipschitz correction for uncertainty in the angle. The directions of every rounding and reciprocal product bound are correct.

The reviewer also wrote `check_author_certificate.py`, which **does not execute the author's code**. It recomputes all factors at higher independent precision: \(10^{70}\) for the rational \(\pi\) endpoints and \(10^{66}\) for sine values, with 52/16 arctangent terms and sine indices 31/30. Each resulting narrower interval is proved by integer comparison to lie inside the corresponding saved author interval. This passed for all 1,023 factors, as did containment of the independently computed \(\pi\) interval.

The checker then reconstructs the author's four large product integers directly from the saved table, verifies their hashes, and verifies the strict product inequalities and both final rational endpoints. Its output is `AUTHOR_CERTIFICATE_CHECK.json`.

Reviewed author identities:

| File | SHA-256 |
|---|---|
| `certify_fourier_obstruction.py` | `3f7bda53dcc30b38baff589f01e0efbb5138e25df848cbf70e3ec6c1b83b3f27` |
| `FOURIER_CERTIFICATE.json` | `cdc5c5158d3dd4b373858c477e44e1efc28853ad6b7899a30ae0fb1835c6ce29` |
| `FINITE_MODULUS_OBSTRUCTION.md` | `823dab4f2e44722781ef8f848c9752dd032f226dac8da67149548214edb30521` |

No discrepancy was found between the independently derived mathematics, the independent integer certificate, the saved author intervals, and the corrected proof. The latter's sharper range \(M+2\le n\le2M-1\) and coefficient bound \(-29/4\) are justified by the coefficient-mass argument above.

## Reproduction and limits

Run `verify_obstruction.py` to regenerate the independent certificate. Run `check_author_certificate.py --author-directory PATH_TO_AUTHOR_PACKET` to verify the author's exact saved source/data identities and all interval claims. If that argument is omitted, the checker uses a sibling directory named `a086811_finite_modulus_research`. Both scripts write only their own output JSON files.

The supplied proof and certificates concern a deliberately stronger arbitrary-modulus route. They establish an obstruction to that route, not a negative A086811 term, not a full nonnegativity solution, and not a new Lean-checked theorem. No repository, owner source, proof-verifier request, or fleet-control state was modified during this review.
