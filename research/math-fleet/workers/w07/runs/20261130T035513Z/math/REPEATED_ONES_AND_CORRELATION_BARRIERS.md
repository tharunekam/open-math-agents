# Repeated-one partitions and two precise positivity barriers

Research date: 2026-11-30 UTC. This is a separate continuation of the frozen `NONNEGATIVITY_REDUCTIONS.md`; that note is unchanged. These calculations do not prove or refute the full A086811 sign conjecture, and no Lean verification is claimed. All source material is public; no novelty claim is made.

## 1. Exact grouping of all binomial partitions with at least two ones

Retain the exact target and notation of the frozen note:

\[
M=n\prod_{p\le n}p,\qquad D_n=\prod_{p\le n}(1+1/p),\qquad
e_n=\frac1{2D_n}\sum_{d\mid M}\frac{[X^n](C_d+C_d^{-1})}{d}.
\]

This section concerns the **binomial partitions** used in the integrality argument, not partitions coming from logarithmic moments.

Take a finite prime set \(\mathcal P\) containing all primes at most \(n\), and let \(P\) be their product. Choose a random squarefree divisor \(D\mid P\) by including each \(p\in\mathcal P\) independently with probability \(1/(p+1)\). Thus

\[
\mathbb P(D=d)=\frac{1/d}{\prod_{p\in\mathcal P}(1+1/p)}.
\]

Define

\[
F_d(X)=\prod_{j\mid d}(1-X^j)^{-\mu(j)},\qquad
A_{\mathcal P}(X)=\mathbb E[F_D(X)]. \tag{1}
\]

Since \(d\) is squarefree, \(\mu(d/j)=\mu(d)\mu(j)\), and hence \(F_d=C_d^{-\mu(d)}\), including \(F_1=(1-X)^{-1}\).

**Exact reduction.** The combined contribution to \(e_n\) from all binomial partitions with at least two occurrences of 1 is

\[
R_n=\frac12[X^{n-2}]A_{\mathcal P}(X). \tag{2}
\]

To verify this, a nonzero coefficient with repeated ones requires \(\mu(d)\ne0\), so only squarefree \(d\) contribute. Exactly one of \(C_d,C_d^{-1}\) has exponent \(-1\) at the factor \(1-X\). That choice is \(F_d\). Restricting its \((1-X)^{-1}\) factor to terms of degree at least 2 replaces that factor by \(X^2/(1-X)\), multiplying the whole series by \(X^2\). The other choice contributes zero. The divisor weights in the target then give (2).

Additional primes exceeding the coefficient degree have no effect. Indeed, for \(p\nmid d\),

\[
F_{dp}(X)=\frac{F_d(X)}{F_d(X^p)}\equiv F_d(X)\pmod{X^p}.
\]

Therefore (2) is independent of the chosen finite prime set once it contains the necessary small primes.

For a fixed squarefree \(d\), parts with \(\mu(j)=-1\) occur at most once and carry a negative sign; parts with \(\mu(j)=1\) may repeat and have positive sign. This description includes composite parts and gives a larger group than the distinct-prime group proved positive in the frozen note.

## 2. What averaging the logarithm does prove

Write \(r_d(k)\) for the Ramanujan sum. For squarefree \(d\),

\[
\frac{XF_d'(X)}{F_d(X)}
=\sum_{k\ge1} f_k(d)X^k,
\qquad f_k(d)=\mu(d)r_d(k)
=\prod_{p\mid(d,k)}(1-p). \tag{3}
\]

Independence of prime membership gives

\[
\mathbb E[f_k(D)]=\prod_{\substack{p\mid k\\p\in\mathcal P}}\frac1{p+1}>0. \tag{4}
\]

Thus every coefficient of the logarithmic derivative of \(\exp(\mathbb E[\log F_D])\) is positive. The group in (2), however, is \(\mathbb E[F_D]\); the expectation does not commute with the exponential.

More explicitly, for positive integers \(k_1,\ldots,k_r\), put \(t_p=\#\{i:p\mid k_i\}\). Then

\[
\mathbb E\left[\prod_i f_{k_i}(D)\right]
=\prod_{p\in\mathcal P}\frac{p+(1-p)^{t_p}}{p+1}. \tag{5}
\]

The factor for \(p=3,t_p=3\) is \(-5/4\). Hence coefficient positivity of the expectation cannot be obtained by treating every mixed logarithmic term as positive.

The exact coefficient recurrence is

\[
m[X^m]A_{\mathcal P}
=\sum_{k=1}^m\mathbb E\!\left[f_k(D)[X^{m-k}]F_D\right]. \tag{6}
\]

Replacing each expectation on the right by a product of expectations would be invalid. The missing control is precisely on these correlated quantities.

## 3. Even the logarithmic derivative of a finite-prime mixture can be negative

The two-prime set \(\mathcal P=\{2,3\}\) already supplies a counterexample to the proposed assertion that every finite-prime mixture has a coefficientwise positive logarithmic derivative.

Its four divisor probabilities are \(1/2,1/4,1/6,1/12\), so

\[
A_{\{2,3\}}(X)=
\frac1{2(1-X)}+\frac{1+X}{4}
+\frac{1+X+X^2}{6}
+\frac1{12(1-X+X^2)}. \tag{7}
\]

In particular, the fixed-divisor factor \(F_6=1/\Phi_6\) has expansion

\[
1+X-X^3-X^4+X^6+X^7-\cdots;
\]

individual fixed-divisor positivity fails even with two primes.

Nevertheless every coefficient of (7) is strictly positive. Its initial coefficients are \(1,1,2/3\); for \(m\ge3\), its coefficient is

\[
a_m=\frac12+\frac{u_m}{12},\qquad
(u_0,u_1,u_2,u_3,u_4,u_5)=(1,1,0,-1,-1,0),
\quad u_{m+6}=u_m.
\]

The closed rational expression is

\[
A_{\{2,3\}}(X)=
\frac{12-12X+8X^2+X^3-X^4-2X^5}
{12(1-X)(1-X+X^2)}.
\]

Put \(XA'/A=\sum_{m\ge1}h_mX^m\). The exact recurrence

\[
h_m=ma_m-\sum_{j=1}^{m-1}h_j a_{m-j}
\]

gives the explicit negative value

\[
\boxed{h_{21}=-\frac{321589}{3981312}<0.} \tag{8}
\]

By contrast, the coefficient of \(\mathbb E[XF_D'/F_D]\) at degree 21 is \(1/4>0\), and \(a_{21}=5/12>0\). Thus this example separates three assertions that must not be conflated: positivity of the mean logarithm, positivity of the logarithm of the mean, and positivity of the mean itself.

`repeated_ones_log_probe.py` preserves the exact recurrence and independently checks (8) by rational division of the closed logarithmic derivative. The structural degrees \(3,9,15\) were checked first, followed by 21; this is a targeted counterexample calculation, not an expanding search of the original conjecture.

**Scope:** (8) rules out a proof that preserves nonnegative logarithmic-derivative coefficients through every finite-prime stage. It does not refute positivity of \(A_{\mathcal P}\), the mixture containing all small primes, the group \(R_n\), or the original \(e_n\).

## 4. A negative correlation after squaring the logarithms

A second potential route was to establish entrywise positive correlations of squared logarithms and then use convolution to prove the fourth-order inequality. This also fails exactly, inside the original full divisor model.

For the target degree \(n=10\), set

\[
g_d(X)=-\log C_d(X)=\sum_{j\ge1}\frac{r_d(j)}jX^j,
\qquad B_{d,k}=[X^k]g_d(X)^2.
\]

Then

\[
B_{d,4}=\frac23r_d(1)r_d(3)+\frac14r_d(2)^2,
\]

\[
B_{d,6}=\frac25r_d(1)r_d(5)
+\frac14r_d(2)r_d(4)+\frac19r_d(3)^2.
\]

Use the exact local formula for \(J_4\) from the frozen note, with \(M_{10}=10\cdot2\cdot3\cdot5\cdot7\). The required values are

| Arguments of \(J_4\) | Exact value |
|---|---:|
| \((1,1,3,5)\) | \(1/24\) |
| \((1,2,3,4)\) | \(1/4\) |
| \((1,3,3,3)\) | \(-5/4\) |
| \((1,2,2,5)\) | \(1/6\) |
| \((2,2,2,4)\) | \(-5/3\) |
| \((2,2,3,3)\) | \(7/4\) |

Multiplying the six terms from the displayed formulas gives

\[
\begin{aligned}
\frac1{D_{10}}\sum_{d\mid M_{10}}\frac{B_{d,4}B_{d,6}}d
&=\frac1{90}+\frac1{24}-\frac5{54}
+\frac1{60}-\frac5{48}+\frac7{144}\\
&=\boxed{-\frac{17}{216}<0.}
\end{aligned} \tag{9}
\]

The matrix of these correlations is a Gram matrix and is positive semidefinite. Equation (9) shows that its entries need not be nonnegative. Positive semidefiniteness alone therefore does not give the sign of the sum along the anti-diagonal \(k+\ell=n\) needed for \(E_{4,n}\).

## 5. The bounded fourth-order challenge and the remaining statement

The separate `fourth_order_probe.py` was fixed before execution at

\[
n\in\{31,37,49,60,64,81,90,94,113,120,125,210,214\}.
\]

These cases include primes, prime powers, products of small primes, and degrees allowing the negative partitions \((1,p,p,p)\) or \((2,p,p,p)\). The program enumerates only partitions of four positive parts and independently checks their counts using \(X^4/\prod_{j=1}^4(1-X^j)\).

One run completed 190,656 partitions over all 13 cases. Every whole \(E_{4,n}\) was positive; 18,208 individual terms at \(n=214\) were negative. This is finite evidence for the proposed inequality and establishes no universal bound. The range was not extended.

The unresolved mechanisms are now precise:

- For the moment route, prove \(E_{4,n}\ge0\) despite (9), and then address higher even orders or control their total negative part. Neither individual terms nor correlations of squared logarithms have the needed entrywise sign.
- For the repeated-ones route, prove the coefficient signs of the full mixture in (1) without relying on false finite-stage logarithmic-derivative positivity, and then control the complementary binomial partitions. Those complementary contributions can already be negative at \(n=5\), as the frozen note shows.

## Public-source context

The normalized cyclotomic formulas and Ramanujan starting identities are from Gallot–Moree–Hommersom, *Value distribution of cyclotomic polynomial coefficients*: <https://arxiv.org/pdf/0803.2483> (2008 version, especially the normalized definition and Lemma 3). That version's Section 9, page 25, separately lists sign questions for squarefree-restricted and Möbius-weighted averages (P3 and P4), as well as the full mean (P5). These are related sign questions, not proofs of the group considered here. The old integrality question P6 in that version was later resolved by Gong; it is not being claimed open here.

The expectation reduction, exact finite-prime obstruction (8), and squared-log correlation obstruction (9) were derived in this continuation. No external repository or private source was used.
