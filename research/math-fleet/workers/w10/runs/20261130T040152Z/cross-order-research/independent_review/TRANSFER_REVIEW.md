# Independent review of the complete 2-adic transfer

**Reviewer role:** Independent mathematical reviewer  
**Date:** 2026-11-30 UTC  
**Repository scope:** `tharunekam/open-math-agents`  
**Verdict:** Ordinary mathematical proof pass. Equations (1)–(12) of the reviewed note have the stated normalization, sign, and domain. No further sign inequality follows merely from these identities.

## Exact reviewed source and scope

The reviewed source is `TWO_ADIC_TRANSFER.md`, 7822 bytes, SHA-256

`da9f1869feee60abe3aa4a22857693c4e90f299932d7cbc3c6e63552f06ab624`.

It was read in full without modification. This review covers the definitions, exact prime-power substitutions, stabilization under changing the ambient modulus, all formulas for the full polynomial and generating series, the complementary partition block, and the degree-one and empty-order boundaries. It does not claim a proof of nonnegativity or a Lean verification.

The separate degree-14 obstruction was already established by the explicit seven-partition argument and a targeted independent calculation:

| Artifact | SHA-256 |
| --- | --- |
| `DEGREE14_OBSTRUCTION.md` | `2a49e9ea335c62d8b0a0b38e124d6b6a76d510f83a48f33b622365a9261f7827` |
| `verify_degree14_block.py` | `c77277794bab78a2143cf67b43b1df35eab39b33fd85164e994d9d7dcf4fe21c` |
| `DEGREE14_BLOCK.json` | `579268ca949af4f82bad569fb8fc5f8a16914b95a2cf1a50d3b033c26686c9f3` |

Those calculations were not repeated during this proof review. No degree scan was performed.

## 1. Formal setting and definitions

The use of \(\mathbb Q[t][[x]]\) is valid. Every normalized product \(C_d(x)\) has constant coefficient one, including \(C_1=1-x\), so \(\log C_d(x)\) has positive order in \(x\). Thus each fixed coefficient of

\[
H_d(x,t)=\cosh(t\log C_d(x))-1
\]

is a polynomial in \(t\): only finitely many even powers of the logarithm can contribute. Moreover \(H_d\) has zero constant and linear coefficients. The subtraction of 1 removes a possible constant-term distraction and does not change any positive-degree coefficient.

Equation (3) therefore gives well-defined finite divisor averages. For \(n\ge2\), their even-order expansion agrees with the existing normalized moment definition. The factors \(1/d\), \(1/D_n\), and \(1/D_n^{\rm odd}\) have not been lost when passing between the divisor average and partition descriptions.

The identities at \(n=1\) require no continuation of a constant-term formula: directly \(F_1(t)=A_1(t)=0\).

## 2. Exact substitutions: equations (4) and (5)

For odd \(d\), the only nonzero Möbius factors in the 2-part of \(C_{2^v d}\) occur at exponents \(v-1,v\). Their ratio is

\[
\frac{1-x^{2^v j}}{1-x^{2^{v-1}j}}=1+x^{2^{v-1}j}
\qquad(j\mid d).
\]

Since each \(j\) is odd, this is precisely the factor occurring in \(C_d(-x^{2^{v-1}})\). This proves the exact unit-series identity in (4), including \(d=1\). There is no exceptional \(\Phi_1\) sign because the note consistently uses the normalized product \(C_1=1-x\).

Formal logarithm and the even exponential series commute with substitution by \(-x^{2^{v-1}}\). Equation (5) follows with the sign on the argument exactly as stated. When extracting degree \(n\), the sign is consequently \((-1)^{n/2^{v-1}}\), provided \(2^{v-1}\mid n\).

## 3. Stabilization: equation (6)

The stronger statement for every positive divisor \(u\mid n\) is valid. Its proof has two distinct steps.

First, for an odd prime \(p\), \(p\nmid d\), and \(v\ge1\),

\[
C_{p^v d}(x)=C_{pd}(x^{p^{v-1}}).
\]

Thus \(H_{p^v d}\) is supported in degrees divisible by \(p^{v-1}\). If \(v>v_p(u)+1\), its degree-\(u\) coefficient is zero. Since \(u\mid n\), the exponent of every odd prime in \(O_n\) is at least the needed exponent in \(O_u\), so excess exponents can be removed by deleting zero contributions. The normalizer depends on prime support, not on exponents, and is unchanged at this step.

Second, for a remaining prime \(p>u\), only exponents zero and one need be considered. With \(p\nmid d\),

\[
\log C_{pd}(x)=\log C_d(x^p)-\log C_d(x)
\equiv-\log C_d(x)\pmod{x^{u+1}}.
\]

Evenness of cosh gives equal degree-\(u\) coefficients for \(H_{pd}\) and \(H_d\). Their weights are \(1/(pd)\) and \(1/d\), so adding this prime multiplies the coefficient sum by \(1+1/p\). The odd-prime normalizer acquires exactly the same factor.

After these finite steps, both the modulus and normalizer are those of \(O_u\). This proves (6); it also covers \(u=1\), where the relevant coefficients are zero. No unproved sign statement or limiting exchange is used.

## 4. The transfer coefficients: equations (1), (2), and (7)

For \(n\ge2\), write \(n=2^a m\) with \(m\) odd. The exact decompositions

\[
M_n=2^{a+1}O_n,\qquad D_n=\frac32D_n^{\rm odd}
\]

give the exponent-zero contribution \(2A_n/3\).

For the divisor exponent \(v=j+1\), the weight is \(2^{-(j+1)}\). Multiplication by the normalizing factor \(2/3\), the substitution sign, and stabilization give

\[
\frac13\,2^{-j}(-1)^{n/2^j}A_{n/2^j}(t).
\]

The exact range is \(0\le j\le v_2(n)\). Summing these terms proves (7).

For odd \(n\), the sign at \(j=0\) is negative, yielding \(F_n=A_n/3\). For even \(n=2^a m\), every sign is positive except the final \(j=a\) sign. The initial \(j=0\) contribution combines with \(2A_n/3\) to give \(A_n\), and the final contribution is \(-A_m/(3\cdot2^a)\). This is (2), including the empty intermediate sum when \(a=1\).

Subtracting half the preceding expression along the same 2-adic chain cancels all lower-scale terms and gives (1):

\[
F_{2n}(t)-\frac12F_n(t)=A_{2n}(t)-\frac13A_n(t).
\]

For the boundary \(n=1\), \(F_1=A_1=0\), while the already derived degree-two formula gives \(F_2=A_2\). In fact both equal \(t^2/2\). Therefore (1) is valid at \(n=1\), not just for \(n\ge2\).

## 5. Formal generating series: equations (8) and (9)

Because \(A(x,t)\) has zero constant coefficient, the coefficient of a fixed positive degree in

\[
\sum_{j\ge0}2^{-j}A(-x^{2^j},t)
\]

receives contributions from only finitely many \(j\). Its degree-\(n\) coefficient is exactly the sum in (7); this proves (8).

Subtracting one-half of the same expression with \(x\) replaced by \(x^2\) telescopes the \(j\ge1\) terms. The remaining term is \(A(-x,t)\), giving

\[
3F(x,t)-\frac32F(x^2,t)
=2A(x,t)+A(-x,t)-A(x^2,t).
\]

Thus (9) is correct as a formal-series identity. Its even-degree coefficients reproduce (1), and its odd-degree coefficients reproduce \(F_m=A_m/3\).

## 6. All-even and complementary blocks: equations (10)–(12)

For odd \(m\), the established orderwise dilation multiplier

\[
\frac{3-2^{r-1}}{2^r}
\]

gives (10) after summing the finite polynomial:

\[
B_{2m}(t)=3F_m(t/2)-\frac12F_m(t).
\]

For a partition of \(2m\) containing at least one odd part, the number of odd parts is positive and even. Its local moment at prime 2 is therefore

\[
\frac{1+1/2}{1+1/2}=1,
\]

and all higher prime-power contributions vanish because an odd argument is present. Consequently its full normalized mixed moment equals its odd-prime moment.

Inside the odd-prime average \(A_{2m}\), doubling parts does not change any odd-prime moment. The denominator \(z_\lambda\) is multiplied by \(2^r\); cutoff stabilization accounts for primes present in one ambient modulus but not the other. Therefore the all-even part of \(A_{2m}(t)\) is exactly \(A_m(t/2)\), and subtraction proves (11):

\[
P_{2m}(t)=A_{2m}(t)-A_m(t/2).
\]

Finally \(A_m=3F_m\) for odd \(m\). Adding the two disjoint blocks cancels the \(A_m(t/2)\) terms and gives (12):

\[
P_{2m}(t)+B_{2m}(t)=A_{2m}(t)-\frac16A_m(t)=F_{2m}(t).
\]

The empty-order convention is sufficient at \(m=1\): \(F_1=A_1=0\), there is no positive even-order all-even partition of 2, \(B_2=0\), and \(P_2=A_2=F_2\).

## 7. Consequence and limits

The identities account correctly for both the prime cutoff and the 2-adic divisor weights. They do not replace the remaining comparison by an established inequality. The separate exact example \(B_{14}(1)=-25/9216\) shows why treating the whole all-even block as a nonnegative summand would fail even after summing all even orders.

No mathematical error or missing hypothesis was found in the reviewed source. The sign of the complementary block, its ability to offset a negative all-even block, and the sign of the full average remain separate obligations. This is an ordinary proof review; no Lean check or full degree-14 average calculation was performed.
