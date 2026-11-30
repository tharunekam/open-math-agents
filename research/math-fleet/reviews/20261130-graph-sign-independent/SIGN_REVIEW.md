# Independent review: A086811 needs cancellation across radical lifts

Date: 2026-11-30 UTC.

## Result and scope

The exact A086811 mean admits a finite decomposition indexed by the squarefree radical of each divisor. This is a correct algebraic reorganization, but its summands are not separately nonnegative. The first explicit counterexample supplied here is at degree 6: the lift indexed by 2 is exactly −1/12. The complete normalized mean is still positive, namely 7/24, and the literal catalogue value is 126.

Consequently, a proof of the catalogue's nonnegativity conjunct cannot establish the sign by declaring each radical-lift group nonnegative. It must control cancellation between those groups, or use a different argument. This review does not refute the catalogue conjecture, prove general nonnegativity, or claim a new accepted result. No Lean compilation was performed.

The review is complementary work. Its derivation and checks made no shared worker or registry changes. The evidence is preserved in an isolated review proposal; no exact-target claim or catalogue submission is made.

## 1. Exact catalogue target and normalization

The target is [statements/oeis-a086811.lean](https://github.com/tharunekam/open-math-agents/blob/8f25765fb90e6a449159638d3082a1cd62b03583/statements/oeis-a086811.lean), Git blob 31c3f3fbfa261b0c95488b7a0810278c0473b284. It asks, for every natural n and q with n ≥ 2, q prime, and q > n, that b(n,q) be an integer and that b(n,q) ≥ 0.

The definitions used in this review are

\[
P_n=\prod_{\substack{p\le n\\p\ {\rm prime}}}p,\qquad
Q_n=\prod_{\substack{p\le n\\p\ {\rm prime}}}(p+1),\qquad
D_n=\frac{Q_n}{P_n}=\prod_{p\le n}(1+1/p),\qquad
M_n=nP_n.
\]

Writing \(a_d(n)=[X^n]\Phi_d(X)\), the literal rational quantity is

\[
b(n,q)=M_n\sum_{d\mid M_n}\frac{a_d(n)+a_{dq}(n)}{2d}.
\]

Define the normalized cyclotomic polynomial

\[
C_d(X)=\prod_{j\mid d}(1-X^j)^{\mu(d/j)}.
\]

For d > 1 it is the usual cyclotomic polynomial \(\Phi_d(X)\). The endpoint is \(C_1(X)=1-X=-\Phi_1(X)\). Every \(C_d\) has constant coefficient 1, so its reciprocal is unambiguously defined in the formal power-series ring \(\mathbb Q[[X]]\).

Because d divides \(M_n\), all prime divisors of d are at most n. Hence the allowed q does not divide d. The normalized cyclotomic identity gives

\[
C_{dq}(X)=\frac{C_d(X^q)}{C_d(X)}.
\]

As q > n, its numerator is 1 modulo \(X^{n+1}\). Therefore

\[
[X^n]C_{dq}=[X^n]C_d^{-1}.
\]

The replacement of \(\Phi_d\) by \(C_d\) does not change its degree-n coefficient when n ≥ 2: their only difference is at d = 1 and at degrees 0 and 1. Also dq > 1, so \(C_{dq}=\Phi_{dq}\). It follows exactly that

\[
e_n:=\frac{b(n,q)}{nQ_n}
 =\frac1{2D_n}\sum_{d\mid M_n}\frac{[X^n](C_d+C_d^{-1})}{d}.
\tag{1}
\]

This establishes q-independence within the review's formula, and all factors removed in the normalization are strictly positive. The remaining catalogue sign question is precisely \(e_n\ge0\).

## 2. The radical-lift identity

For a positive integer d, write

\[
s=\operatorname{rad}(d),\qquad t=d/s.
\]

Then

\[
C_d(X)=C_s(X^t).
\tag{2}
\]

Indeed, the only nonzero exponents in the defining Möbius product are obtained by writing \(j=d/u\) with u a squarefree divisor of s. Thus

\[
C_d(X)=\prod_{u\mid s}(1-X^{d/u})^{\mu(u)}
      =\prod_{u\mid s}(1-(X^t)^{s/u})^{\mu(u)}
      =C_s(X^t).
\]

This proof includes d = 1. Substitution also commutes with formal inversion because the constant coefficient is 1.

There is an exact bijection

\[
\{d:d\mid M_n\}
\longleftrightarrow
\{(t,s):t\mid n,\ s\mid P_n,\ \operatorname{rad}(t)\mid s\},
\qquad d=ts.
\tag{3}
\]

To verify it, at each prime p write the exponent of p in d as \(\alpha\). Since \(d\mid nP_n\), it satisfies \(0\le\alpha\le v_p(n)+1\). Its exponent in t is \(\max(\alpha-1,0)\), so t divides n. The radical s divides \(P_n\), and it includes every prime divisor of t. Conversely, if t and s satisfy the right side of (3), the exponent of p in ts is either zero or \(v_p(t)+1\le v_p(n)+1\), and its radical is exactly s. These constructions are inverse.

Put

\[
f_s(k)=[X^k](C_s+C_s^{-1}).
\]

Substituting (2) and (3) into (1), and using t | n, gives the exact identity

\[
e_n=\sum_{t\mid n}L_{t,n},\qquad
L_{t,n}:=\frac1{2D_nt}
 \sum_{\substack{s\mid P_n\\\operatorname{rad}(t)\mid s}}
 \frac{f_s(n/t)}s .
\tag{4}
\]

The condition \(\operatorname{rad}(t)\mid s\) is essential. Removing it would change both the divisor bijection and the mean. Equation (4) is an identity, not a sign estimate.

## 3. Exact negative group at n = 6

At n = 6,

\[
P_6=30,\quad Q_6=72,\quad D_6=12/5,\quad M_6=180.
\]

For t = 2, the permitted squarefree s are 2, 6, 10, and 30. All four relevant coefficients are −1:

| s | \(f_s(3)\) |
|---|---:|
| 2 | −1 |
| 6 | −1 |
| 10 | −1 |
| 30 | −1 |

Here is a short structural verification of those values. Write s = 2r with r in {1,3,5,15}. For r > 1 odd, \(C_{2r}(X)=C_r(-X)\), so \(f_{2r}(3)=-f_r(3)\). For r = 1, \(C_2(X)=1+X\), and its inverse has degree-3 coefficient −1, which gives the same conclusion directly.

The four odd-radical values are \(f_1(3)=f_3(3)=f_5(3)=f_{15}(3)=1\). For r = 1, 3, and 5 this follows immediately from \(C_1=1-X\), \(C_3=1+X+X^2\), and \(C_5=1+X+X^2+X^3+X^4\). For r = 15, the Möbius product gives

\[
C_{15}(X)\equiv \frac{1-X}{1-X^3}\pmod{X^4},
\qquad
C_{15}(X)^{-1}\equiv \frac{1-X^3}{1-X}\pmod{X^4}.
\]

Their degree-3 coefficients are respectively 1 and 0.

Consequently,

\[
\sum_{\substack{s\mid30\\2\mid s}}\frac{f_s(3)}s
=-\left(\frac12+\frac16+\frac1{10}+\frac1{30}\right)
=-\frac45.
\]

Using the exact normalization in (4),

\[
\boxed{
L_{2,6}
=\frac{-4/5}{2(12/5)\,2}
=-\frac1{12}<0.
}
\tag{5}
\]

All four groups, including their complete inner sums, are:

| t | Coefficient degree n/t | Weighted inner sum in (4) | \(L_{t,6}\) |
|---|---:|---:|---:|
| 1 | 6 | \(8/5\) | \(1/3\) |
| 2 | 3 | \(-4/5\) | \(-1/12\) |
| 3 | 2 | \(3/5\) | \(1/24\) |
| 6 | 1 | \(0\) | \(0\) |

Thus

\[
e_6=\frac13-\frac1{12}+\frac1{24}=\frac7{24},
\qquad
b(6,q)=6\cdot72\cdot\frac7{24}=126.
\]

The original sign conjecture survives this calculation. What fails is the strictly stronger proposed statement \(L_{t,n}\ge0\) for every divisor t of n.

## 4. Reproducible exact check

The companion [check_radical_lift.py](check_radical_lift.py) uses only the Python standard library. Its two computation routes are:

1. Truncated integer Euler products for \(C_s\) and \(C_s^{-1}\), used to construct the four rational groups and check the substitution identity for all 18 divisors of 180.
2. Full integer-polynomial long division using \(X^d-1=\prod_{a\mid d}\Phi_a(X)\), used independently to evaluate the literal catalogue sum for q = 7 and q = 11.

Every division in the second route is checked to have zero remainder. All arithmetic is integer or Fraction arithmetic; there is no floating-point sign test.

The actual command was:

    python3 check_radical_lift.py > radical_lift_result.json

It exited 0. The full output is [radical_lift_result.json](radical_lift_result.json). Its key results are:

    blocks: {1: 1/3, 2: -1/12, 3: 1/24, 6: 0}
    normalized_mean: 7/24
    literal_b_by_prime_q: {7: 126, 11: 126}
    divisor_bijection_checked: true
    normalized_substitution_checked: true
    all_assertions_passed: true

The ordinary proofs above establish the general algebraic identities. The script checks the finite counterexample and its correspondence to the literal formula. Neither substitutes for Lean verification of a new formal declaration.

## 5. Implication for the next proof attempt

The useful conclusion is a precise restriction on a future argument. Any method based on (4) must preserve the sum over t and compensate its negative groups. Treating the squarefree-radical contributions independently is already invalid at n = 6.

This is a different grouping from the previously reviewed logarithmic even-order decomposition, whose fourth-order group has a degree-106 counterexample. No claim is made that (5) is mathematically new in the literature. The benefit to the current project is a complete, small, auditable reason to reject another tempting termwise-positivity shortcut.

General nonnegativity, and hence the complete catalogue conjunction, remains unresolved by this review. The existing all-index integrality proof is unaffected. The review provides no grounds to mark the parent theorem solved or to repeat unchanged integrality checks.

## Sources and provenance

- [Exact repository statement](https://github.com/tharunekam/open-math-agents/blob/8f25765fb90e6a449159638d3082a1cd62b03583/statements/oeis-a086811.lean): literal b(n,q), hypotheses, conjunction, and normalizing product.
- [OEIS A086811](https://oeis.org/A086811), including its formula and [internal source](https://oeis.org/A086811/internal): public sequence description, attribution, and listed value at n = 6. Retrieved in this review; it still describes nonnegativity as an unproved conjecture. That source statement is not itself a proof of the mathematical claim.
- Gallot, Moree, and Hommersom, [Value distribution of cyclotomic polynomial coefficients](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf), Uniform Distribution Theory 6 (2011), 177–206; [arXiv precursor](https://arxiv.org/abs/0803.2483): established coefficient-average and normalized-cyclotomic context.
- Existing project notes reviewed: [NONNEGATIVITY_REDUCTIONS.md](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet/w07/research/math-fleet/workers/w07/runs/20261130T035513Z/math/NONNEGATIVITY_REDUCTIONS.md), [REPEATED_ONES_AND_CORRELATION_BARRIERS.md](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet/w07/research/math-fleet/workers/w07/runs/20261130T035513Z/math/REPEATED_ONES_AND_CORRELATION_BARRIERS.md), and [SIGN_SOURCE_AMBIGUITY.md](https://github.com/tharunekam/open-math-agents/blob/research/math-fleet/w07/research/math-fleet/workers/w07/runs/20261130T035513Z/math/SIGN_SOURCE_AMBIGUITY.md). Their existing sign limitations were retained.

The derivation of (4) and the explicit counterexample (5) were independently worked out during this review. Only this project's files and public mathematical sources were used.
