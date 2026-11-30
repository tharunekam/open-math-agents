# A086811: odd-index integrality, normalization, and the remaining sign problem

Research date: 2026-11-30 UTC. This is an ordinary mathematical argument and a source audit, not a Lean proof or a proof submission. No target ownership, novelty, kernel verification, or acceptance is asserted.

## Exact target

Repository: `tharunekam/open-math-agents`, file `statements/oeis-a086811.lean`, main snapshot `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, blob `31c3f3fbfa261b0c95488b7a0810278c0473b284`.

For natural numbers `n,q` with `n >= 2`, `q` prime, and `q > n`, write

\[
P_n=\prod_{p\le n}p,\qquad M=nP_n,\qquad
A_d=[X^n]\Phi_d+[X^n]\Phi_{dq}.
\]

The repository defines, over the rationals,

\[
b(n,q)=\frac M2\sum_{d\mid M}\frac{A_d}{d}.
\]

Its theorem is the conjunction of integrality and nonnegativity. The argument below establishes the integrality assertion for every odd `n >= 3`. The even case has a separate review. Neither establishes nonnegativity.

Every prime factor of `M` is at most `n`. Consequently `q` is coprime to every divisor `d` of `M`.

## 1. Integral numerator and the precise reduction modulo 2

Cyclotomic polynomials have integral coefficients. Thus

\[
N:=2b(n,q)=\sum_{d\mid M}\frac Md A_d\in\mathbb Z. \tag{1}
\]

All fractions `M/d` in (1) are integer quotients because `d | M`. Hence proving `N` even supplies the integer witness `N/2` in the exact target; no limiting-average argument is necessary.

Assume now that `n` is odd. Then `M=2L`, where

\[
L=n\prod_{3\le p\le n}p
\]

is odd. In (1), terms with `d` odd have even weight. The remaining divisors have the unique form `d=2u`, `u | L`, and their weights `L/u` are odd. Therefore

\[
N\equiv \sum_{u\mid L}A_{2u}\pmod2. \tag{2}
\]

This step keeps the integer weights until reduction modulo 2. It does not assert equality of weighted sums over the integers.

## 2. A unit-series formulation with no exceptional index

For odd `u` put `f_u(X)=Phi_(2u)(X)`. The index `2u` is at least 2, so `f_u(0)=1`, including `u=1`, when `f_1=1+X`. In the ring of integer formal power series, `f_u` has an integral inverse. For a prime `p` not dividing `2u`, the cyclotomic identity is

\[
f_u(X)f_{pu}(X)=f_u(X^p). \tag{3}
\]

With `p=q>n`, the right side is 1 modulo `X^(n+1)`. Consequently, exactly over the integers,

\[
A_{2u}=[X^n]\bigl(f_u+f_u^{-1}\bigr). \tag{4}
\]

We now work in `R=F_2[X]/(X^(n+1))`. Every `f_u` remains a unit. Write

\[
H_u=f_u+f_u^{-1}\in R.
\]

By (2) and (4), it suffices to prove `[X^n] sum_(u|L) H_u = 0` in `F_2`.

The coefficient of `X` in `f_u` is

\[
[X]f_u=-\mu(2u)=\mu(u), \tag{5}
\]

because `u` is odd. Reducing (5) modulo 2 gives

\[
c_u:=[X]f_u=\mu(u)^2\in\mathbb F_2.
\]

Thus `c_u=1` precisely for squarefree `u`. Formula (5) also holds for `u=1` since `[X](1+X)=1`.

## 3. Two available primes

For every odd `n >= 5`, there exist distinct odd primes `ell,r <= n` satisfying

\[
\frac n2<\ell<n,\qquad r+\ell>n. \tag{6}
\]

For the small cases one can take:

| n | ell | r |
|---:|---:|---:|
| 5 | 3 | 5 |
| 7 | 5 | 3 |
| 9 | 7 | 5 |
| 11 | 7 | 5 |

For `n >= 13`, use Gallot–Moree–Hommersom, published version (2011), Lemma 10, p.186: consecutive odd primes `p1<p2<p3` exist with `p3 <= n < p1+p2`. Take `ell=p2`, `r=p1`. Their ordering gives `2*ell > n` and `ell < n`. The same result appears as Proposition 9 in the 2003 paper. This is a genuine cited number-theoretic dependency; this note does not claim it is present in the pinned Mathlib.

Since `ell` is between `n/2` and `n`, it cannot divide `n`. Hence its exponent in `L` is exactly 1. Define `V=L/ell`; then `ell` does not divide `V`, while `r` divides `V`. The exponent of `r` in `V` need not be 1, which matters in the next step.

## 4. First pairing: isolate the squarefree part

The divisors of `L` partition uniquely into pairs `(v,ell*v)` with `v | V`. For such `v`, equation (3) applies with `p=ell`.

Since `2*ell>n`, substitution gives in `R`

\[
f_v(X^\ell)=1+c_vX^\ell.
\]

In characteristic 2, `(1+c_v X^ell)^2=1` in `R`, because the remaining term has degree `2*ell>n`. Thus

\[
f_{\ell v}=(1+c_vX^\ell)f_v^{-1},\qquad
f_{\ell v}^{-1}=(1+c_vX^\ell)f_v.
\]

Adding yields the useful exact identity in the truncated ring

\[
H_v+H_{\ell v}=c_vX^\ell H_v. \tag{7}
\]

Put `m=n-ell`. Extracting degree `n` in (7), summing over `v | V`, and using (5), we obtain

\[
\sum_{u\mid L}[X^n]H_u
=\sum_{\substack{v\mid V\\v\text{ squarefree}}}[X^m]H_v
\quad\text{in }\mathbb F_2. \tag{8}
\]

Notice that squarefree restriction is essential. Pairing all divisors of `V` using `r` would be invalid if `r^2 | V`.

## 5. Second pairing: cancel the remaining coefficients

The squarefree divisors of `V` partition uniquely into pairs `(w,r*w)`, where `w | V` is squarefree and `r` does not divide `w`. Both members are squarefree divisors even if `r^2 | V`.

By (6), `r>m`. Applying (3) with `p=r` and working now modulo `X^(m+1)`, we find

\[
f_wf_{rw}=f_w(X^r)=1,
\]

so

\[
H_{rw}=f_w^{-1}+f_w=H_w\pmod{X^{m+1}}.
\]

Each pair in the right side of (8) therefore contributes zero in characteristic 2. Equation (8) vanishes; (2) shows `N` even; and (1) shows `b(n,q)` integral.

This proves the result for every odd `n >= 5` and every allowed `q`, independently of the choice of `q`.

## 6. The remaining odd index n=3

Here `M=18`. For every prime `q>3`, the coefficient pairs in divisor order are

| d | 1 | 2 | 3 | 6 | 9 | 18 |
|---:|---:|---:|---:|---:|---:|---:|
| A_d | 1 | -1 | 1 | -1 | 0 | 0 |

For `d>1` these follow from the inverse-series identity (4) or the analogous identity for `Phi_d`; for `d=1`, `Phi_1=X-1` contributes zero at degree 3 and `Phi_q` contributes 1. Thus

\[
2b(3,q)=18-9+6-3=12,\qquad b(3,q)=6.
\]

All odd indices covered by the exact target are now handled.

## 7. Relation to the even case and a uniform proof framework

Identity (7) is the common local mechanism. For even `n`, a divisor whose weight `M/d` is odd must satisfy `4 | d`. Write `d=2m` with `m` even. The identity `Phi_d(X)=Phi_m(X^2)` gives `[X]Phi_d=0`; hence the right side of (7) vanishes immediately. That is why one prime suffices in the even argument, while the odd argument above requires the second squarefree pairing. This observation was independently checked with the Lean-feasibility reviewer; it removes the need to compute the full 2-adic valuation in that proof.

Combining the separately reviewed even proof and this odd proof gives an ordinary all-index integrality proof. The ordinary result is not new: Gong proved the full integrality theorem in 2009. This note does not claim that its argument is Gong's proof; Gong's complete text was not retrieved in this session.

## 8. Exact comparison with Gong's normalization

There is no normalization mismatch. Define the modified cyclotomic series

\[
C_d(X)=\prod_{e\mid d}(1-X^e)^{\mu(d/e)}
=\begin{cases}1-X,&d=1,\\\Phi_d(X),&d>1.\end{cases}
\]

For `n>=2`, `[X^n]C_d=[X^n]Phi_d` even when `d=1`, since both coefficients are zero there. For `q>n`, coprimality gives `C_(dq)=C_d(X^q)/C_d`, so `[X^n]C_d^(-1)=[X^n]Phi_(dq)`. Thus the 2011 modified coefficient sum `a_d^1(n)+a_d^(-1)(n)` equals exactly `A_d` used here, including `d=1`.

With `e_n=zeta(2)*mean_k(a_k(n))`, Theorem 4 of Gallot–Moree–Hommersom gives

\[
e_n=\frac{1}{2\prod_{p\le n}(1+1/p)}
\sum_{d\mid M}\frac{A_d}{d}.
\]

The quantity whose integrality Gong proved is `f_n=e_n*n*prod_(p<=n)(p+1)`. Direct cancellation gives

\[
f_n=\frac{n\prod_{p\le n}p}{2}\sum_{d\mid M}\frac{A_d}{d}
=b(n,q). \tag{9}
\]

The published 2011 paper explicitly records Gong's result in its concluding Remark on p.204. The publisher's abstract of Gong's own paper independently confirms all-index integrality and eventual divisibility by every prescribed positive integer.

## 9. What remains for the exact conjunction

All factors in `n*prod_(p<=n)(p+1)` are positive, so (9) identifies the target's sign assertion with `e_n>=0`. Integrality provides no sign control. The two pairings above take place modulo 2 and deliberately discard the magnitude and sign of each summand.

Even the original summands can be negative: for `n=3,q=5,d=2`, `Phi_2=X+1` has degree-3 coefficient zero, while `Phi_10=X^4-X^3+X^2-X+1` has degree-3 coefficient `-1`. Thus the corresponding term of the integer numerator `2b` is `-9`, although the total is `12` and `b=6`. This is a limitation of termwise positivity, not a counterexample to the conjecture.

The 2011 paper lists `0<=e(k)<=1/2` as problem P5, separately from the resolved integrality result. Its earlier disproof of a Möller conjecture concerns the distinct alternating, or “see-saw,” comparison between consecutive averages. It is not a disproof of nonnegativity. Searches in this session did not identify a primary-source proof of nonnegativity. The full repository conjunction remains unproved by this work.

## 10. Formalization boundary and audit status

No Lean runtime was invoked for this note. No `.lean` proof is supplied. A formalization still needs:

1. The cast from integral cyclotomic coefficients to the exact rational definition and equation (1).
2. Coprime-prime cyclotomic identities and the truncated inverse-ring argument.
3. The divisor pairing at a prime of exponent one, followed by squarefree-divisor pairing at an arbitrary prime exponent.
4. The linear coefficient identity `coeff 1 (Phi_(2u)) = mu(u)` and its squarefree interpretation modulo 2.
5. The two-prime existence input (6), either formalized from the cited theorem or replaced by another proved route. Plain Bertrand alone was not shown sufficient for the odd argument.

The parent worker owns the separate exact finite auditor, avoiding duplicate implementations. Numerical checks are supplementary and cannot certify any of the universal arguments above.

## Sources and provenance

- Exact repository statement: <https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/statements/oeis-a086811.lean>.
- Prior worker notes: <https://github.com/tharunekam/open-math-agents/blob/b3743aa0cd21735bb579165c817724ee1893bde2/research/math-fleet/workers/w07/runs/20261129T225526Z/RESEARCH.md>. Read for context; no other GitHub repository was accessed.
- Yves Gallot, Pieter Moree, Huib Hommersom, *Value distribution of cyclotomic polynomial coefficients*, Uniform Distribution Theory 6 (2011), no.2, 177–206: <https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf>. Relevant locations: Definition 1 and Lemma 1 (pp.179–180), Lemma 10 (p.186), Theorem 4 (p.192), P5 and concluding Remark (p.204), Gong reference [8] (p.205). Full text retrieved through web search/open on 2026-11-30 UTC.
- Pieter Moree, Huib Hommersom, *Value distribution of Ramanujan sums and of cyclotomic polynomial coefficients* (2003): <https://arxiv.org/pdf/math/0307352>. Relevant locations: Proposition 9 (p.24), Theorem 4 and Corollary 2/Proposition 14 (pp.29–30). Full text retrieved on 2026-11-30 UTC; page 30 visually inspected. The older integrality-conjecture language should be read in light of the 2009 result.
- Sherry Gong, *On a problem regarding coefficients of cyclotomic polynomials*, Journal of Number Theory 129 (2009), no.12, 2924–2932, DOI: <https://doi.org/10.1016/j.jnt.2009.04.008>. Publisher page: <https://www.sciencedirect.com/science/article/pii/S0022314X0900136X>. Indexed publisher abstract retrieved on 2026-11-30 UTC; direct page/PDF retrieval returned an access error. This note does not purport to reconstruct or independently audit Gong's original proof.
- OEIS A086811: <https://oeis.org/A086811/internal>, indexed snapshot retrieved on 2026-11-30 UTC. The entry links Gong but retains old conjectural wording for integrality. It is unsuitable as the only source for the current theorem status.
