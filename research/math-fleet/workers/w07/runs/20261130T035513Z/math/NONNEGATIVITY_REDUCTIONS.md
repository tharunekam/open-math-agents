# A086811 nonnegativity: exact moment reduction and partial positivity

Research date: 2026-11-30 UTC. Public-source-only continuation. This note does not prove the full nonnegativity conjecture, does not claim originality, and has not been checked by Lean. The previously reviewed integrality arguments are unchanged.

## 1. Exact target and normalization

Use the exact statement at `tharunekam/open-math-agents`, main commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, `statements/oeis-a086811.lean`, blob `31c3f3fbfa261b0c95488b7a0810278c0473b284`.

For `n>=2`, put

\[
M=n\prod_{p\le n}p,\quad
D_n=\prod_{p\le n}(1+1/p),\quad
Q_n=\prod_{p\le n}(p+1),\quad
e_n=\frac{b(n,q)}{nQ_n}.
\]

The dependence on the permitted prime `q>n` disappears by the normalized cyclotomic identity established in the frozen integrality notes. With

\[
C_d(X)=\prod_{j\mid d}(1-X^j)^{\mu(d/j)},
\]

we have `C_1=1-X`, `C_d=Phi_d` for `d>1`, and

\[
e_n=\frac{1}{2D_n}\sum_{d\mid M}\frac{[X^n](C_d+C_d^{-1})}{d}. \tag{1}
\]

All scaling factors are positive, so the unresolved target is exactly `e_n>=0`.

## 2. Logarithms and an exact decomposition by even order

Let `r_d(k)` be the Ramanujan sum

\[
r_d(k)=\sum_{j\mid(d,k)}j\mu(d/j).
\]

Logarithmic expansion of the defining product gives the formal identity

\[
\log C_d(X)=-\sum_{k\ge1}\frac{r_d(k)}kX^k. \tag{2}
\]

This includes `d=1`. Define, for even `r>=2`,

\[
E_{r,n}=\frac1{D_n r!}\sum_{d\mid M}\frac1d
[X^n](\log C_d(X))^r.
\]

Since `C_d+C_d^{-1}=2 cosh(log C_d)`, equation (1) becomes the finite exact identity

\[
e_n=\sum_{\substack{2\le r\le n\\r\text{ even}}}E_{r,n}. \tag{3}
\]

Thus the statement

\[
E_{r,n}\ge0\qquad(n\ge2,\ 2\le r\le n,\ r\text{ even}) \tag{H}
\]

would suffice to prove the target. It is a stronger, presently unproved sufficient condition in this work, not an established theorem.

Real positivity of `cosh` does not establish (H) or coefficient positivity: this is a formal power-series coefficient problem.

## 3. Exact local factors for the mixed moments

For a composition `k_1+...+k_r=n` with every `k_i>0` and `r` even, write

\[
J_r(k_1,\ldots,k_r)=\frac1{D_n}
\sum_{d\mid M}\frac1d\prod_{i=1}^r r_d(k_i).
\]

Multiplicativity in `d` gives an Euler product. For each prime `p`, put

\[
a=\min_i v_p(k_i),\qquad
s=\#\{i:v_p(k_i)=a\}.
\]

For `p<=n`, the minimum `a` is at most `v_p(n)`, because `p^a` divides every part and therefore their sum. Consequently the exponent `v_p(M)=v_p(n)+1` is large enough to include the complete nonzero local sum. Terms beyond exponent `a+1` vanish. For `p>n`, none of the positive parts is divisible by `p`, and the displayed product is extended by its factor `K_(p,r)(0,r)=1`.

The Ramanujan values are `r_(p^v)(k)=phi(p^v)` when `p^v | k`, `-p^(v-1)` when `v_p(k)=v-1`, and zero otherwise. It follows that

\[
J_r(k_1,\ldots,k_r)=\prod_p K_{p,r}(a,s), \tag{4}
\]

where

\[
K_{p,r}(a,s)=
\frac{
p+(p-1)^r\sum_{i=0}^{a-1}p^{(r-1)i}
+(-1)^s(p-1)^{r-s}p^{a(r-1)}
}{p+1}. \tag{5}
\]

The sum is empty when `a=0`. Primes dividing none of the parts have `a=0,s=r`, so their factor is 1. Hence only finitely many factors differ from 1.

Equivalently, for a partition `lambda` of `n` with `m_j` occurrences of `j` and exactly `r=sum m_j` parts, set `z_lambda=prod_j j^(m_j) m_j!`. Then

\[
E_{r,n}=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)=r}}
\frac{J_r(\lambda)}{z_\lambda}. \tag{6}
\]

Equations (3), (5), and (6) give an exact arithmetic formulation of the remaining sufficient condition (H).

## 4. A rigorous positive second-order component

For `r=2` and two arguments `k,l`, let `a=v_p(k)`, `b=v_p(l)`. Formula (5) simplifies to

\[
K_{p,2}(a,b)=
\begin{cases}
\dfrac1{p+1},&a\ne b,\\[5pt]
\dfrac{p^{a+1}+1}{p+1},&a=b.
\end{cases} \tag{7}
\]

In particular the equal case with `a=b=0` is 1. Here is the explicit local calculation. Put `t=min(a,b)`. The common initial sum is

\[
1+\sum_{v=1}^{t}\frac{(p^{v-1}(p-1))^2}{p^v}
=1+\frac{p-1}{p}(p^t-1).
\]

If `a!=b`, the final contribution is `-(p-1)p^(t-1)`, leaving `1/p`. If `a=b=t`, the final contribution is `p^(t-1)`, leaving `1/p+p^t`. Dividing by `1+1/p` proves (7), including `t=0` via the empty initial sum.

Every local factor in (7) is strictly positive. Therefore

\[
E_{2,n}=\frac12\sum_{k=1}^{n-1}
\frac{J_2(k,n-k)}{k(n-k)}>0 \qquad(n\ge2). \tag{8}
\]

A simple quantitative bound is

\[
E_{2,n}\ge\frac{H_{n-1}}{nQ_n}>0,
\]

because each local factor is at least `1/(p+1)` and
`sum_(k=1)^(n-1) 1/[2k(n-k)]=H_(n-1)/n`.

**Boundary:** (8) is a positive component of (3), not a lower bound on the full `e_n` unless the remaining even-order contribution is also controlled.

## 5. Negative mixed moments are a genuine obstruction

Take `n=10`, `r=4`, and the cycle partition `(1,3,3,3)`. Only the prime 3 gives a nontrivial factor. It has `a=0,s=1`, so

\[
J_4(1,3,3,3)=\frac{3-(3-1)^3}{3+1}=-\frac54.
\]

Since `z_lambda=3^3*3!=162`, this one term in (6) is

\[
-\frac5{648}.
\]

Therefore neither all mixed moments nor all individual cycle-partition terms are nonnegative. Positivity in (H), if true, must involve cancellation among partitions of the same total degree and order.

Even a fixed cyclotomic polynomial's fourth logarithmic power has negative coefficients. For `d=3`, the degree-6 coefficient of `(log C_3)^4` is

\[
4\left(\frac23\right)(-1)^3
+6\left(-\frac12\right)^2(-1)^2
=-\frac76.
\]

The power is pointwise nonnegative on the real interval where the logarithm is defined; that does not impose coefficient signs.

## 6. A bounded probe of the sufficient condition

`moment_sign_probe.py` tested (5)–(6) for every even order at `n=2..30`, with a predeclared stopping rule at the first negative order group. No negative **group** occurred in this bounded range. The first negative individual term was the exact degree-10 example above. Results are in `moment_sign_probe.json`.

This is evidence about one precise sufficient mechanism, not a proof of (H) or of the original conjecture. The old integrality audits were not repeated.

One possible shortcut was rejected using the same existing data: the polynomial

\[
\frac1z\sum_r E_{r,10} z^{r/2}
=\frac{z^4}{3628800}+\frac{23z^3}{120960}
+\frac{2173z^2}{172800}+\frac{7393z}{181440}+\frac{589}{4200}
\]

has only two real negative roots although its degree is four, by exact polynomial root counting. Thus a proposed proof that all these polynomials have only negative real roots is false already at `n=10`. This does not refute their coefficient positivity. The output is retained in `moment_root_probe.json`.

## 7. Exact negative blocks in the binomial-partition proof

The integrality involution does not itself impose a sign, even after completing an entire partition block.

Let `p<=n-2` be prime and take the binomial partition

\[
\lambda=(p,1^{n-p}).
\]

The repeated part 1 forces an admissible `d` to be squarefree; the part `p` forces `p | d`. Then `mu(d/p)=-mu(d)`. One of the two binomial products survives, the other vanishes, and the surviving product equals `-1`. Hence every admissible divisor has `F_d(lambda)=-1`.

The normalized contribution of this **entire partition** to (1) is exactly

\[
-\frac1{2D_n}\sum_{\substack{d\mid M\\d\text{ squarefree}\\p\mid d}}\frac1d
=-\frac1{2(p+1)}. \tag{9}
\]

At `n=5,p=3`, this is `-1/8` in `e_5`, or `-45` in `b(5,q)`. The available prime toggle is 5: the orbits `(3,15)` and `(6,30)` contribute `-30` and `-15` to `b`, respectively. The total `b(5,q)=45` is positive only after including other partitions.

The all-ones partition contributes `+1/2` to every `e_n`, `n>=2`. The negative blocks in (9) cannot all be bounded by this single block: `sum_p 1/(p+1)` diverges. A positivity proof needs cancellations between different partitions.

## 8. One such cancellation can be completed rigorously

Group all binomial partitions with at least two ones whose other parts are distinct primes. For a finite set `S` of distinct primes, the partition

\[
\lambda=(\{p:p\in S\},1^{n-\sum_{p\in S}p})
\]

is included when `sum_(p in S) p <= n-2`. Its contribution is

\[
\frac{(-1)^{|S|}}{2\prod_{p\in S}(p+1)}.
\]

To see this, admissible divisors are squarefree multiples of `prod_(p in S)p`; their Möbius values at each prime part are opposite to that at 1, so the surviving binomial product is `(-1)^|S|`. The divisor-weight sum then factors exactly as in (9).

The entire group has generating series

\[
P(X)=\frac{X^2}{2(1-X)}\prod_{p\text{ prime}}
\left(1-\frac{X^p}{p+1}\right). \tag{10}
\]

**Proposition.** Every coefficient `[X^n]P(X)` is strictly positive for `n>=2`.

**Proof.** Put `A(X)=2P(X)/X^2`. Its constant coefficient is 1. Its logarithmic derivative is

\[
\frac{XA'(X)}{A(X)}=\sum_{m\ge1}h_mX^m,
\qquad
h_m=1-\sum_{p\mid m}\frac{p}{(p+1)^{m/p}}.
\]

We have `h_1=1`. For `m>=2`, write `r=m/p`; Bernoulli's elementary inequality gives `(p+1)^r>=1+pr>pr`, so

\[
\frac p{(p+1)^r}<\frac1r=\frac pm.
\]

Also `sum_(p|m)p<=m`: the product of the distinct prime divisors divides `m` and is at least their sum (use `ab>=a+b` for distinct primes, starting with 2 and 3 if needed). Thus `h_m>0` for every `m`.

Writing `A(X)=sum a_mX^m`, coefficient comparison gives

\[
m a_m=\sum_{j=1}^m h_j a_{m-j}.
\]

Induction from `a_0=1` proves `a_m>0`, and (10) proves the proposition. ∎

This completely cancels the negative singleton-prime family inside a larger positive group. It does **not** settle the sign of the complementary partitions. For example, at `n=5`, the group (10) contributes `5/24`, whereas `e_5=1/8`; the complementary partitions contribute `-1/12`. Thus this positive group is also not a lower bound on the full average.

## 9. Precise remaining barriers

Two rigorous reductions are now available, neither complete:

1. Prove the even-order inequalities (H), or at least show their sum for `r>=4` is no less than `-E_(2,n)`. The exact local factors (5) show where negative terms occur; coefficient positivity survives in the bounded probe but is unproved.
2. Extend the explicit positive grouping (10) to absorb the remaining binomial partitions. Those include composite parts and partitions with fewer than two ones. Their combined contribution can already be negative at `n=5`, so simply discarding them is invalid.

The proven integrality involution is compatible with both signs and supplies neither of these missing inequalities.

## Public sources

- Exact repository statement: <https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/statements/oeis-a086811.lean>.
- Gallot–Moree–Hommersom, *Value distribution of cyclotomic polynomial coefficients*, Uniform Distribution Theory 6 (2011), 177–206: <https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf>. Definitions, the Ramanujan/logarithmic identity, and the divisor-average formula provide the established starting point. The conjecture is stated separately from Gong's integrality theorem.
- Moree–Hommersom (2003): <https://arxiv.org/pdf/math/0307352>.
- The moment factor calculations, order-2 positivity, explicit negative partition family, and the positive grouping (10) were derived in this continuation. No assertion of their novelty is made.

No external repository, private source, or proprietary data was used. Public bibliographic searches did not locate a proof resolving the sign conjecture. The root worker is separately checking the inconsistent positivity wording in the later survey against the original Möller paper.
