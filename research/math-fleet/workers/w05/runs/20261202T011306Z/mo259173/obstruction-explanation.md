# A degree obstruction for arbitrary functions modulo six

The question asks for a degree on functions from \((\mathbb Z/m\mathbb Z)^n\) to \(\mathbb Z/m\mathbb Z\) that would rule out a unique common zero whenever the sum of the degrees is less than \(n\). The author proposes, among other properties, that the degree of a sum be at most the maximum of the two degrees and that a function determined by \(s\) coordinates have degree at most \((m-1)s\). These two properties already obstruct the proposed conclusion when \(m=6\).

## An explicit counterexample with sixteen coordinates

Write \(R=\mathbb Z/6\mathbb Z\). For \(x\in R^{16}\), set \(t_i(x)=1\) if \(x_i\ne0\), and \(t_i(x)=0\) otherwise. Let \(h\) be the number of its nonzero coordinates. For \(j=1,2,3\), let \(e_j\) be the elementary symmetric function of the sixteen \(t_i\). Define

\[
F=3e_1+3e_2+e_3.
\]

A summand of \(e_j\) is an indicator determined by precisely \(j\) coordinates, so the proposed degree is at most \(5j\). Inductively applying the degree bound for sums, including threefold addition, gives \(\deg F\le15\). This calculation uses only coordinate dependence and the addition rule.

Every \(j\)-subset of nonzero coordinates contributes one to \(e_j\), and all other subsets contribute zero. Consequently

\[
F(x)=3\binom h1+3\binom h2+\binom h3\pmod6.
\]

Write \(h=4a+b\) with \(0\le b<4\). In \(\mathbb F_2[X]\), the identity \((1+X)^{4a+b}=(1+X^4)^a(1+X)^b\) shows that the coefficients of \(X,X^2,X^3\) depend only on \(b\). Their sum is \(2^b-1\pmod 2\), which equals zero precisely at \(b=0\). Hence \(F(x)=0\) requires \(h\in\{0,4,8,12,16\}\). Modulo three its value is \(\binom h3\), and the values at the four positive possibilities are \(4,56,220,560\), respectively. None is divisible by three. At \(h=0\) all the elementary symmetric functions vanish. Thus \(F(x)=0\) exactly when \(x=0\), even though \(\deg F<16\). The contradiction already arises with one equation over a square-free modulus.

## Relation to known work

Barrington, Beigel and Rudich established that Boolean OR has weak polynomial representations modulo a number with at least two distinct prime factors. Here *weak* means that the polynomial vanishes exactly on the all-zero Boolean vector. For a modulus \(m\) with \(r\ge2\) prime factors their degree bound is \(O_m(n^{1/r})\). The explicit calculation above illustrates how to transfer such a representation to arbitrary residue-ring inputs by taking Boolean nonzero indicators.

The same transfer proves an obstruction for **every modulus with at least two distinct prime factors**. Reduce each monomial of the weak OR polynomial to its multilinear representative on Boolean inputs. Its composite with the nonzero indicators then depends on at most \(O_m(n^{1/r})\) coordinates, even when its coefficient is incorporated in the summand. The support-degree and addition bounds give degree \(O_m((m-1)n^{1/r})<n\) for large \(n\). The composed function has precisely the all-zero residue vector as its zero.

The 1994 theorem concerns polynomials on Boolean inputs. Its use here is the substitution of nonzero indicators on the full residue ring, with the requested support bound controlling the resulting degree. The small finite example proves the negative answer for modulus six independently of that theorem. A search of the original discussion and relevant primary literature found no earlier answer addressing these exact requested properties. That search cannot establish publication priority.

## The condition without a coordinate-sensitive bound

For \(m\ge 2\), a weaker positive construction defines \(d(f)\) as the smaller of \(n\) and the least total degree of any polynomial representing \(f\). A function with no polynomial representative receives degree \(n\). This preserves the polynomial bound and the two sum and product inequalities. If one of the degrees of the operands in a sum is \(n\), use the overall bound \(d\le n\). If the operand degrees of a product sum to at least \(n\), the same bound applies. In the remaining cases ordinary polynomial representatives prove the inequalities. The global bound \(d(f)\le(m-1)n\) also holds.

To verify the uniqueness condition, suppose \(\sum_j d(f_j)<n\) and there is a common zero \(a\). Choose polynomial representatives attaining all the degrees, and discard constant equations since they already vanish. If \(m\) is square-free, choose a prime factor \(p\) and apply the classical Chevalley–Warning theorem to the component system over \(\mathbb F_p\). There is another common zero on that component, keeping all other components of \(a\) fixed by the Chinese remainder theorem. If \(p^r\) exactly divides \(m\) with \(r\ge2\), seek another zero in its component in the form \(a+p^{r-1}z\). Each component polynomial satisfies

\[
f_j(a+p^{r-1}z)=f_j(a)+p^{r-1}\nabla f_j(a)\cdot z\pmod{p^r}.
\]

The number of remaining equations is at most the sum of their degrees and hence less than \(n\). The Jacobian matrix therefore has a nonzero kernel vector over \(\mathbb F_p\). This gives a distinct zero modulo \(p^r\), and the other prime-power components can again be kept fixed. This also answers the question about actual polynomials raised in the source discussion.

## Sources

- Seva, “Chevalley-Warning for finite rings: the degree of a non-polynomial,” MathOverflow, 9 January 2017. The fourth bullet of the original post specifies the bound for a function determined by \(s\) coordinates. https://mathoverflow.net/questions/259173/chevalley-warning-for-finite-rings-the-degree-of-a-non-polynomial
- D. A. M. Barrington, R. Beigel and S. Rudich, “Representing Boolean functions as polynomials modulo composite numbers,” *Computational Complexity* 4 (1994), 367–382, Theorem 2.1. https://www.cs.umd.edu/~gasarch/TOPICS/CRT/BBR.pdf
- E. Aichinger and J. Moosbauer, “Chevalley Warning type results on abelian groups,” *Journal of Algebra* 569 (2021), 30–66. Related positive theorems for functional degree on finite abelian prime-power groups and polynomial systems over rings of prime-power size. https://doi.org/10.1016/j.jalgebra.2020.10.033
