# Degree functions for the Chevalley property over finite cyclic rings

Let $R=\mathbb Z/m\mathbb Z$, with $m\ge 2$. In each arity $n$, seek a degree $D$ on all functions $R^n\to R$ with the following properties.

1. A polynomial function has degree at most the total degree of any polynomial representing it.
2. $D(f+g)\le\max(D(f),D(g))$ and $D(fg)\le D(f)+D(g)$.
3. If $f$ depends on a set of $s$ coordinates, then $D(f)\le(m-1)s$.
4. If $n>\sum_j D(f_j)$, the common zero set of the $f_j$ cannot be a singleton.

These are the desired properties in the original 2017 question. The coordinate-sensitive part of the third condition is stated explicitly in the last bullet of the original. [MathOverflow 259173](https://mathoverflow.net/questions/259173)

**Theorem.** Such degrees exist in all arities if and only if $m$ is a prime power.

## Prime-power moduli

Write $m=p^a$, $a\ge1$, and put $b=m-1$. Introduce $b$ Boolean variables for each original variable. For an anchor $u\in R^n$, define
$$
  \phi_u(t)_i=u_i+\sum_{j=1}^{b}t_{ij}\quad\text{in }R,
  \qquad t\in\{0,1\}^{bn}.
$$
Every function on a Boolean cube with values in a commutative ring has a unique multilinear representative. Indeed, if $P=\sum_S c_S\prod_{i\in S}t_i$, then $P(1_T)=\sum_{S\subseteq T}c_S$. Subset inversion gives existence and uniqueness over any ring.

Define
$$
  D(f)=\max_{u\in R^n}\deg_{\mathrm{mult}}(f\circ\phi_u),
$$
taking degree zero for the zero function. Adding representatives and multiplying them with the reductions $t_i^k=t_i$ for $k\ge1$ give the addition and multiplication bounds. Substituting the affine linear forms $\phi_u(t)_i$ in an ordinary polynomial bounds $D$ by its total degree. A function depending on $s$ input coordinates pulls back to a function depending on at most $bs$ Boolean variables. Its multilinear degree is at most $bs$.

We prove the zero-set property by an elementary Boolean-cube argument. For a multilinear polynomial $P(t)=\sum_S c_S M_S(t)$ over $R$, where $M_S=\prod_{i\in S}t_i$, lift the coefficients to $0\le c_S<m$. In the following expression the polynomial arithmetic and coefficient extraction take place over $\mathbb F_p$:
$$
 I_P(t)=[z^b](1+z)^b
  \prod_{S:c_S\ne0}
  \left(1+\big((1+z)^{c_S}-1\big)M_S(t)\right).
$$
Each selected nonconstant-in-$z$ factor contributes at least one power of $z$. Thus $I_P$ has total degree at most $b\deg P$ in the Boolean inputs, including when $P$ is constant. At a Boolean point, $M_S(t)\in\{0,1\}$, so the product including the prefactor equals $(1+z)^{b+H}$, where $H=\sum_S c_S M_S(t)$ is computed in the nonnegative integers. Write $b+H=qm+r$, $0\le r<m$. The identity $(1+z)^m=1+z^m$ in characteristic $p$ gives
$$
 [z^b](1+z)^{b+H}=[z^b](1+z)^r
   =\begin{cases}1,&r=b,\\0,&r<b.\end{cases}
$$
Hence $I_P$ represents the indicator of $P(t)=0\pmod m$.

Now suppose that $u$ is the unique common root of $f_1,\ldots,f_k$. The only Boolean preimage of $u$ under $\phi_u$ is the all-zero point, because each block has integer weight between $0$ and $m-1$. For the multilinear representatives $P_j=f_j\circ\phi_u$, the polynomial $\prod_j I_{P_j}$ therefore represents the indicator of zero in a cube of $bn$ Boolean inputs. That indicator has unique multilinear representative $\prod_{i,j}(1-t_{ij})$, whose degree is $bn$ since its top coefficient is $1$ or $-1$. Multilinear reduction never raises degree. It follows that
$$
   bn\le\sum_j b\deg P_j\le b\sum_j D(f_j).
$$
Since $b>0$, this is the claimed property.

The Boolean zero-set assertion used here is also the Boolean specialization of Brink’s restricted-variable Chevalley theorem for polynomial congruences modulo prime powers. The anchored pullback makes it apply to arbitrary functions on $R^n$, including functions with no ordinary polynomial representative. [David Brink, *Chevalley’s theorem with restricted variables*, Theorem 2](https://www.davidbrink.dk/Chevalley.pdf)

## Moduli with at least two prime divisors

Assume $p,q$ are distinct primes dividing $m$. Choose powers $A=p^u>m$ and $B=q^v>m$, and put
$$
 d=\max(A-1,B-1),\qquad n=(m-1)d+1.
$$
Then $n<AB$, since $\min(A,B)>m$.

For $x\in R^n$, set $t_i=1$ if $x_i\ne0$ and $t_i=0$ otherwise, and let $H=\sum_i t_i$ in the ordinary integers. For $L\in\{A,B\}$ define the integer multilinear polynomial
$$
 G_L(t)=1-[z^{L-1}](1+z)^{L-1}\prod_{i=1}^n(1+z t_i).
$$
Its degree is at most $L-1$. At a Boolean point the extracted coefficient is $[z^{L-1}](1+z)^{L-1+H}$. If $L=\ell^s$, the preceding Frobenius computation with modulus $L$ proves
$$
   G_L(t)\equiv 0\pmod\ell\quad\Longleftrightarrow\quad L\mid H.
$$
Form the function on $R^n$
$$
 F(x)=\frac{m}{p}G_A(t(x))+\frac{m}{q}G_B(t(x))\pmod m.
$$
The two summands belong to the additive subgroups of $R$ of respective orders $p$ and $q$. Their intersection is zero. Therefore $F(x)=0$ precisely when $A\mid H$ and $B\mid H$, hence when $AB\mid H$. Since $0\le H\le n<AB$, the only zero is $x=0$.

Expanding $F$ in its Boolean monomials expresses it as a sum of functions of at most $d$ *original* coordinates each. The coordinate bound gives degree at most $(m-1)d$ to each such term, coefficient included. The addition bound gives $D(F)\le(m-1)d<n$. This contradicts the required condition for the system with just the equation $F=0$. In fact the contradiction uses only the addition bound, the coordinate bound, and the zero-set property. Replacing $m-1$ by any fixed finite coordinate-cost constant also fails, by choosing $A,B$ large enough.

The Boolean ingredient is the composite-modulus weak representation of OR due to Barrington, Beigel and Rudich. Their Theorem 2.1 gives degree $O_m(n^{1/r})$ for $r$ distinct prime divisors of $m$. The two-prime construction above includes the argument needed here. [Barrington, Beigel and Rudich, *Representing Boolean Functions as Polynomials Modulo Composite Numbers*, §2](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/BBR.pdf)

## A sixteen-variable witness

For $m=6$, use $n=16$ and let $e_j$ be the $j$-th elementary symmetric polynomial in the bits $t_i$. Set $F=3e_1+3e_2+e_3\pmod6$. At input weight $h$, this evaluates to $3h+3\binom h2+\binom h3\pmod6$. Its residues for $h=0,\ldots,16$ are
$$
 0,3,3,1,4,1,5,5,2,3,3,3,4,1,1,5,2.
$$
Consequently $F$ has a unique zero. Its monomials involve at most three coordinates, so its required degree is at most $3(6-1)=15<16$.

If the zero ring $m=1$ is admitted, it fails already in one variable. The zero function has required degree zero, and its domain and its zero set each contain just one point.

## Relation to prior degree results

Aichinger and Moosbauer’s Theorem 12.6 proves the stronger divisibility conclusion for ordinary polynomial equations over finite rings of prime-power order. In particular, it already proves the polynomial case over $\mathbb Z/p^2\mathbb Z$ that the project registered under this problem number. Their functional degree is defined through iterated additive differences and can exceed the coordinate bound in the original question. For example, take $f=1_{\{0\}}$ on $\mathbb Z/4\mathbb Z$. Its fourth forward difference at zero equals $f(4)-4f(3)+6f(2)-4f(1)+f(0)=2\bmod 4$. Its functional degree therefore exceeds three, the required cap for one input coordinate. [Aichinger and Moosbauer, *Chevalley-Warning type results on abelian groups*, Journal of Algebra 569 (2021), 30–66](https://doi.org/10.1016/j.jalgebra.2020.10.033)

The classification above answers the original question about every function, including its explicit coordinate bound. The cited results establish the restricted-variable prime-power theorem, the Boolean representation of OR over composite moduli, and the ordinary-polynomial prime-power case. A search of the original discussion and related literature did not locate this exact classification with all four degree requirements.
