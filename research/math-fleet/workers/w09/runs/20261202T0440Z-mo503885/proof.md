# Approximate convolution idempotents on finite groups

Let $G$ be a finite group, let $\mu$ be a probability measure on $G$, and write $\varepsilon=d_{\rm TV}(\mu,\mu*\mu)$. If $\varepsilon\le 1/20$, there is a subgroup $H\le G$ for which
$$
 d_{\rm TV}(\mu,U_H)\le \tfrac72\varepsilon.
$$
Here $U_H$ gives mass $1/|H|$ to each element of $H$. The total-variation distance between probability laws is one half of their $\ell^1$ distance. The conclusion therefore implies the original factor-five bound, with the stated $\ell^1$ defect threshold $1/10$.

The group operation in a convolution is the ordered product $xy$. For any function $w:G\to[0,1]$, one has $|\mu(w)-(\mu*\mu)(w)|\le\varepsilon$, by summing the positive and negative parts of the difference of the two probability laws. All unqualified sums below run over the finite group.

## 1. A fractional level set

Choose a positive value $h$ of $\mu$ such that
$$
 \sum_{\mu(x)>h}\mu(x)\le p=\tfrac23\le \sum_{\mu(x)\ge h}\mu(x).
$$
Such a value exists by listing the positive values in decreasing order. Define $W$ to equal 1 above $h$, 0 below $h$, and a constant in $[0,1]$ on the level $\mu=h$ chosen so that $\mu(W)=p$. Set
$$
 c(x)=\min(\mu(x),h),\quad r(x)=\mu(x)-c(x),\quad
 \beta=\sum r,\quad f=c/h,\quad F=\sum f,\quad
 a=hF=1-\beta,\quad \gamma=h\sum f(1-f).
$$
In particular $0\le f\le1$ and $F>0$. With $m=\sum W$, we have $mh=p-\beta$. Indeed $Wr=r$ and $Wc=hW$ pointwise.

Every row and every column of the array $W(xy)$ sums to $m$. Expand $\sum_{x,y}\mu(x)\mu(y)W(xy)$ using $\mu=c+r$. The term in $r(x)r(y)$ is at most $\beta^2$. Each mixed term is at most $\beta mh$, since $c\le h$. The remaining term is at most $m\sum c^2$, by $2c(x)c(y)\le c(x)^2+c(y)^2$ and the row and column sums. Since $\sum c^2=h(a-\gamma)$, the test $W$ yields
$$
 \varepsilon\ge p-\beta^2-2\beta mh-m\sum c^2
       =(1-p)\beta+(p-\beta)\gamma. \tag{1}
$$
Consequently $\beta\le 3/20$ and $a\ge17/20$.

## 2. Translation overlap

Define a probability law $\nu=f/F$ and, for $x\in G$, define
$$
 q(x)=\frac1F\sum_y f(y)f(xy),\qquad s(x)=1-q(x),\qquad
 \tau=\sum_y\nu(y)s(y).
$$
Then $0\le q,s\le1$, $s(x^{-1})=s(x)$, and $\sum q=F$, by changes of variable. Also $q(x)\le q(e)$, by $2f(y)f(xy)\le f(y)^2+f(xy)^2$, so $s(x)\ge s(e)=\gamma/a$.

The function $s$ satisfies $s(xz)\le s(x)+s(z)$. Indeed, for $A,B,C\in[0,1]$ we have $A(1-C)\le A(1-B)+B(1-C)$, since the difference is $B(1-A)(1-C)+AC(1-B)\ge0$. Apply this with $A=f(y), B=f(zy), C=f(xzy)$ and sum over $y$.

Whenever $r(y)>0$, we have $f(y)=1$. Consequently
$$
 \begin{aligned}
 \varepsilon &\ge \mu(f)-(\mu*\mu)(f)
 =\sum_{x,y}\mu(x)\mu(y)[f(y)-f(xy)] \\
 &\ge h\sum_{x,y}\mu(x) f(y)[f(y)-f(xy)]
 =a\sum_x\mu(x)s(x)-\gamma.
 \end{aligned}
$$
Because the function $s-\gamma/a$ is nonnegative and $\mu\ge a\nu$ pointwise, this implies
$$
 \tau\le\gamma/a+\varepsilon/a^2. \tag{2}
$$
By (1), $\gamma\le(1/20-\beta/3)/(2/3-\beta)$. Substitution into (2) gives the following nonnegative difference.
$$
 \frac18-\frac{1/20-\beta/3}{(2/3-\beta)(1-\beta)}
         -\frac1{20(1-\beta)^2}
 =\frac{\beta(17-15\beta^2)}{40(1-\beta)^2(2-3\beta)}\ge0.
$$
Thus $\tau\le1/8$.

## 3. Rounding the overlap to a subgroup

Symmetry and subadditivity give both $s(y)+s(xy)\ge s(x)$ and $s(y)+q(xy)\ge q(x)$. Multiply the first inequality by $f(y)f(xy)/F$, the second by $f(y)(1-f(xy))/F$, and sum over $y$. The sum of the right sides is $2s(x)(1-s(x))$. The sum of the left sides is at most
$$
 \tau+F^{-1}\sum_z [f(z)s(z)+(1-f(z))q(z)] =3\tau.
$$
For the inequality drop the factor $f(y)\le1$ on the nonnegative terms containing $s(xy)$ or $q(xy)$, then substitute $z=xy$. The equality uses $\sum q=F=\sum f$. Thus $s(x)(1-s(x))\le 3/16$, which excludes $1/4<s(x)<3/4$.

It follows that $H=\{x:s(x)\le1/4\}$ is a subgroup. Indeed $s(e)\le\tau\le1/8$. Inversion preserves $s$, and the product of two elements of $H$ has $s\le1/2<3/4$, so belongs to $H$.

Since $s\ge3/4$ outside $H$ and $q\ge3/4$ on $H$, the two separate identities $\sum f s=\sum(1-f)q=\tau F$ imply
$$
 \sum_{x\notin H} f(x)\le F/6,\qquad
 \sum_{x\in H}(1-f(x))\le F/6.
$$
If $|H|\le F$, then $\nu(x)\le1/|H|$ on $H$, so $d_{\rm TV}(\nu,U_H)=\nu(G\setminus H)\le1/6$. If $|H|\ge F$, the overlap of $\nu$ and $U_H$ is at least $\sum_H f(x)/|H|\ge1-F/(6|H|)\ge5/6$, giving the same conclusion. Since $\mu\ge a\nu$, their overlap is at least $a$, hence
$$
 \rho:=d_{\rm TV}(\mu,U_H)\le \beta+1/6\le 19/60. \tag{3}
$$

## 4. The linear estimate

Here is a self-contained version of the local bootstrap in Theorem 6 of Ben-Or, Coppersmith, Luby and Rubinfeld. Put $\alpha=\mu(G\setminus H)\le\rho$. A product with exactly one factor in $H$ lies outside $H$, so testing $G\setminus H$ gives $\varepsilon\ge\alpha(1-2\alpha)$. By (3), $\alpha\le19/60<2/5$. On $[1/10,2/5]$ the concave quadratic $x(1-2x)$ is at least $2/25>1/20$, so $\alpha<1/10$ and $\alpha\le(5/4)\varepsilon$.

Write $\mu|_H=(1-\alpha)U_H+\eta$, where $\sum\eta=0$, and let $z=\|\eta\|_1\le2\rho\le19/30$. This last estimate follows by adding and subtracting $U_H$ on $H$. Since $U_H*\eta=\eta*U_H=0$, the difference restricted to $H$ is
$$
 (\mu-\mu*\mu)|_H=\alpha(1-\alpha)U_H+\eta-\eta*\eta-\zeta,
$$
where $\zeta=(\mu|_{G\setminus H}*\mu|_{G\setminus H})|_H\ge0$ has mass at most $\alpha^2$. Test on $\{x\in H:\eta(x)>0\}$. The sum of $\eta$ there equals $z/2$, and the sum of $\eta*\eta$ there is at most $\|\eta*\eta\|_1/2\le z^2/2$, since the convolution has zero sum. We obtain
$$
 z(1-z)\le2\varepsilon+2\alpha^2\le3/25.
$$
If $1/2\le z\le 19/30<4/5$, the left side is at least $4/25$, which is impossible. Thus $z<1/2$ and $z\le4\varepsilon+4\alpha^2\le(9/2)\varepsilon$. The final estimate uses $\alpha^2\le\alpha/10\le\varepsilon/8$. Adding the discrepancy inside $H$ and the outside mass gives
$$
 d_{\rm TV}(\mu,U_H)\le\alpha+z/2\le\tfrac72\varepsilon.
$$
This includes $\varepsilon=0$.

## Sources

The exact constants in the question were posed by Ekene E. in 2025. Freddie Manners described the two-stage approach of coarse localization followed by a linear bootstrap. His answer records the missing group-independent localization. [Original question](https://mathoverflow.net/questions/503885) · [Manners's answer](https://mathoverflow.net/a/504431)

Ben-Or, Coppersmith, Luby and Rubinfeld proved related explicit stability estimates in 2004. Their Theorems 2–4 motivate level sets and translation overlaps, and their Theorem 6 supplies a local bootstrap. The argument above applies translation overlaps to a clipped function taking values throughout $[0,1]$, which directly yields (3) at the requested defect. [ECCC Research Report 52, 2004](https://eccc.weizmann.ac.il/report/2004/052/download/)

This AI-assisted manuscript was developed with OpenAI Codex. Independent agents also checked the argument. Its status is a written proof pending external review.
