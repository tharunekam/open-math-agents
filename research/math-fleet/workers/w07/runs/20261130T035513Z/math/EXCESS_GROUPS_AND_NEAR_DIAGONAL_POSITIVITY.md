# Exact excess groups and a uniform positive strip of logarithmic moments

Research date: 2026-11-30 UTC. Public-source-only work for `tharunekam/open-math-agents`. This is an ordinary mathematical derivation, not a Lean verification or a proof of general nonnegativity. Earlier frozen notes are unchanged.

## 1. Exact scope and normalization

For `n>=2`, let

\[
M_n=n\prod_{p\le n}p,\qquad D_n=\prod_{p\le n}(1+1/p),\qquad
C_d(X)=\prod_{j\mid d}(1-X^j)^{\mu(d/j)}.
\]

Thus `C_1=1-X`. Write

\[
c_d(k)=\sum_{j\mid(d,k)}j\mu(d/j),\qquad
\log C_d(X)=-\sum_{k\ge1}\frac{c_d(k)}kX^k.
\]

For even `r`, `2<=r<=n`, use the same component as the frozen moment reduction:

\[
E_{r,n}=\frac1{D_n r!}\sum_{d\mid M_n}\frac1d
[X^n](\log C_d(X))^r.
\]

The normalized catalogue expression is the sum of these even-order components. A positive collection of components alone does not bound the whole sum from below.

**Result proved here.**

\[
\boxed{E_{r,n}>0\quad\text{if }r\ge8\text{ is even and }0\le n-r\le7.} \tag{1}
\]

The proof controls the first negative families by explicit compensation. It does not assume positivity of other even orders. In particular, the root worker has reproduced the separate same-repository counterexample `E_(4,106)<0`; the formerly proposed condition that every even-order component is nonnegative must not be used. The root reproduction is recorded separately in `reproduce_fourth_order_106.py` and its JSON output. No rerun of that computation is claimed here.

## 2. A stable coefficient grouping when at least one part is 1

For a cycle partition of `n` into `r` parts, the contribution to `E_(r,n)` is

\[
\frac{J(k_1,\ldots,k_r)}{\prod_{j\ge1}j^{m_j}m_j!},\qquad
J=\frac1{D_n}\sum_{d\mid M_n}\frac1d\prod_{i=1}^r c_d(k_i),
\tag{2}
\]

where `m_j` is the multiplicity of `j`. This follows by expanding the `r`th power; its sign is positive because `r` is even.

Suppose at least one part is 1. Since `c_d(1)=mu(d)`, nonsquarefree divisors contribute zero. On squarefree divisors, multiplicativity and

\[
c_p(k)=\begin{cases}p-1,&p\mid k,\\-1,&p\nmid k\end{cases}
\]

give a factor for each prime. If `t_p` parts are divisible by `p`, the product of their local values is `(-1)^(r-t_p)(p-1)^(t_p)=(1-p)^(t_p)`. The two squarefree choices, with weights `1` and `1/p`, therefore give

\[
\boxed{J=\prod_p\frac{p+(1-p)^{t_p}}{p+1}.} \tag{3}
\]

The product is finite: a prime dividing no part contributes 1. Every relevant prime is at most `n`, and every squarefree choice is a divisor of `M_n`, so the normalization in (3) is exact for the target.

Put `delta=n-r` and assume `r>delta`. A partition into `r` parts then has a 1, because otherwise its sum is at least `2r`. Its non-one parts form a multiset `lambda` of numbers `j>=2` satisfying

\[
\sum_{j\ge2}(j-1)m_j=\delta.
\]

If there are `k=sum_(j>=2)m_j` non-one parts, the number of ones is `r-k`. Define

\[
A_{\delta,k}=\sum_{\substack{\sum(j-1)m_j=\delta\\\sum m_j=k}}
\frac{\displaystyle\prod_p\frac{p+(1-p)^{t_p}}{p+1}}
{\displaystyle\prod_{j\ge2}j^{m_j}m_j!},
\qquad t_p=\sum_{p\mid j}m_j.
\]

These rational numbers are independent of `r`. The exact regrouping is

\[
\boxed{E_{r,r+\delta}=\sum_{k=0}^{\delta}\frac{A_{\delta,k}}{(r-k)!}}
\quad(r\text{ even},\ r>\delta). \tag{4}
\]

Here `A_(0,0)=1`, and nonexistent groups are zero. This is a grouping of logarithmic cycle partitions, distinct from the binomial partitions in the integrality argument.

## 3. Excess at most five: every individual term is positive

At `p=2`, the factor in (3) is either `1` or `1/3`, regardless of `t_p`.

For an odd prime `p`, each part divisible by `p` consumes at least `p-1` units of excess. Consequently

\[
t_p(p-1)\le\delta\le5,
\]

so `t_p<=2`. Its local factor is then respectively

\[
1,\qquad\frac1{p+1},\qquad
\frac{p+(p-1)^2}{p+1},
\]

all strictly positive. Thus every term of (2) is positive when `r>delta` and `0<=delta<=5`. There is at least one partition, proving strict positivity of the full component.

## 4. Excess six: a negative triple is compensated at the same length

The only possible negative local factor at excess six occurs at `p=3,t_p=3`. It forces the non-one multiset `(3,3,3)`. All other primes and multisets give positive factors by the same excess bound.

For this multiset, (3) gives `J=-5/4`; its contribution is

\[
-\frac5{648(r-3)!}.
\]

The multiset `(4,3,2)` has the same excess and length. Its local factors are 1 at 2 and `1/4` at 3, so its contribution is

\[
\frac1{96(r-3)!}.
\]

Their combined contribution is exactly

\[
\boxed{\frac7{2592(r-3)!}>0.} \tag{5}
\]

Every remaining term is positive. This proves `E_(r,r+6)>0` for even `r>6`.

For reference, complete enumeration of the eleven excess partitions gives

| `k` | `A_(6,k)` |
|---:|---:|
| 1 | `1/56` |
| 2 | `79/1440` |
| 3 | `89/12960` |
| 4 | `5/288` |
| 5 | `1/4608` |
| 6 | `1/46080` |

The proof (5) explains the only cancellation needed, rather than relying solely on this table.

## 5. Excess seven: one length group is negative, but the next length compensates

At excess seven, a negative local factor still requires three multiples of 3. Their minimum excess is six. The remaining unit of excess must be a part 2, because increasing a positive multiple of 3 to the next multiple would cost three units. Hence the unique negative non-one multiset is `(3,3,3,2)`.

Its prime factors in (3) give `J=(-5/4)*(1/3)=-5/12`, and its contribution is

\[
-\frac5{3888(r-4)!}.
\]

Now take the positive multiset `(3,3,2,2,2)`. Its excess is also seven, with one additional non-one part. Its local factors give `J=(7/4)*(1/3)=7/12`, and its contribution is

\[
\frac7{10368(r-5)!}.
\]

For every even `r>=6`, both families contain a 1 and their exact combined contribution is

\[
\boxed{
\frac7{10368(r-5)!}-\frac5{3888(r-4)!}
=\frac{21r-124}{31104(r-4)!}>0.
} \tag{6}
\]

For `r>=8`, the assumption `r>delta=7` covers every partition, so all remaining terms are positive. This proves `E_(r,r+7)>0` and completes (1).

However, **positivity of every group `A_(delta,k)` is false**. The complete excess-seven length-four group consists of

\[
(5,2,2,2),\quad(4,3,2,2),\quad(3,3,3,2).
\]

Its coefficient is exactly

\[
\boxed{A_{7,4}=\frac1{4320}+\frac1{1152}-\frac5{3888}
=-\frac{29}{155520}<0.} \tag{7}
\]

Thus (7) is an infinite-family obstruction to keeping the number of non-one parts fixed during cancellation. Formula (6) succeeds by transferring compensation between adjacent lengths.

## 6. A tempting extension of the excess-six replacement fails uniformly

The successful replacement `(3,3,3)` by `(2,3,4)` does not generalize to replacing `(p,p,p)` by `(p-1,p,p+1)` for odd primes `p>=5`.

Include `r-3` ones, with even `r>=4`, in both partitions; they have the same total `n=r+3(p-1)`. The negative triple has coefficient, before the common factor `1/(r-3)!`,

\[
T_p=\frac{p-(p-1)^3}{6p^3(p+1)}.
\]

For its proposed replacement, 2 divides both neighbors, while no odd prime divides both. Therefore its coefficient is

\[
U_p=\frac1{p(p^2-1)(p+1)
\prod_{\substack{\ell\mid p^2-1\\\ell\text{ odd prime}}}(\ell+1)}
\le\frac1{p(p^2-1)(p+1)}.
\]

For `p>=5`,

\[
(p-1)^3-p-p^2=p^2(p-4)+2p-1>0.
\]

Since `p^2-1>6`, it follows that

\[
T_p+U_p
<\frac1{p(p+1)}\left(-\frac16+\frac1{p^2-1}\right)<0. \tag{8}
\]

So this two-family replacement leaves a negative block for every odd prime at least five. More extensive compensation is necessary beyond the first strip.

## 7. Bounded audit and remaining barrier

`excess_group_probe.py` was declared in advance to inspect `delta=0..12` and stop at the first negative `A_(delta,k)`. It stopped at `(7,4)` after exactly 45 excess partitions. It also checked the manually derived six coefficients at excess six. Its exact rational output is retained in `excess_group_probe.json`; the range was not extended.

The uniform proof (1) rests on the prime-factor argument and exact two-family identities (5) and (6). The finite probe is supplementary and supplies no universal verdict beyond that proof.

The remaining full-target difficulty is compensation across the rest of the logarithmic components. The near-diagonal positive strip does not control low even orders, and the independently reproduced negative whole component at `(r,n)=(4,106)` prevents the use of order-by-order nonnegativity as a universal sufficient route. No lower bound for the full normalized catalogue expression is inferred here.

## Provenance

The exact normalization and moment definitions agree with the frozen [moment reduction](NONNEGATIVITY_REDUCTIONS.md). The new grouping and compensation identities above are derived explicitly from those definitions. This note makes no claim about priority or the historical status of the general sign question.

The bounded audit is [excess_group_probe.py](excess_group_probe.py), with [exact output](excess_group_probe.json). The separate root-owned fourth-order reproduction is [reproduce_fourth_order_106.py](reproduce_fourth_order_106.py), with [its exact output](reproduce_fourth_order_106.json); it is cited here without claiming another execution.
