# Summing all even orders does not make the all-even-part block positive

**Role:** Independent mathematical and arithmetic reviewer  
**Date:** 2026-11-30 UTC  
**Repository scope:** `tharunekam/open-math-agents`

**Result.** At degree \(14\), the contribution of all partitions whose parts are even, summed over every even order, is

\[
\boxed{-\frac{25}{9216}<0.}
\]

Thus summing across orders within this dilation block does not establish its nonnegativity. The natural comparison \(F_m(1)\le6F_m(1/2)\) fails already at \(m=7\). Neither assertion concerns the sign of the complete average after including the other partitions.

## Definitions

Use the normalized mixed moments from the immutable same-repository [nonnegativity reduction](https://github.com/tharunekam/open-math-agents/blob/73d94c27c5b29b2a1b3be86110e3b24dc54e4656/research/math-fleet/workers/w07/runs/20261130T035513Z/math/NONNEGATIVITY_REDUCTIONS.md), Git blob `9a7923b33cea52fc5e7e2dd0f355cbb2a6599c65`:

\[
M_n=n\prod_{p\le n}p,\quad D_n=\prod_{p\le n}(1+1/p),\quad
J_r(k_1,\ldots,k_r)=\frac1{D_n}\sum_{d\mid M_n}\frac{\prod_i c_d(k_i)}d,
\]

where \(k_i>0\), \(\sum k_i=n\), and
\[
c_d(k)=\sum_{j\mid\gcd(d,k)}j\mu(d/j).
\]

For even \(r\ge2\), put
\[
E_{r,n}=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)=r}}
\frac{J_r(\lambda)}{z_\lambda},\qquad
z_\lambda=\prod_j j^{m_j}m_j!,\qquad
F_n(t)=\sum_{\substack{2\le r\le n\\r\text{ even}}}E_{r,n}t^r.
\]

All sums here are finite. The full normalized coefficient is \(F_n(1)\).

## An explicit seven-partition calculation

There are exactly seven partitions of 7 having positive even length. Their moments and contributions are:

| Partition of 7 | Order \(r\) | \(J_r\) | \(z_\lambda\) | \(J_r/z_\lambda\) |
| --- | ---: | ---: | ---: | ---: |
| \((1,6)\) | 2 | \(1/12\) | 6 | \(1/72\) |
| \((2,5)\) | 2 | \(1/18\) | 10 | \(1/180\) |
| \((3,4)\) | 2 | \(1/12\) | 12 | \(1/144\) |
| \((1,1,1,4)\) | 4 | \(1/3\) | 24 | \(1/72\) |
| \((1,1,2,3)\) | 4 | \(1/12\) | 12 | \(1/144\) |
| \((1,2,2,2)\) | 4 | \(1/3\) | 48 | \(1/144\) |
| \((1,1,1,1,1,2)\) | 6 | \(1/3\) | 240 | \(1/720\) |

These small moments follow directly by multiplying the prime-power divisor sums. For example, \((1,6)\) has local factors \(1/3\) at 2 and \(1/4\) at 3, with all others equal to 1. The partition \((1,1,2,3)\) has the same two nontrivial factors. For \((1,2,2,2)\), only the local factor \(1/3\) at 2 is nontrivial.

Summing the rows by order gives

\[
\boxed{F_7(t)=\frac{19}{720}t^2+\frac1{36}t^4+\frac1{720}t^6.}
\]

In particular,

\[
F_7(1)=\frac1{18},\qquad
F_7(1/2)=\frac{77}{9216}.
\]

## The complete dilation block at degree 14

For an even-length partition of an odd integer \(m\), the number of odd parts is odd. In the normalized local moment at 2, doubling every part changes the factor

\[
\frac13
\quad\text{to}\quad
\frac{3-2^{r-1}}3.
\]

One can see this directly: before doubling, the prime-power contributions are \(1-1/2\); afterwards they are \(1+1/2-2^{r-2}\). Both are divided by \(1+1/2\). Odd-prime factors are unchanged, and doubling changes \(z_\lambda\) to \(2^r z_\lambda\). Thus the contribution of the whole all-even-part block is

\[
B_{2m}(t)
=\sum_{r\text{ even}}\frac{3-2^{r-1}}{2^r}E_{r,m}t^r
=3F_m(t/2)-\frac12F_m(t).
\]

At \(m=7,t=1\), its three order contributions are

\[
\frac{19}{2880},\qquad
-\frac5{576},\qquad
-\frac{29}{46080}.
\]

Their sum is

\[
B_{14}(1)
=\frac{19}{2880}-\frac5{576}-\frac{29}{46080}
=-\frac{25}{9216}.
\]

Equivalently,

\[
F_7(1)-6F_7(1/2)=\frac{25}{4608}>0.
\]

The positive scaling to the original coefficient is
\[
14\prod_{p\le14}(p+1)=1354752,
\]
so the same block contributes the integer \(-3675\) in that scale. The complement was not evaluated here.

## Independent exact verification

The accompanying standard-library Python script performed one targeted calculation. It enumerated all ordered compositions of 7 of lengths 2, 4, and 6: respectively 6, 20, and 6 compositions. For each, it computed both its degree-7 contribution and its doubled degree-14 contribution directly from

\[
\prod_{p\le n}\left[\frac1{1+1/p}
\sum_{v=0}^{v_p(n)+1}\frac1{p^v}
\prod_i\left(
\sum_{\substack{0\le j\le v\\p^j\mid k_i}}
p^j\mu(p^{v-j})
\right)\right].
\]

Each ordered term was divided by \(r!\prod k_i\). The script did not use the closed local minimum-valuation formula or assume the dilation identity when calculating the doubled terms; those were checked afterwards. It reproduces all seven table rows, all three order subtotals, both evaluations of \(F_7\), and the exact negative block.

| Artifact | SHA-256 |
| --- | --- |
| `verify_degree14_block.py` | `c77277794bab78a2143cf67b43b1df35eab39b33fd85164e994d9d7dcf4fe21c` |
| `DEGREE14_BLOCK.json` | `579268ca949af4f82bad569fb8fc5f8a16914b95a2cf1a50d3b033c26686c9f3` |

No degree scan or floating-point calculation was performed. No frozen source was modified. This is an ordinary mathematical argument with exact arithmetic verification, not a Lean-checked result.

## Consequence

The full all-even-part block can be negative even after all its even orders have been combined. Therefore a nonnegativity proof cannot treat this dilation block as a nonnegative summand, nor use the proposed scale comparison uniformly in odd degree. The sign of the complete average \(F_{14}(1)\) is not inferred here.
