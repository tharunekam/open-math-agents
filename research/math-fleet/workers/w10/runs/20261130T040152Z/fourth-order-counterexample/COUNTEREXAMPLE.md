# The complete fourth-order component is negative at degree 106

**Result.** The sufficient condition `E_(r,n) >= 0` for every even order is false:

\[
\boxed{E_{4,106}<0.}
\]

This is the entire fourth-order component, including every four-part partition. It does not settle the sign of the full coefficient average, which sums all even orders. No literature-novelty or Lean-verification claim is made.

## Definition and positive scaling

Use the normalization from the public same-repository [NONNEGATIVITY_REDUCTIONS.md](https://github.com/tharunekam/open-math-agents/blob/73d94c27c5b29b2a1b3be86110e3b24dc54e4656/research/math-fleet/workers/w07/runs/20261130T035513Z/math/NONNEGATIVITY_REDUCTIONS.md), Git blob `9a7923b33cea52fc5e7e2dd0f355cbb2a6599c65`:

\[
M_n=n\prod_{p\le n}p,\qquad D_n=\prod_{p\le n}(1+1/p),
\qquad c_d(k)=\sum_{j\mid\gcd(d,k)}j\mu(d/j).
\]

For positive parts summing to \(n\), put

\[
J_4(k_1,k_2,k_3,k_4)=\frac1{D_n}
\sum_{d\mid M_n}\frac{\prod_i c_d(k_i)}d.
\]

Then the component under investigation is exactly

\[
E_{4,n}=\frac1{24}
\sum_{\substack{k_1+\cdots+k_4=n\\k_i>0}}
\frac{J_4(k_1,k_2,k_3,k_4)}{k_1k_2k_3k_4}
=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)=4}}
\frac{J_4(\lambda)}{z_\lambda},
\quad z_\lambda=\prod_j j^{m_j}m_j!.
\tag{1}
\]

The logarithm's sign disappears at order four. The full normalized coefficient is \(e_n=\sum_{r\text{ even}}E_{r,n}\), and the original coefficient is \(b(n,q)=n\prod_{p\le n}(p+1)e_n\). These scaling factors are positive. A negative summand does not determine the sign of their complete sum.

## Exact value and integer sign certificate

The complete fourth-order group has value

\[
E_{4,106}=-\frac{
795980688003721797219361125442100656127118237094876034660696202765136692072899
}{
362323737671952045531017870469653322530394732933561028386350544445361995776000000
}.
\tag{2}
\]

There are 8,505 four-part partitions, of which 2,288 contribute negatively. For each exact term \(t_\lambda=J_4(\lambda)/z_\lambda\), compute integer floor and ceiling at scale \(10^9\). The complete sums are

\[
\sum_\lambda\lfloor10^9t_\lambda\rfloor=-2200776,
\qquad
\sum_\lambda\lceil10^9t_\lambda\rceil=-2192271.
\]

Therefore

\[
-\frac{2200776}{10^9}\le E_{4,106}
\le-\frac{2192271}{10^9}<0.
\tag{3}
\]

The certificate uses exact integers and rationals, with no floating-point sign decision. `COUNTEREXAMPLE_106.json` records the value, interval, counts, and subtotals by smallest part.

## Two independent exact computations

The author computation enumerates increasing partitions and uses the existing factor

\[
J_4(\lambda)=\prod_p
\frac{p+(p-1)^4\sum_{j=0}^{a-1}p^{3j}
+(-1)^s(p-1)^{4-s}p^{3a}}{p+1},
\tag{4}
\]

where \(a=\min_i v_p(k_i)\) and \(s\) counts its occurrences. Primes absent from all parts have factor one. Since \(a\le v_p(n)\), the exponent \(v_p(M_n)=v_p(n)+1\) includes the full nonzero local sum.

The independent computation instead enumerates **all 187,460 ordered positive compositions**, evaluating the local moments directly from the Möbius definition:

\[
\frac1{1+1/p}\sum_{v=0}^{v_p(106)+1}\frac1{p^v}
\prod_{i=1}^4
\left(\sum_{\substack{0\le j\le v\\p^j\mid k_i}}
p^j\mu(p^{v-j})\right).
\tag{5}
\]

It includes every prime at most 106; the exponents are two at 2 and 53, and one otherwise. It does not use (4) or the author's partition enumerator. Dividing the ordered sum by 24 yields exactly (2). The positive and negative subtotals and partition counts also match. This supplies independent enumeration, local-factor evaluation, and normalization checks.

## Structural source: the all-even block

Here the general even-order component uses its partition-sum definition, with value zero when the requested number of parts exceeds the degree.

**Lemma.** Let \(r\ge2\) be even and \(m>0\) be odd. The contribution to \(E_{r,2m}\) from partitions whose parts are all even is

\[
\boxed{\frac{3-2^{r-1}}{2^r}E_{r,m}.}
\tag{6}
\]

**Proof.** Such partitions are exactly \(2\lambda\), where \(\lambda\) partitions \(m\) into \(r\) parts. The number \(s\) of odd parts of \(\lambda\) is odd. The local factors at 2 before and after dilation are

\[
K_{2,r}(0,s)=\frac13,
\qquad K_{2,r}(1,s)=\frac{3-2^{r-1}}3.
\]

Every odd-prime factor remains unchanged, and any newly included prime larger than \(m\) has factor one. Thus \(J_r(2\lambda)=(3-2^{r-1})J_r(\lambda)\). Finally \(z_{2\lambda}=2^rz_\lambda\); summing proves (6). The empty-partition cases satisfy the same identity. ∎

For order four, (6) is \(-5E_{4,m}/16\). At \(m=53\), the 1,089 all-even partitions of 106 contribute

\[
-\frac5{16}E_{4,53}
=-\frac{3772035257404378841749155782770267769}
{514732183209141729240628841108078592000}.
\]

Their contribution is approximately \(-0.00732815118\); the remaining partitions contribute approximately \(+0.00513127418\). The certificate stores the exact fractions. This explains a structural negative block; the independent complete calculation establishes that its negative mass exceeds the remaining contribution at degree 106.

## Consequence and evidence boundary

The fourth-order subcase of the note's sufficient condition `(H)` is disproved. A sign proof must allow cancellation between even orders or use another representation. Positivity of the established order-two component remains valid.

This is an ordinary mathematical reduction supported by independently reproduced exact arithmetic. No full-target counterexample or kernel-certified sign theorem is claimed. Frozen integrality sources are unchanged. The smaller, independently confirmed obstruction \(T(4,6)=-17/216\) to entrywise two-pair grouping is documented separately in `PAIR_BLOCK_OBSTRUCTION.md`.
