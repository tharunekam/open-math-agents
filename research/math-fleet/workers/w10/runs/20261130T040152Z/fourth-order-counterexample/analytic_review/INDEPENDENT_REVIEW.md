# Independent review: negative complete fourth-order group at degree 106

**Reviewer role:** Independent mathematical and arithmetic reviewer  
**Date:** 2026-11-30 UTC  
**Repository scope:** `tharunekam/open-math-agents`  
**Verdict:** Confirmed. The complete normalized fourth-order group \(E_{4,106}\) is strictly negative. This refutes the proposed sufficient condition that every even-order group is nonnegative. It is not a counterexample to nonnegativity of their full sum.

## 1. Scope and immutable mathematical input

The definitions and normalization were read from the immutable same-repository note:

- Commit: `73d94c27c5b29b2a1b3be86110e3b24dc54e4656`.
- Path: `research/math-fleet/workers/w07/runs/20261130T035513Z/math/NONNEGATIVITY_REDUCTIONS.md`.
- Git blob: `9a7923b33cea52fc5e7e2dd0f355cbb2a6599c65`.
- [Public source](https://github.com/tharunekam/open-math-agents/blob/73d94c27c5b29b2a1b3be86110e3b24dc54e4656/research/math-fleet/workers/w07/runs/20261130T035513Z/math/NONNEGATIVITY_REDUCTIONS.md).

The review covers the degree-106 value, the normalization connecting it to the proposed positivity condition, the integer enclosure, the all-even scaling identity, and the two-pair block obstruction. The independent computations do not use the original closed minimum-valuation formula for the local fourth moments.

The completed prose artifacts `COUNTEREXAMPLE.md` and `PAIR_BLOCK_OBSTRUCTION.md` were also read in full. Their statements, exact values, normalizations, and stated limitations agree with this review. Their exact hashes are recorded below. The local `INPUT_REDUCTION.md` copy was checked to have the same Git blob identifier as the immutable source above.

## 2. Formula and normalization audit

For \(n\ge2\), define

\[
M_n=n\prod_{p\le n}p,\qquad
D_n=\prod_{p\le n}(1+1/p),\qquad
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)}.
\]

The defining Ramanujan sum is

\[
c_d(k)=\sum_{j\mid(d,k)}j\mu(d/j).
\]

Expanding the logarithm gives

\[
\log C_d(x)=-\sum_{k\ge1}\frac{c_d(k)}k x^k.
\]

Hence the fourth-order contribution is exactly

\[
E_{4,n}
=\frac1{24D_n}\sum_{d\mid M_n}\frac1d
\sum_{\substack{k_1+k_2+k_3+k_4=n\\k_i>0}}
\frac{\prod_{i=1}^4c_d(k_i)}{k_1k_2k_3k_4}.
\]

The fourth power removes the logarithm's minus sign. The factor \(24=4!\) is essential and was included in every independently computed ordered-composition contribution.

Multiplicativity in the divisor index gives the exact local-product formula used by the independent verifier:

\[
J_4(k_1,k_2,k_3,k_4)=
\prod_{p\le n}
\frac{
\displaystyle\sum_{v=0}^{v_p(n)+1}
p^{-v}\prod_{i=1}^4c_{p^v}(k_i)}
{1+1/p}.
\]

Each prime-power value was evaluated from its defining divisor sum:

\[
c_{p^v}(k)
=\sum_{\substack{0\le j\le v\\p^j\mid k}}
p^j\mu(p^{v-j}),
\]

with \(\mu(1)=1\), \(\mu(p)=-1\), and \(\mu(p^a)=0\) for \(a\ge2\). The verifier did not substitute the previously derived closed formula \(K_{p,4}(a,s)\).

At \(n=106=2\cdot53\), the exponents in \(M_n\) are \(2\) at primes \(2\) and \(53\), and \(1\) at the other 25 primes through \(106\). All 27 primes were included in each mixed moment. There is no truncation of the actual divisor sum in this implementation.

Grouping ordered compositions by their unordered partition gives the equivalent weight \(1/z_\lambda\): a partition with multiplicities \(m_j\) occurs \(4!/\prod m_j!\) times, which cancels the \(4!\) and leaves \(z_\lambda=\prod j^{m_j}m_j!\). Thus the independently computed ordered sum is the same complete group as the original partition sum.

The original normalized average is \(e_n=\sum_{r\text{ even}}E_{r,n}\), and its unnormalized value is \(b(n,q)=nQ_n e_n\), where \(Q_n=\prod_{p\le n}(p+1)>0\). The identity uses \(n\ge2\), a prime \(q>n\), and \(q\nmid M_n\); the last condition is automatic here. The exceptional polynomial \(C_1=1-x=-\Phi_1\) changes only degrees \(0,1\), so it causes no discrepancy at degree \(106\).

## 3. Independent complete computation

`verify_degree106.py` enumerated all

\[
\binom{105}{3}=187460
\]

ordered positive four-part compositions of 106. Sorting was used only to cache symmetric mixed moments; all ordered contributions, each with denominator \(24k_1k_2k_3k_4\), were included.

The computation found:

| Quantity | Independently verified value |
| --- | ---: |
| Ordered compositions | 187460 |
| Positive ordered contributions | 139408 |
| Negative ordered contributions | 48052 |
| Distinct partitions | 8505 |
| Negative partition contributions | 2288 |

The exact reduced fraction is specified by the following numerator and denominator:

```text
numerator   = -795980688003721797219361125442100656127118237094876034660696202765136692072899
denominator = 362323737671952045531017870469653322530394732933561028386350544445361995776000000
```

This agrees exactly with the original probe. The independently accumulated positive subtotal, negative subtotal, partition count, and negative-partition count also agree. The sign is negative by exact integer arithmetic, without a numerical tolerance.

This review verifies degree 106 specifically. It does not independently establish that 106 is the first negative degree.

## 4. Independent integer sign enclosure

A separate supplement, `verify_structure_and_certificate.py`, enumerated ordered compositions by choosing three cut positions among \(1,\ldots,n-1\). It aggregated these contributions into partitions, again using direct prime-power Ramanujan sums.

For each rational partition contribution \(t_\lambda\), it computed

\[
L_\lambda=\lfloor10^9t_\lambda\rfloor,\qquad
U_\lambda=\lceil10^9t_\lambda\rceil
\]

using integer `divmod`: the floor is the quotient, and the ceiling is that quotient plus one exactly when the remainder is nonzero. This correctly handles negative terms.

The independent totals are

\[
\sum_\lambda L_\lambda=-2200776,\qquad
\sum_\lambda U_\lambda=-2192271.
\]

Consequently,

\[
-\frac{2200776}{10^9}
\le E_{4,106}
\le-\frac{2192271}{10^9}<0.
\]

All 26 certificate buckets indexed by the smallest part also match the original certificate. The exact rational value is approximately \(-0.002196877005956487\); this approximation is descriptive only and is not used for the sign certificate.

## 5. Structural all-even block identity

Let \(r\ge2\) be even and let \(m\ge r\) be odd. Consider a length-\(r\) partition \(\lambda\) of \(m\). The number \(s\) of odd parts is odd, because their sum is odd.

At prime 2, the normalized local moment for \(\lambda\) is obtained directly from the exponents \(0,1\):

\[
\frac{1+(-1)^s/2}{1+1/2}=\frac13.
\]

For \(2\lambda\), the exponents \(0,1,2\) contribute \(1\), \(1/2\), and \(-2^{r-2}\), respectively. Indeed \(c_2(2k)=1\), while \(c_4(2k)\) equals \(-2\) for odd \(k\) and \(2\) for even \(k\). The local factor is therefore

\[
\frac{1+1/2-2^{r-2}}{1+1/2}
=\frac{3-2^{r-1}}3.
\]

Every odd-prime factor is unchanged by doubling. Primes newly present between \(m\) and \(2m\) divide none of the original parts or their doubles and contribute the normalized factor 1. Finally, \(z_{2\lambda}=2^r z_\lambda\). This proves the exact identity

\[
\sum_{\substack{\lambda\vdash2m\\\ell(\lambda)=r\\
                 \text{all parts even}}}
\frac{J_r(\lambda)}{z_\lambda}
=\frac{3-2^{r-1}}{2^r}E_{r,m}.
\]

If \(m<r\), both partition sets are empty: the doubled partitions would require total at least \(2r>2m\). With the stated convention \(E_{r,m}=0\) in that case, the same identity holds. Thus the main note's formulation for every odd \(m>0\) and even \(r\ge2\) is valid, including the empty cases.

For \(r=4,m=53\), the multiplier is \(-5/16\). The independent supplement computed \(E_{4,53}\) by all \(\binom{52}{3}=22100\) ordered compositions and verified the scaling separately for each of its 1089 partitions. The exact values are

\[
E_{4,53}
=\frac{3772035257404378841749155782770267769}
{160853807252856790387696512846274560000}>0,
\]

\[
\text{all-even block}
=-\frac{3772035257404378841749155782770267769}
{514732183209141729240628841108078592000}.
\]

The remaining partitions contribute a strictly positive amount. Numerically, the all-even block is approximately \(-0.007328151183179\), and its complement is approximately \(0.005131274177223\). The negative block therefore outweighs the complement. Both the exact complement and the exact block match `COUNTEREXAMPLE_106.json`.

## 6. Independent confirmation of the two-pair obstruction

The two-pair convolution kernel is

\[
T(k,l)=\sum_{\substack{a+b=k\\c+d=l\\a,b,c,d>0}}
\frac{J_4(a,b,c,d)}{abcd}.
\]

The independent calculation also confirmed \(T(4,6)=-17/216\). A short exact derivation uses

\[
A_d(4)=\frac23c_d(1)c_d(3)+\frac14c_d(2)^2,\qquad
A_d(6)=\frac25c_d(1)c_d(5)+\frac14c_d(2)c_d(4)+\frac19c_d(3)^2.
\]

The six required moments and their multiplying coefficients are:

| Partition | \(J_4\) | Coefficient in \(A_d(4)A_d(6)\) |
| --- | ---: | ---: |
| \((1,1,3,5)\) | \(1/24\) | \(4/15\) |
| \((1,2,3,4)\) | \(1/4\) | \(1/6\) |
| \((1,3,3,3)\) | \(-5/4\) | \(2/27\) |
| \((1,2,2,5)\) | \(1/6\) | \(1/10\) |
| \((2,2,2,4)\) | \(-5/3\) | \(1/16\) |
| \((2,2,3,3)\) | \(7/4\) | \(1/36\) |

Their weighted sum is

\[
\frac1{90}+\frac1{24}-\frac5{54}+\frac1{60}-\frac5{48}+\frac7{144}
=-\frac{17}{216}.
\]

This blocks entrywise positivity of that pair kernel. It is separate from, and weaker than, the new negative complete fourth-order group.

## 7. Evidence and preservation

The following reviewed original inputs were not modified:

| File | SHA-256 |
| --- | --- |
| `probe_fourth.py` | `7f10c41a9820922f762dfd7c74ff7fa73aa307b2700762f9690070a71b147d9f` |
| `FOURTH_PROBE.json` | `51dae9b022471e9dbbdb06de095536f5a3066df94c4f18d2544caa657ae79f86` |
| `certify_106.py` | `3ed1a4edbd946009c25e6d1ae14722d52fbb10f1433871c43a07901b5038ddeb` |
| `COUNTEREXAMPLE_106.json` | `c0027a6f8c40b34f2b08e53e91c0f8d25786bf46206b7e29f4764059ba2fafe9` |
| `COUNTEREXAMPLE.md` | `d531a82b1ef38e2fffb507462b8d66616d9e151eb23878311f910a099a5e07ce` |
| `PAIR_BLOCK_OBSTRUCTION.md` | `915823bcda43755821a4dc314c6a98455d8627701b6e6831b30eda111ff4fcc9` |

The independent evidence in this directory is:

| File | SHA-256 |
| --- | --- |
| `verify_degree106.py` | `249f5ce0f59890badfa5f16af8eb7b16081f49921b125dce14c316000482502f` |
| `INDEPENDENT_DEGREE106.json` | `bc1c4915c397f8ed79cb2f8f811a48e4d26f0045a0ec86f9cca2c323ab0dfb2a` |
| `verify_structure_and_certificate.py` | `890a12e8589a58376e70b6175ad8ba9b06d15ca0651b424fd5cc8845d182fa1d` |
| `INDEPENDENT_CERTIFICATE.json` | `6c428e238c55643c0f872157a91ccd756c29ae24bf86f5d444e00b7437758664` |

Both scripts use only Python's standard library and exact rational or integer arithmetic for mathematical computations. The first result records elapsed execution time, which has no mathematical role. The supplement shares the direct prime-power Ramanujan implementation with the first independent verifier; neither imports the original probe.

## 8. Precise conclusion

The claim \(E_{r,n}\ge0\) for every even \(r\) and every eligible \(n\) is false, since its case \(r=4,n=106\) is negative. A proof of the original full nonnegativity claim must allow cancellation between different even orders, or use another decomposition.

No full value \(e_{106}\) or \(b(106,q)\) was computed in this review. Their sign is not inferred from one negative group. These calculations and the structural argument are not Lean-verified, and no mathematical novelty claim is made.
