# Exceptional indices in the Erdős 1013 ratio problem

Let $h(k)$ be the least number of vertices of a finite simple triangle-free graph of chromatic number exactly $k$. Work with $k\ge1$. For each fixed integer $m\ge1$, the exact hypothesis R2.H2 says that the set
$$
E_m=\{k\ge1:m h(k+1)>(m+1)h(k)\}
$$
is finite. The arguments below give a logarithmic upper bound on the number of such indices up to $K$. This is ordinary mathematical research. It has no Lean verification.

## Counting large jumps

Let $a(1),a(2),\ldots$ be positive and nondecreasing. Write $B_m(K)$ for the number of $1\le k\le K$ with $a(k+1)/a(k)>1+1/m$. The product of all ratios from 1 to $K$ is $a(K+1)/a(1)$. The $B_m(K)$ exceptional factors are each larger than $1+1/m$ and every remaining factor is at least one. Thus, including the case $B_m(K)=0$,
$$
 B_m(K)\le \frac{\log(a(K+1)/a(1))}{\log(1+1/m)}.
$$
In particular $a(k)\le Ck^d$ gives $B_m(K)=O_m(\log(K+1))$ for fixed $C,d,a(1)$. The graph argument for R2.H1 establishes $1\le k\le h(k)\le h(k+1)$. The elementary construction below gives $h(k)\le(4k)^6$. Since $h(1)=1$, we have, for $K\ge1$,
$$
 |E_m\cap[1,K]|\le \frac{6\log(4(K+1))}{\log(1+1/m)}.
$$
Every $E_m$ consequently has natural density zero. For each $\varepsilon>0$, choose $m$ with $1/m<\varepsilon$. The indices where the ratio differs from 1 by at least $\varepsilon$ belong to $E_m$. This gives convergence to 1 in natural density and gives $\liminf h(k+1)/h(k)=1$. Finiteness of each $E_m$ remains unresolved.

## A self-contained polynomial bound

Fix an integer $k\ge1$. Put $t=4k$, $N=t^6$, $p=t^{-4}$ and $s=N/(2k)$, a positive integer at least two. Use the random graph on $N$ vertices whose edges are independently present with probability $p$. If $T$ counts triangles, then
$$
 \mathbf E T={N\choose3}p^3\le N^3p^3/6=N/6.
$$
Markov's inequality gives $\Pr(T\ge N/2)\le1/3$. For any fixed $s$ vertices the probability of independence is $(1-p)^{\binom{s}{2}}$. There are at most $2^N$ choices, and
$$
 p{s\choose2}\ge ps^2/4
 =\frac{pN^2}{16 k^2}=N,
$$
since $s\ge2$ and $pN=t^2=16k^2$. A union bound gives probability at most $(2/e)^N$ that any independent set of size $s$ exists. Since $e>8/3$ and $N\ge4$, this is less than $(3/4)^4=81/256<1/3$. Hence some graph has fewer than $N/2$ triangles and independence number less than $s$.

Select one vertex from each original triangle and delete the union of the selected vertices. The remaining graph is triangle-free, retains more than $N/2$ vertices, and still has independence number less than $s$. A proper colouring with at most $k$ colours could cover fewer than $ks=N/2$ vertices. Its chromatic number therefore exceeds $k$. Add the remaining vertices one at a time in any order starting with the empty induced graph. The chromatic number starts at zero, ends above $k$, and rises by at most one per addition, so one induced subgraph has chromatic number exactly $k$. Its order is at most $N=(4k)^6$.

## Why the stronger growth estimates still leave exceptions

For $n\ge1$, let $g(n)=\lceil n^2\log(n+2)\rceil$, let $P(n)$ be the largest power of two at most $n$, and set
$$
 f(n)=n+\max\left(g(n),\left\lceil\tfrac32 g(P(n))\right\rceil\right).
$$
This is a strictly increasing positive integer sequence. Since $P(n)\le n$ and $g$ is nondecreasing,
$$
 1\le\liminf\frac{f(n)}{n^2\log n}\le\limsup\frac{f(n)}{n^2\log n}\le\tfrac32 .
$$
It even satisfies $f(2n)/f(n)\to4$. Indeed, $P(2n)=2P(n)$ and $g(2t)/g(t)\to4$. This holds separately for each of the two entries of the maximum, as $P(n)\to\infty$. Multiplication by a common limiting factor commutes asymptotically with the maximum of positive entries, and the additive linear terms are negligible.

For $q=2^j$, however, $P(q-1)=q/2$ and $g(q-1)/g(q/2)\to4$. The maximum defining $f(q-1)$ thus eventually equals $g(q-1)$. The maximum at $q$ is $\lceil3g(q)/2\rceil$, and $g(q)/g(q-1)\to1$. Consequently $f(q)/f(q-1)\to3/2$. In particular infinitely many indices violate the upper-ratio condition for $m=3$. This is a numerical countermodel to deriving R2.H2 from monotonicity and two-sided growth estimates or even from those estimates plus a dyadic ratio law. It makes no claim about jumps in the actual graph sequence.

The owner source states the asymptotic lower and upper conjecture variants with constants $1/2$ and $2$. The displayed countermodel satisfies these numerical bounds with room to spare. The simple probabilistic argument above supplies the weaker polynomial envelope actually used in the counting proof independently of either variant.

## Owner source

The exact statement is in `reductions/Erdos1013.erdos_1013.parts.ii.R2.lean`, blob `e7be8de4faaf2eb62839ea36be8fc5ea1207e753` on `tharunekam/open-math-agents` at commit `5423aebc6b1bd7f48c02bf689f5229deb2aee08b`. The sibling lower/upper reductions have blobs `2443ee56a720929439ce3893332af95d8a1b320a` and `7257c87f691cba41038fd605656f923444cb0886`. The accompanying H1 proof manifest records the existing graph witnesses and vertex-truncation sources used for weak monotonicity.
