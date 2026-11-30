# A rising normalized threshold with infinitely many ratio jumps

For $n\ge1$, let $P(n)$ be the largest power of two at most $n$, let $b(n)=n\log(n+2)$, and put
$$
 B(n)=\max\left(\lceil b(n)\rceil,\left\lceil\frac32 b(P(n))\right\rceil\right),\qquad f(n)=nB(n)+n^2.
$$
Both entries of the maximum are nondecreasing. Therefore $f(n)/n=B(n)+n$ increases strictly. Also $f(n+1)-f(n)\ge B(n)+2n+1\ge f(n)/n+1$ and this gives the integer lower increment $n+1$. Also $b(n)\le B(n)\le3b(n)/2+1$. The additional quadratic term is $o(n^2\log n)$. These observations bound $f(n)/(n^2\log n)$ between $1-o(1)$ and $3/2+o(1)$.

Since $P(2n)=2P(n)$ and $b(2x)/b(x)\to2$, both entries of the maximum defining $B(2n)$ are asymptotic to twice their respective entries at $n$. Ceilings have relative error tending to zero. Since $n^2=o(nB(n))$, this still gives $f(2n)/f(n)\to4$.

If $q=2^j$, then $P(q-1)=q/2$ and $b(q-1)/b(q/2)\to2$. Hence $B(q-1)=\lceil b(q-1)\rceil$ for all large $j$, whereas $B(q)=\lceil 3b(q)/2\rceil$. This gives $f(q)/f(q-1)\to3/2$. At all other adjacent pairs $P(n+1)=P(n)$, so the second entry of the maximum is unchanged. The first entry rises by a multiplicative factor tending to one, uniformly along these indices. Consequently $f(n+1)/f(n)\to1$ along the non-jump indices. In particular the overall limit superior is $3/2$, and $f(n+1)\le 2 f(n)+1$ eventually.

The example satisfies normalized monotonicity, both increments $f(n+1)-f(n)\ge n+1$ and $f(n+1)-f(n)\ge1+f(n)/n$, two-sided quadratic-logarithmic growth, asymptotic quadrupling, and the eventual Mycielski upper increment bound. Its jumps show that these numerical restrictions alone do not imply the part-ii ratio limit. It is an abstract sequence and no graph realization is asserted.
