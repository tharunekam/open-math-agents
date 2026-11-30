# A pointwise bound cannot control the full A086811 divisor sum

For \(M_n=n\prod_{p\le n}p\), put \(f_n(d)=[x^n](C_d+C_d^{-1})\), where \(C_d=\Phi_d\) for \(d>1\) and \(C_1=1-x\). One term in the unnormalized target is \(f_n(d)/d\). The following application of cyclotomic coefficient growth gives an obstruction to controlling each such term separately. No novelty is claimed for height growth or its underlying method. This argument supplies no sign for the full sum.

**Proposition.** For every fixed \(A>0\) there are arbitrarily large squarefree \(d\) and integers \(d\le n<2d\) with \(d\mid M_n\) and \(f_n(d)<-d^A\).

**Proof.** Fix an even integer \(k\) and an odd integer \(h\) with \(1\le h<k\). For an integer \(L\) tending to infinity, use Bertrand's postulate in each of the \(k\) disjoint intervals \((2^iL,2^{i+1}L)\), \(0\le i<k\). Choose one prime from each and let \(d\) be their product. Hence \(L^k<d\le 2^{k^2}L^k\). Set \(r=\exp(-L^{-h})\). A divisor \(u\) formed from \(i\) of the primes is comparable with \(L^i\), with upper and lower constants depending only on \(k\). For \(i<h\), the identity \(1-\exp(-t)=t(1+O(t))\) as \(t\to0\) gives
\[
\log(1-r^u)=(i-h)\log L+O_k(1).
\]
For \(i\ge h\), \(uL^{-h}\ge1\), hence \(\log(1-e^{-uL^{-h}})\) is bounded. The squarefree divisor product for \(\Phi_d\) gives
\[
\log\Phi_d(r)=
\sum_{i<h}(-1)^{k-i}\binom{k}{i}(i-h)\log L+O_k(1)
=-H\log L+O_k(1),\qquad H=\binom{k-2}{h-1}.
\]
Indeed, \(\sum_{i<h}(-1)^i\binom{k}{i}(h-i)=[z^{h-1}](1-z)^{k-2}=H\), since \(h\) is odd. In particular \(1/\Phi_d(r)\ge c_k L^H\) for some positive \(c_k\).

Since \(\Phi_d\) divides \(1-x^d\) up to a unit, the polynomial \(Q_d=(1-x^d)/\Phi_d\) has degree \(d-\varphi(d)<d\). Writing \(Q_d=\sum_{j=0}^{d-1}b_jx^j\), the identity
\[
1/\Phi_d(x)=Q_d(x)\sum_{m\ge0}x^{md}
\]
shows that \(b_0,\ldots,b_{d-1}\) form a period of the reciprocal coefficients from degree zero. Also \(Q_d(1)=0\), since \(1\) is not a root of \(\Phi_d\), so \(\sum_j b_j=0\). The positive weighted average \((1-r)/\Phi_d(r)=(1-r)\sum_{t\ge0}b_{t\bmod d}r^t\) is bounded above by \(B=\max_j b_j\). As \(1-r\) is comparable to \(L^{-h}\), \(B\ge c'_k L^{H-h}\).

The other \(d-1\) entries of the period sum to \(-B\) after removing one maximizing entry. Some \(b_j\) is therefore at most \(-B/(d-1)\le-c''_k L^{H-h-k}\). Take \(n=d+j\). The polynomial part \(\Phi_d\) has degree less than \(n\), so \(f_n(d)=b_j\). Every prime of \(d\) is at most \(n\), and \(d\) is squarefree, hence \(d\mid M_n\).

Choose \(k=4m,\ h=2m-1\). Then \(H=\binom{4m-2}{2m-2}\) grows faster than any linear function of \(k\). For \(m\) sufficiently large \(H-h-k>Ak\). The bound on \(d\) now gives \(f_n(d)<-d^A\) for sufficiently large \(L\). For example, \(k=12,\ h=5\) gives \(H=210\) and \(H-h-k=193>16k\). ∎

The normalized term \(f_n(d)/(2dD_n)\), with \(D_n=\prod_{p\le n}(1+1/p)\), can also be more negative than any prescribed polynomial in \(n\) along suitable \((n,d)\). This follows by increasing \(A\) in the proposition, using \(d\le n<2d\) and \(D_n\le\prod_{i=2}^n(1+1/i)=(n+1)/2\). The sign conjecture concerns cancellation among all divisors, which this argument does not estimate.

## A global character criterion and its obstruction

Lift the divisor weights to the cyclic group of order \(M_n\) by assigning each element of order \(d\) mass \(1/(d\varphi(d))\). There are \(\varphi(d)\) such elements. The Fourier transform of this measure at a character indexed by \(u\) is \(\sum_{d\mid M_n} c_d(u)/(d\varphi(d))\), where \(c_d\) is the Ramanujan sum. For \(p^e\parallel M_n\), its local factor is
\[
\sum_{j=0}^{\min(a,e)}p^{-j}-
\frac{\mathbf1_{a<e}}{p^{a+1}(p-1)},\qquad a=v_p(u),
\]
with \(a=\infty\) if \(u=0\). This follows from the prime-power Ramanujan formula and is strictly positive. Consequently a real positive-definite minorant \(g\) of the class function \(x\mapsto f_n(\operatorname{ord}x)\) would imply nonnegativity of its weighted mean by finite Fourier inversion.

Such a minorant already fails at \(n=7\). At \(d=105\mid M_7\),
\[
\Phi_{105}(x)\equiv(1-x^3)(1-x^5)(1-x^7)/(1-x)\pmod{x^8}.
\]
The degree-seven coefficient here is \(-2\). The reciprocal has degree-seven coefficient zero, since the numbers of partitions of seven and six using parts \(3,5,7\) are both one. Thus \(f_7(105)=-2\), whereas \(f_7(1)=1\). Every real positive-definite \(g\) satisfies \(|g(x)|\le g(1)\), so a minorant cannot take the necessary values at the identity and order 105. The proposition extends this obstruction to any fixed polynomial scaling in \(d\) of positive magnitude normalized to one at \(d=1\). Averaging in advance or compensating between divisor classes could still give a different representation.
