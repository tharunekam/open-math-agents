# Independent review of large negative canonical divisor contributions

**Verdict.** The proposition and character-minorant obstruction in NEGATIVE_SINGLE_DIVISORS.md (SHA-256 26aa41cc63ef272dfe81572082bad8d7b6edee8e241488cb30dc31856f6fb181) pass ordinary mathematical review. The following argument also shows that a complete dyadic divisor pair can have a superpolynomially negative sum. Neither conclusion determines the sign of the full canonical average. No Lean check or historical priority claim is made.

## Quantifiers, uniformity and signs

Fix the desired exponent first, then choose the even \(k\) and odd \(1\le h<k\). For \(L\ge2\) each interval \((2^iL,2^{i+1}L)\) contains a prime, and the open intervals give distinct odd primes. A product \(u\) of \(i\) of them satisfies \(L^i\le u\le 2^{k^2}L^i\), uniformly over the prime choices and all subsets. With \(r=e^{-L^{-h}}\), for \(i<h\) the estimate \(\log(1-e^{-t})=\log t+O(t)\) applies uniformly to \(t=uL^{-h}\). It yields \((i-h)\log L+O_k(1)\). For \(i\ge h\), \(t\ge1\) and \(\log(1-e^{-t})\) lies between \(\log(1-e^{-1})\) and zero. Summing \(2^k\) terms preserves an \(O_k(1)\) error; uniformity in growing \(k\) is unnecessary.

The coefficient of \(z^{h-1}\) in \((1-z)^k/(1-z)^2\) is \(\sum_{i<h}(-1)^i\binom{k}{i}(h-i)=(-1)^{h-1}\binom{k-2}{h-1}\). The parity assumptions therefore give \(\log\Phi_d(r)=-H\log L+O_k(1)\), \(H=\binom{k-2}{h-1}\). In particular \(1/\Phi_d(r)\gg_k L^H\). The choice \(k=4m,\ h=2m-1\) makes \(H/k\) arbitrarily large. For example \(H=\binom{10}{4}=210\) at \(k=12,h=5\).

Write \(Q_d=(1-x^d)/\Phi_d(x)=\sum_{j=0}^{d-1}b_jx^j\), padding with zeros. The degree is \(D=d-\varphi(d)<d\); the reciprocal series repeats this coefficient list starting at zero. The Abel average \((1-r)/\Phi_d(r)\) is bounded above by \(B=\max_j b_j\), giving \(B\gg_k L^{H-h}\). Since \(Q_d(1)=0\), the original proof's conclusion \(\min_j b_j\le-B/(d-1)\) already suffices.

There is an exact strengthening. Self-reciprocity of \(\Phi_d\) for \(d>1\) gives
\[
 x^D Q_d(1/x)=-Q_d(x).
\]
A maximizing coefficient is in the range \(0\le j\le D\), since \(b_0=1\). Its mirror has value \(-B\); every coefficient has a mirror of opposite sign before the zero padding. Thus \(\min b_j=-B\), and one may take an index \(j\) with \(b_j\le-c_kL^{H-h}\) for \(c_k>0\). Choosing \(H-h>Ak\) yields \(b_j<-d^A\) for all sufficiently large \(L\), since \(d\le2^{k^2}L^k\). At \(n=d+j\), the degree-\(n\) polynomial coefficient vanishes and the reciprocal coefficient is \(b_j\). This proves the original interval \(d\le n<2d\). Squarefreeness and \(p\mid d\implies p\le n\) ensure \(d\mid M_n\).

## Opposite signs at the same index and a negative complete dyadic pair

For every \(T>0\) there are arbitrarily large odd \(n\) and odd squarefree \(d\) with \(d\le n<3d\) for which the complete dyadic pair \(\{d,2d\}\) contributes less than \(-n^T\) to \(e_n\). Both the positive and negative parts of the canonical normalized divisor sum separately exceed \(n^T\) at those same indices.

To see this, choose the preceding exponent \(A>T+2\). For the same negative coefficient \(b_j\), take the odd member of \(\{d+j,2d+j\}\). Periodicity still gives \(f_n(d)=b_j<-d^A\), with \(d\le n<3d\). Both moduli \(d\) and \(2d\) divide \(M_n=n\prod_{p\le n}p\). Since \(d>1\) is odd, \(\Phi_{2d}(x)=\Phi_d(-x)\), so \(f_n(2d)=-f_n(d)\). Also \(v_2(M_n)=1\), and precisely \(d,2d\) have odd part \(d\) among divisors of \(M_n\). With \(D_n=\prod_{p\le n}(1+1/p)\), their sum is
\[
 \frac{f_n(d)}{2dD_n}+\frac{f_n(2d)}{4dD_n}
       =\frac{f_n(d)}{4dD_n}.
\]
The positive \(2d\) term has magnitude exactly equal to that of the negative pair sum; the negative \(d\) term has twice that magnitude. As \(D_n\le(n+1)/2\), \(d\le n<3d\), and \(A>T+2\), the pair magnitude is \(>n^T\) for sufficiently large \(d\).

Consequently no fixed polynomial in \(n\) bounds the total absolute positive or negative mass of the individual normalized terms. No such polynomial bounds the negative mass after the complete dyadic pairing either. A proof using cancellation between distinct dyadic pairs remains possible. These results impose no conclusion on the sign, value or growth rate of \(e_n\) itself.

## Character criterion and source scope

At a prime power \(p^j\), the Fourier summand is \(1/p^j\) for \(j\le v_p(u)\), \(-1/(p^j(p-1))\) at \(j=v_p(u)+1\), and zero thereafter. The displayed local Fourier factor in the note is strictly positive, since its \(j=0\) term equals one and the subtracted term is at most \(1/2\). Multiplication over prime powers and finite Fourier inversion give the stated sufficient minorant condition. At \(n=7\), direct expansion of the three factors yields \(f_7(105)=-2\) and \(f_7(1)=1\). A real positive-definite minorant would satisfy \(g(e)\le1\) and \(|g(x)|\le g(e)\), contradicting its required upper bound \(-2\) on the class of order 105.

The numerator polynomial here is the negative of the classical inverse cyclotomic polynomial \(\Psi_d=(x^d-1)/\Phi_d\). Existing primary literature treats this polynomial and its coefficient heights. The proof above verifies the specific negative canonical-divisor and dyadic-pair deductions, without asserting that an identical formulation is absent from the literature. See P. Moree, *Reciprocal cyclotomic polynomials*, [arXiv:0709.1570](https://arxiv.org/abs/0709.1570), and B. Bzdęga, *On the height of cyclotomic polynomials*, [arXiv:1012.3897](https://arxiv.org/abs/1012.3897).
