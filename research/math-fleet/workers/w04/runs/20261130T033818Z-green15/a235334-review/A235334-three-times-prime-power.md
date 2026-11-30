# A235334 H1 for three times a prime power

**Theorem.** For every prime \(p\) and \(e\ge1\), put \(v=p^e,\ k=3,\ u=kv,\ U=u^2,\ A=2U-1,\ Q=2U+1,\ n=AQ\). If every positive factor pair \(ab=n\) has square sum, then \(A\) is prime. This settles a mixed family of corrected H1 with no bound on the base or exponent.

**Even base.** If \(p=2\), the cofactor bound would force \(u=3\cdot2^e\le12^{24}\) at a counterexample, so \(1\le e\le84\). The verifier tests each exponent by exhibiting a nonsquare complementary sum or certifying primality of \(A\). It uses exact integer square roots, trial division, and 26 recursively checked Lucas primality certificates. For each certificate prime \(q>2\), the verifier completely factors \(q-1\) by division over earlier verified primes and proves an element has order \(q-1\bmod q\). This produces \(q-1\) distinct units and proves primality. The five odd prime powers \(v\le12\) are \(3,5,7,9,11\) and are checked directly.

**Odd base with \(v>12\).** Assume \(A\) is composite and the square-sum premise holds. The squarefreeness and quadratic-reciprocity arguments in the all-prime-powers proof apply because \(u\) is odd: every prime dividing \(A\) is \(1\bmod8\), and \(A\) is squarefree. Let \(B\) be its smallest prime divisor and put \(C=A/B\). Thus \(17\le B<C\). The two even positive square roots \(x,y\) from the complementary pairs satisfy
\[
x^2=B+QC,\qquad y^2=C+QB,\qquad(x-y)(x+y)=2U(C-B),\qquad
B(x+y)^2\le16U^2+8U-8.
\]

Use \(f=\min(v_p(x),v_p(y)),\ t=p^f\). As in the cofactor proof, \(f<e\), one of the positive edges \(x-y,x+y\) equals \(h v^2/t\) with integer \(h>0\), and \(t^2\mid B-1\) or \(t^2\mid B+1\). Here \(h\) is even, as the edges are even and \(v^2/t\) is odd. We have \(B=\lambda t^2+s\), with \(\lambda>0\) even and \(s=\pm1\); for \(t=1\) choose \(s=1\). The preceding inequality gives \(h^2B\le17k^4t^2\); also \(h^2\le51k^4\) by the cofactor proof.

We have \(t^2\mid v\). Indeed otherwise \(t^2\ge p v\ge3v\), and \(B\ge2t^2-1\ge6v-1>\sqrt2\,k v\), contradicting \(B\le\sqrt{2U-1}\). Write \(X=x/t\). The product of the edges gives the other edge \(2k^2t(C-B)/h\) and hence
\[
2hX=h^2 v^2/t^2+2k^2(C-B).
\]
Modulo \(t^2\) one has \(B\equiv s,\ C\equiv-s\), so \(h^2X^2\equiv4k^4\). From \(B x^2=B^2+4U^2-1\), division by \(t^2\) likewise gives \(X^2\equiv2\lambda\bmod t^2\). Since \(t\) is odd,
\[
t^2\mid h^2\lambda-2k^4 .
\]
The latter difference is nonzero: \(h,\lambda\) are even, while \(2k^4=162\equiv2\bmod8\). Now \(\lambda\le B/t^2+1/t^2\), so \(h^2\lambda\le(17+51)k^4=5508\). We obtain \(t\le74\). Also \(\lambda\le17k^4/4+1<346\) and \(h\le\lfloor\sqrt{51k^4}\rfloor=64\).

**The finite quadratic test.** For fixed \(B,t,h\), write \(J=v^2\). The sum of the squares of the two edges is \(2(x^2+y^2)=4(k^2J+1)(B+C)\). Substitute their two expressions and \(C=(2k^2J-1)/B\), then multiply by \(h^2t^2B^2\). The result is
\[
h^4 B^2J^2+4k^4t^4(2k^2J-1-B^2)^2
-4h^2t^2B(k^2J+1)(B^2+2k^2J-1)=0 .
\]
Its leading coefficient is \((h^2B-4k^4t^2)^2>0\), since the prime \(B\) cannot be a rational square. The verifier enumerates the odd \(t\le74\), even \(2\le\lambda\le346\), both signs, and even \(2\le h\le64\). It retains prime \(B\ge17\) with \(B\equiv1\bmod8\), the bound on \(h^2B\), and the divisibility by \(t^2\). This gives only 51 quadratics. Testing their discriminants and exact integer roots gives no positive square \(J=v^2\) with odd \(v>12,\ t^2\mid v,\ B\mid2k^2J-1\) and \(B^2<2k^2J-1\). This exhausts the hypothetical counterexamples.

Run **A235334-three-times-prime-power-verify.py** with Python 3. The verifier uses integer arithmetic and the standard library. SHA-256 **e563d06ffd6586e29113281645659360b06a5d278b00536fbf7e967917e7aade**. The referenced ordinary proof notes are **A235334-all-prime-powers.md** (SHA-256 **1b5f9af47a47125d682748bade2f7fd8c269e108743a9d9860468bad35fac603**) and **A235334-mixed-prime-power-bound.md** (SHA-256 **8faebe76a907f063a1d83759ed354ea1af23335a1fb56cdd25a7b8bffabd7c4a**).

The unrestricted corrected H1 and parent remain open. The original H1 has the separate \(u=1\) counterexample. A Lean-kernel or official-checker result for this mixed-family proof remains outstanding. [Pinned reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
