# A235334 H1 for twice a prime power

**Theorem.** Let \(u=2p^e\), where \(p\) is prime and \(e\ge1\). Put \(A=2u^2-1,\ Q=2u^2+1,\ n=AQ\). If every positive divisor pair \(ab=n\) has square sum \(a+b\), then \(A\) is prime.

If \(p\ne3\), then \(u\) is even and coprime to \(3\), so \(3\mid Q\). For the sum of the pair \((3,n/3)\) to be a square \(x^2\), one would need \(3x^2=4u^4+8\equiv8\bmod16\). This is impossible, since \(3x^2\bmod16\) belongs to \(\{0,3,11,12\}\).

Now let \(p=3\). If \(A\) were composite and the divisor condition held, the cofactor bound for \(k=2\) would give \(2\cdot3^e\le8^{24}\). Since \(2\cdot3^{44}\le8^{24}<2\cdot3^{45}\), it suffices to consider \(1\le e\le44\). At \(e=1,5\), trial division through the integer square root gives the primes \(A=71,472391\), respectively. In the other 42 cases the attached verifier exhibits a positive divisor \(r\) of \(n\) and checks
\[
\left\lfloor\sqrt{r+n/r}\right\rfloor^2
<r+n/r<
\left(\left\lfloor\sqrt{r+n/r}\right\rfloor+1\right)^2 .
\]
Thus every possible exponent either gives a prime \(A\) or violates the square-sum premise.

The file **A235334-twice-prime-power-verify.py** contains the complete witness table and uses Python 3 standard-library exact integer arithmetic. Its SHA-256 is **c67ddec95bbef8fd0ed79c3040bcfbcfeb875d02370becc90165a4319861579b**. Its successful run checked the endpoint inequalities, both prime tests and all 42 nonsquare pairs. The input cofactor theorem is **A235334-mixed-prime-power-bound.md**, SHA-256 **8faebe76a907f063a1d83759ed354ea1af23335a1fb56cdd25a7b8bffabd7c4a**.

This is an ordinary proof with a finite arithmetic certificate for one mixed family of corrected H1. The unrestricted corrected H1 and the parent remain open. The registered H1 fails at \(u=1\). A Lean-kernel or official-checker result for this new theorem is outstanding. [Pinned reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
