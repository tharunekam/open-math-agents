# A235334. Square divisors and the larger factor

Let \(P(n)\) mean that \(a+b\) is a perfect square for every pair of positive integers \(a,b\) with \(ab=n\). For a positive integer \(u\), put
\[
A=2u^2-1,\qquad Q=2u^2+1,\qquad n=AQ=4u^4-1.
\]
Both factors are positive and odd. Under \(P(n)\), the smaller factor \(A\) is squarefree, and \(9\) is the only possible square of a prime dividing \(Q\). The larger factor \(Q\) is prime whenever every prime divisor of \(u\) is either \(2\) or congruent to \(3\bmod 4\). A separate congruence eliminates every even \(u\) coprime to \(3\).

## Square divisors

**Lemma.** Let \(n>0\) satisfy \(P(n)\), and let \(r\) be a prime with \(r^2\mid n\). Write \(n=r^2m\). Then \(m\equiv-1\bmod r\), and every positive divisor \(d\mid m\) satisfies \(d^2\equiv1\bmod r\). In particular \(n\) is cubefree.

For a positive integer \(t\), if \(rt=z^2\), primality gives \(r\mid z\). Writing \(z=rw\) gives \(t=rw^2\), so \(r\mid t\). Apply this to the complementary pair \((r,rm)\), whose sum is \(r(1+m)\). It gives \(r\mid1+m\) and hence \(r\nmid m\). This excludes \(r^3\mid n\). For \(d\mid m\), the complementary pair \((rd,r(m/d))\) has sum \(r(d+m/d)\). It follows that \(r\mid d+m/d\). Multiplication by \(d\) yields \(d^2+m\equiv0\bmod r\), and the first congruence gives \(d^2\equiv1\bmod r\). This holds for each squared prime divisor of \(n\), proving the lemma.

**Application to \(A,Q\).** If \(r^2\mid A\), then \(Q\mid n/r^2\). The lemma gives \(Q^2\equiv1\bmod r\). Since \(Q=A+2\equiv2\bmod r\), this forces \(r\mid3\), hence \(r=3\). But \(u^2\bmod3\) is \(0\) or \(1\), so \(A=2u^2-1\) is \(2\) or \(1\bmod3\). This proves that \(A\) is squarefree. If \(r^2\mid Q\), use \(d=A\) in the same lemma. Now \(A=Q-2\equiv-2\bmod r\), and again \(r=3\). Thus \(v_r(Q)\le1\) for every prime \(r\ne3\), and \(v_3(Q)\le2\) by cubefreeness.

## Primality of \(Q\) for a restricted set of \(u\)

**Theorem.** Suppose \(u\ge1\), \(P(AQ)\) holds, and \(u\) has no prime divisor congruent to \(1\bmod4\). Then \(Q\) is prime. The proof requires only these three hypotheses.

For an integer \(z>0\), write \(v_p(z)\) for the greatest exponent \(e\) such that \(p^e\mid z\). We first show that if \(x,y>0\) and \(u^2\mid x^2+y^2\), then \(u\mid x\) and \(u\mid y\) under the theorem's assumption on \(u\). For each \(p^e\) exactly dividing \(u\), set \(f=\min(v_p(x),v_p(y))\), and divide \(x,y\) by \(p^f\) to obtain \(X,Y\). At least one of \(X,Y\) is a unit modulo \(p\).

- For \(p\equiv3\bmod4\), the congruence \(X^2+Y^2\equiv0\bmod p\) would force both \(X,Y\) to be units. Their quotient would square to \(-1\bmod p\). Fermat's little theorem excludes this, because raising that equality to the odd exponent \((p-1)/2\) gives \(1\equiv-1\bmod p\). Thus \(v_p(x^2+y^2)=2f\).
- For \(p=2\), one of \(X,Y\) is odd. If the other is even, \(X^2+Y^2\) is odd. If both are odd, their squares sum to \(2\bmod4\). Thus \(v_2(x^2+y^2)\) is \(2f\) or \(2f+1\).

In either case, divisibility by \(p^{2e}\) forces \(f\ge e\). Multiplying the distinct prime-power divisors of \(u\) gives the claim, including \(u=1\) by the empty product.

Now suppose \(Q\) is composite, and choose positive integers \(3\le B\le C\) with \(BC=Q\). Both are odd. The complementary pairs \((B,AC)\) and \((C,AB)\) for \(n\) give positive integers \(x,y\) such that
\[
x^2=B+AC,\qquad y^2=C+AB,\qquad x^2+y^2=2u^2(B+C).
\]
The divisibility result gives \(u\mid x\). Since \(x^2=B-C+2u^2C\), we obtain \(u^2\mid C-B\). On the other hand,
\[
0\le C-B\le \frac{2u^2+1}{3}-3=\frac{2u^2-8}{3}<u^2.
\]
Consequently \(B=C\). Now \((B,AB)\) is a complementary pair for \(n\) with sum \(2Bu^2\). As \(B\) is odd, \(v_2(2Bu^2)=1+2v_2(u)\) is odd. Every positive square has even 2-adic valuation, a contradiction. This proves the theorem. The last factor-pair argument also rules out \(Q\) being a perfect square for **every** \(u\ge1\) satisfying \(P(AQ)\), since it only requires \(Q=B^2\).

## An obstruction modulo 16

If \(u\) is even and \(3\nmid u\), then \(P(AQ)\) fails. Indeed \(u^2\equiv1\bmod3\), so \(3\mid Q\). For \((3,n/3)\) to have square sum, some positive integer \(x\) would satisfy
\[
3x^2=n+9=4u^4+8\equiv8\pmod{16}.
\]
The squares modulo \(16\) are \(0,1,4,9\), so \(3x^2\) can only be \(0,3,12,11\bmod16\). This contradiction excludes the entire residue classes \(u\equiv2,4\bmod6\).

## Endpoints and the catalog statements

The registered reduction assumes \(u\ge1\). At \(u=0\), the source uses natural-number subtraction, so its smaller factor is \(0\) and the product is \(0\). The displayed positive-integer identities above are asserted for \(u\ge1\) only.

At \(u=1\), the product is \(3\), and its two ordered complementary pairs \((1,3),(3,1)\) each sum to \(4\). The smaller factor \(1\) is squarefree and fails primality. The larger factor \(3\) is prime. Thus the as-registered H1 is false. The parent assumes \(n>3\), so its factorization \(n=AQ\) forces \(u\ge2\). Updating the H1 lower bound to \(2\) removes the offending case and preserves every use in the reduction. In the registered H2, the extra premise that \(A\) is prime already excludes \(u=1\).

The squarefree result leaves open whether \(A\) can be squarefree composite for \(u\ge2\) satisfying \(P(n)\). The H2 result leaves open general \(u\) divisible by a prime congruent to \(1\bmod4\). For example \(u=13\) has \(A=337\) prime, so the H2 primality premise alone does not enforce the restriction on \(u\). The parent conjecture and the unrestricted corrected H1 and H2 remain unresolved by these arguments.

## Sources and review

Repository snapshot **tharunekam/open-math-agents** at commit **1802130f1dd8e2b387fb77e9475d80218d2ddf04**.

- The parent statement has Git blob **32d17c25249dd937b0095d3c7b3f06daf1cb765d**. [Pinned parent](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/statements/oeis-a235334.lean)
- The registered reduction has Git blob **6e1dcff022eaa88e782db2d96e46ab0a11149445**. The local H1 domain correction has Git blob **0e4d8f28dd06eb7060840fabba17c0e72e277788** and SHA-256 **40db182c114fb3c66f25f55903a102cff7e85c9756605dc968d9cad174c50d71**. [Pinned reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)

These are ordinary mathematical proofs. In this session, the independent reviewer **verification_path** checked the square-divisor and restricted-primality arguments, including the endpoint \(u=1\), the 2-adic valuation calculation and the strict bound on \(C-B\). The reviewer also independently verified the modulo-16 obstruction. All three arguments passed review. The parent reviewer separately confirmed the original H1 counterexample and the sufficiency of the \(u\ge2\) domain correction. Lean kernel and official checker evidence for the new theorems in this note is outstanding.
