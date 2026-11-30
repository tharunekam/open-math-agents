# A235334. Every nontrivial parameter is a multiple of three

Let \(P(n)\) mean that \(a+b\) is a square for every pair of positive integers with \(ab=n\). The following necessary conditions hold.

**Theorem.** Suppose \(n>3\) and \(P(n)\). There is an integer \(v\ge1\) such that
\[
 n=324v^4-1=(18v^2-1)(18v^2+1).
\]
In addition, \(n\) is squarefree. Exactly one prime divisor of \(n\) is congruent to \(3\bmod4\). Every other prime divisor is congruent to \(1\bmod8\). The bound \(n\ge323\) is attained.

## The parameter and the quartic

The pair \((1,n)\) gives \(n+1=s^2\) with \(s\ge3\). Now \((s-1,s+1)\) is a positive factor pair for \(n\), so \(2s=r^2\). Its square root is even, say \(r=2u\). Thus \(s=2u^2\) and \(n=4u^4-1\). In particular \(u\ge2\), since \(u=1\) gives \(n=3\). Write \(A=2u^2-1\) and \(Q=2u^2+1\), so \(n=AQ\).

Assume \(3\nmid u\). Then \(u^2\equiv1\bmod3\), so \(3\mid Q\). The pair \((3,n/3)\) gives a positive integer \(x\) with
\[
 3x^2=n+9=4(u^4+2).
\]
It follows that \(x\) is even. With \(x=2z\) and \(m=u^2\), this becomes \(m^2+2=3z^2\).

At this single step we use the published **Lemma 1.1 of J. W. S. Cassels**. It states that if integers \(m,u,z\) satisfy \(m=u^2\) and \(m^2+2=3z^2\), then \(m=1\). All choices of signs for the integer roots are allowed. In the present application, \(m=u^2\ge4\), a contradiction. We conclude that \(u=3v\) for an integer \(v\ge1\), giving the claimed formula. At the excluded endpoint \(u=1\), the quartic has \(z=\pm1\) and \(P(3)\) holds.

Cassels proves the quartic lemma as part of his classification of integral solutions of \(Y^2=3m(m^2+2)\). Theorem 0.1 on the same page gives \(m\in\{0,1,2,24\}\). A separate route is to set \(Y=3uz\) and use this classification directly, since neither 2 nor 24 is a square. The quartic classification is imported from the literature. The use of the positive divisor pair \((3,n/3)\) translates it to the present catalog problem. [J. W. S. Cassels, “A diophantine equation”, Glasgow Mathematical Journal 27 (1985), 11–18, p. 11, Theorem 0.1 and Lemma 1.1](https://doi.org/10.1017/S0017089500006030)

## Squarefreeness

The odd factors \(A,Q\) differ by two, hence are coprime. If a prime \(p\) has \(p^2\mid n\), then \(p^2\) divides one of them. Set \(M=n/p^2\), and let \(D\) be the other factor. We have \(D\mid M\). The complementary pairs \((p,pM)\) and \((pD,pM/D)\) give squares \(p(1+M)\) and \(p(D+M/D)\). A square divisible by \(p\) is divisible by \(p^2\). Hence \(M\equiv-1\bmod p\) and \(D^2\equiv-M\equiv1\bmod p\). But \(D\equiv2\) or \(-2\bmod p\), as the factors differ by two. Thus \(p\mid3\), impossible because \(3\mid u\) and both \(2u^2\pm1\) are nonzero modulo 3. This proves squarefreeness for \(n>3\). Among positive \(n\le3\), only \(3\) has \(P(n)\), by testing \((1,n)\) and observing that all factor pairs of 3 sum to 4. Therefore every positive integer satisfying \(P\) is squarefree.

## Prime residue classes

For any two distinct prime divisors \(r,s\) of \(n\), applying \(P\) to \((r,n/r)\) shows that \(r\) is a nonzero square modulo \(s\). Interchanging the two primes gives the reciprocal condition. Quadratic reciprocity now precludes both primes being \(3\bmod4\). Since \(n=4u^4-1\equiv3\bmod4\), exactly one such prime occurs.

For any other prime divisor \(r\), we have \(r\equiv1\bmod4\). If \(r\mid A\), the congruence \(2u^2\equiv1\bmod r\) shows that 2 is a quadratic residue. If \(r\mid Q\), then \(2u^2\equiv-1\bmod r\), and \(-1\) itself is a square modulo \(r\), so 2 is again a quadratic residue. The supplement to quadratic reciprocity gives \(r\equiv1\) or \(7\bmod8\), and only \(1\bmod8\) is possible. Thus the single exceptional prime is congruent to \(n\bmod8\). Its residue is 3 when \(v\) is odd and 7 when \(v\) is even.

Finally, \(v=1\) gives \(n=323=17\cdot19\). Its two unordered factor pairs have sums \(324=18^2\) and \(36=6^2\), proving sharpness.

## Scope and source pins

The original H1 allows \(u=1\) and fails there. The argument here reduces the necessary parameter range of corrected H1 and registered H2 to positive multiples of 3. Whether \(18v^2-1\) and \(18v^2+1\) must both be prime under \(P(n)\) for every \(v\) remains unresolved. These are ordinary mathematical arguments using Cassels's published lemma. There is no Lean-kernel check or official submission of this theorem in this note.

The project snapshot is **tharunekam/open-math-agents**, commit **1802130f1dd8e2b387fb77e9475d80218d2ddf04**. The parent statement has Git blob **32d17c25249dd937b0095d3c7b3f06daf1cb765d**. The registered reduction, including the two positive factor pairs that produce the parameter, has Git blob **6e1dcff022eaa88e782db2d96e46ab0a11149445**. [Parent statement](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/statements/oeis-a235334.lean) · [Registered reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
