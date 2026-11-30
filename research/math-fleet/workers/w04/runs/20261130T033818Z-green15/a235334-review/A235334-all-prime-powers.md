# The smaller factor in A235334 is prime at every prime-power parameter

**Theorem.** Let \(u=p^e\), where \(p\) is prime and \(e\ge1\). Set
\[
A=2u^2-1,\qquad Q=2u^2+1,\qquad n=AQ.
\]
If \(a+b\) is a square for every pair of positive integers \(a,b\) with \(ab=n\), then \(A\) is prime. Both the prime and its exponent are unrestricted.

This proves the corrected A235334 H1 for all prime-power parameters. In particular, a counterexample with \(u\ge2\) must have at least two distinct prime divisors. The registered H1 also permits \(u=1\), where \(A=1,\ Q=3\) and both ordered positive divisor pairs have square sum 4. The parent assumes \(n>3\), excluding that endpoint.

## Restrictions on the prime divisors of \(A\)

Write \(P(n)\) for the hypothesis on complementary divisors. If \(p=2\), then \(u\) is even and \(3\nmid u\), so \(3\mid Q\). A square \(x^2=3+n/3\) would give \(3x^2=4u^4+8\equiv8\bmod16\). But \(3x^2\bmod16\) is \(0,3,11\) or \(12\). Thus \(P(n)\) fails in this case. For the rest of the proof \(p\) is odd and \(u\ge3\).

All prime divisors of \(A\) are \(1\bmod8\). Indeed, \(Q\equiv3\bmod4\), so \(Q\) has a prime divisor \(s\equiv3\bmod4\). Let \(r\mid A\) be prime. The odd numbers \(A,Q\) differ by two and hence are coprime. The square \(r+n/r\) is congruent to \(r\bmod s\), and the square \(s+n/s\) is congruent to \(s\bmod r\). Thus \(r,s\) are quadratic residues of each other. Quadratic reciprocity excludes \(r\equiv3\bmod4\). Also \(2u^2\equiv1\bmod r\), so \(2\) is a quadratic residue modulo \(r\). The supplement to quadratic reciprocity gives \(r\equiv1\) or \(7\bmod8\), leaving \(r\equiv1\bmod8\). In particular \(r\ge17\).

Also \(A\) is squarefree. If \(r^2\mid A\) for a prime \(r\), write \(n=r^2m\). The pair \((r,rm)\) gives a square \(r(1+m)\). Since a prime dividing a square divides its root, \(r\mid1+m\). As \(Q\mid m\), the pair \((rQ,rm/Q)\) likewise gives \(r\mid Q+m/Q\). Multiplication by \(Q\) yields \(Q^2\equiv-m\equiv1\bmod r\). However \(Q=A+2\equiv2\bmod r\), which forces \(r=3\), in conflict with \(r\equiv1\bmod8\).

## The two square roots

Assume \(A\) is composite. Let \(B\) be its least prime divisor and \(C=A/B\). Then \(17\le B<C\), by the preceding restrictions. Put \(U=u^2\). The complementary pairs \((B,QC)\) and \((C,QB)\) give positive square roots \(x,y\) satisfying
\[
x^2=B+QC,\qquad y^2=C+QB,\qquad
x^2-y^2=2U(C-B)>0,\qquad x^2+y^2=2(U+1)(B+C).
\]
Both \(x,y\) are even. Indeed \(n\equiv3\bmod4\), so the two odd numbers in any complementary divisor pair have opposite residues modulo 4 and their sum is divisible by 4.

The inequality \((x+y)^2\le2(x^2+y^2)\) and \(B(B+C)\le2BC=4U-2\) give
\[
B(x+y)^2\le4(U+1)(4U-2)=16U^2+8U-8. \tag{1}
\]
Because \(B\ge17\) and \(U\ge9\), this implies \(0<x-y<x+y<U\). The last strict inequality follows from \(U^2-8U+8>0\).

## The prime-power argument

Write \(f=\min(v_p(x),v_p(y))\), where \(v_p(z)\) is the exponent of \(p\) in the positive integer \(z\). Then \(\min(v_p(x-y),v_p(x+y))=f\). To see this, divide \(x,y\) by \(p^f\). At least one quotient is a unit modulo \(p\), so their sum and difference cannot both vanish modulo the odd prime \(p\).

Now \(U=p^{2e}\mid(x-y)(x+y)\). If \(f=0\), one of \(x-y,x+y\) is divisible by \(U\), contradicting the strict bounds above. If \(f\ge e\), we get \(U\mid x^2\). From \(x^2=B+QC\) and \(Q\equiv1\bmod U\) we obtain \(B+C\equiv0\bmod U\). Since \(BC\equiv-1\bmod U\), this gives \(B^2\equiv1\bmod U\). At most one of \(B-1,B+1\) is divisible by the odd prime \(p\), so one of them must be divisible by \(U\). They are both positive and \(B+1\le\sqrt{2U-1}+1<U\), another contradiction.

Thus \(1\le f<e\). Set \(t=p^f\), so \(t\ge3\) is odd and divides both \(x,y\). Applying the preceding argument to \(t^2\) in place of \(U\) gives
\[
t^2\mid B-1\quad\text{or}\quad t^2\mid B+1.
\]
Since \(B\equiv1\bmod8\) and \(t^2\equiv1\bmod8\), this implies \(B\ge2t^2-1\): in \(B=k t^2+1\) the positive \(k\) is \(0\bmod8\), and in \(B=k t^2-1\) it is \(2\bmod8\).

One of \(x-y,x+y\) has \(p\)-adic valuation at least \(2e-f\), because the valuation of their product is at least \(2e\) and the smaller valuation is \(f\). That factor is \(hU/t\) for a positive even integer \(h\), since both square roots are even and \(U/t\) is odd. Inserting \(x+y\ge hU/t\) into (1) gives
\[
h^2B<(16+8/U)t^2. \tag{2}
\]
From \(h\ge2\) we get \(B<(4+2/U)t^2<4t^2+1\), using \(t^2/U\le1/9\). Of the above congruence classes \(k\equiv0\) or \(2\bmod8\), only \(k=2\) with the minus sign fits. Thus
\[
B=2t^2-1.
\]
Also \(h=2\). If \(h\ge4\), then \(h^2B\ge16(2t^2-1)>(16+8/U)t^2\) for \(t\ge3,\ U\ge9\), contradicting (2).

As \(B\le\sqrt{2u^2-1}<2u-1\), we have \(t^2<u\). Both \(t^2\) and \(u\) are powers of \(p\), so \(t^2\mid u\) and \(t^2\mid U/t^2\). One of \(x+y,x-y\) is exactly \(2U/t\), and their product is \(2U(C-B)\). The other factor is therefore \(t(C-B)\). Adding the factors and dividing by \(t\) gives
\[
2x/t=2U/t^2+C-B.
\]
Modulo \(t^2\) we have \(B\equiv-1\) and \(BC=2U-1\equiv-1\), hence \(C\equiv1\). Since \(2\) is invertible modulo \(t^2\), the last identity yields \(x/t\equiv1\bmod t^2\).

Finally, \(B x^2=B^2+4U^2-1\). Dividing by \(t^2\) and substituting \(B=2t^2-1\) yields
\[
B(x/t)^2=4t^2-4+4U^2/t^2\equiv-4\pmod{t^2}.
\]
As \(B\equiv-1\bmod t^2\), this gives \((x/t)^2\equiv4\bmod t^2\), whereas \(x/t\equiv1\bmod t^2\). It follows that \(t^2\mid3\), impossible since \(t\ge3\). This rules out composite \(A\) and proves the theorem.

## Scope and source

This ordinary proof uses quadratic reciprocity, its supplement for \(2\), and elementary integer arithmetic. It requires no enumeration of primes, exponents, or examples. A Lean-kernel or official-checker result for this theorem remains outstanding. The case of \(u\) with several distinct prime factors requires a further argument: the square factors of \(u^2\) may then divide different members of \(\{x-y,x+y\}\).

Repository snapshot **tharunekam/open-math-agents**, commit **1802130f1dd8e2b387fb77e9475d80218d2ddf04**. Parent Git blob **32d17c25249dd937b0095d3c7b3f06daf1cb765d**. Reduction Git blob **6e1dcff022eaa88e782db2d96e46ab0a11149445**. [Parent statement](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/statements/oeis-a235334.lean) · [Registered reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
