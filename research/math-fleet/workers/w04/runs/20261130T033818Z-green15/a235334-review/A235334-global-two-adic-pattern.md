# The prime divisors of an A235334 integer at powers of two

Let \(u\) be a positive integer, \(A=2u^2-1\), \(Q=2u^2+1\) and \(n=AQ\). Assume that for every pair of positive integers \(a,b\) with \(ab=n\), the integer \(a+b\) is a square. This assumption implies that \(n\) is squarefree. [Squarefreeness proof](A235334-squarefree.md) · [Lean verification](https://github.com/tharunekam/open-math-agents/actions/runs/46364701608/job/141667571884)

**Theorem for even parameters.** Write \(u=2^e k\), with \(e\ge1\) and \(k\) odd. There is an integer \(2\le f\le e+1\) with \(f\ne e\). Set \(T=2^{2f-1}\). Among the prime divisors of \(n\), exactly one is \(1+cT\bmod 8T\), exactly one is \(-1+cT\bmod 8T\), and every other prime is \(1\bmod8T\). Here \(c=5\) if \(f=2\) and \(e\ge2\), and \(c=1\) otherwise.

- If \(f\le e-1\), both exceptional primes divide \(A\), so \(A\) is composite.
- If \(f=e+1\), the exceptional prime \(1+T\bmod8T\) divides \(Q\), and the exceptional prime \(-1+T\bmod8T\) divides \(A\). This case is forced when \(e=1\) or \(2\).

**Consequence for H2.** If \(A\) is prime and \(Q\) composite, then
\[
  k^2\ge144\,(2^e)^2+17.
\]
In particular, the registered implication from primality of \(A\) to primality of \(Q\) holds for every even parameter whose odd part satisfies \(k\le12\cdot2^e\), with arbitrary prime divisors of \(k\).

## Proof

For any positive divisor \(d\mid n\), let \(x>0\) be the square root of \(d+n/d\). Then
\[
 d x^2=d^2-1+4u^4. \tag{1}
\]
All divisors are odd. Let \(h\) be the minimum of \(v_2(q^2-1)\) over all prime divisors \(q\mid n\). This is at least three because every odd square is one modulo eight. For an odd prime \(q\), exactly one of \(q-1,q+1\) has valuation one. If \(h>2e+2\), the other factor is divisible by \(2^{2e+2}\) for every \(q\). Thus every prime, and in particular their product giving \(Q\), would be \(\pm1\bmod2^{2e+2}\). But \(Q=1+2^{2e+1}k^2\) is one modulo four and its difference from one has valuation exactly \(2e+1\). This proves \(h\le2e+2\).

Apply (1) to a prime attaining the minimum. The two terms on the right have distinct valuations \(h<4e+2\), so their sum has valuation \(h\). Since the prime on the left is odd, this valuation is even. Write \(h=2f\). We get \(2\le f\le e+1\). With \(T=2^{2f-1}\), each prime divisor of \(n\), and therefore each divisor \(d\), is congruent to a sign \(\sigma\in\{1,-1\}\) modulo \(T\). Write \(d=\sigma+Ta\).

Both right-hand terms of (1) are divisible by \(2^{2f}\), hence \(2^f\mid x\). Division by \(2^{2f}\) and reduction modulo eight gives
\[
 \sigma(x/2^f)^2\equiv\sigma a+(T/2)a^2+L\pmod8,
 \qquad L=2^{4e+2-2f}k^4. \tag{2}
\]
Both \(T/2\) and \(L\) are divisible by four, and \(8\mid T\). If \(a\) is even, then \(x/2^f\) is even. Its square is zero or four modulo eight, so (2) gives \(a\equiv0\) or \(4\bmod8\). If \(a\) is odd, both its square and \((x/2^f)^2\) are one modulo eight. Thus
\[
 a\equiv1-\sigma(T/2+L)\equiv1-(T/2+L)\pmod8.
\]
The last equality holds because changing sign preserves a multiple of four modulo eight. When \(f\ge3\), both terms \(T/2,L\) vanish modulo eight, since \(e\ge f-1\ge2\). When \(f=2,e=1\), both terms are four modulo eight. When \(f=2,e\ge2\), only \(T/2\) is four. These give the stated odd coefficient \(c\). At least one prime has odd coefficient, since a prime attaining \(h\) has \(v_2(q-\sigma)=h-1\).

The allowed residues for any divisor modulo \(8T\) are consequently \(\sigma+aT\) with \(a\in\{0,4,c\}\). Since \(8T\mid T^2\), multiplying residues \(\sigma+aT\) and \(\tau+bT\) gives coefficient \(\sigma b+\tau a\). Fix a prime with odd coefficient \(c\). A different prime of type \((\tau,b)=(1,4),(-1,0),(-1,4)\) would multiply it to a divisor with odd coefficient \(c+4,-c,-c+4\), respectively. None equals \(c\bmod8\). Thus every prime with even coefficient is one modulo \(8T\).

Two distinct primes of residue \(1+cT\) would have product coefficient \(2c\equiv2\bmod8\). Two of residue \(-1+cT\) would have product coefficient \(-2c\equiv6\bmod8\). Both products are forbidden, so there is at most one prime of each type. Since \(4e+2\ge2f+2\), we have \(n\equiv-1\bmod8T\). The negative exceptional prime has to occur, as every other possible prime is one modulo four. It cannot occur alone among the exceptional primes, since its residue differs from \(-1\bmod8T\). Squarefreeness therefore gives precisely one of each.

As \(Q\equiv1\bmod4\), it contains no negative exceptional prime and is either \(1\) or \(1+cT\bmod8T\). When \(f=e\), its actual residue is \(1+4T\), excluding this case. If \(f\le e-1\), its actual residue is one, placing both exceptional primes in \(A\). If \(f=e+1\), its residue is \(1+T\) because \(k^2\equiv1\bmod8\). This places the positive exceptional prime in \(Q\).

Finally, if \(A\) is prime, the only possibility is \(f=e+1\), so \(T=2^{2e+1}\). The special prime of \(Q\) is at least \(9T+1\). The preceding positive representative \(T+1>3\) is divisible by three, because the exponent of two is odd. If \(Q\) is composite, squarefreeness supplies another prime, of size at least \(8T+1\). Therefore \(Tk^2+1=Q\ge(9T+1)(8T+1)\), proving the claimed bound.

## Odd parameters

For odd \(u\), each divisor of \(n\) is \(1\) or \(3\bmod16\), and exactly one prime dividing \(n\) is \(3\bmod16\). To see this, the two odd members of a complementary pair have opposite residues modulo four, as \(n\equiv3\bmod4\). Write their square sum as \(x^2=(2y)^2\). By (1),
\[
 d y^2=u^4+(d^2-1)/4.
\]
Here \(y\) is odd because \((d^2-1)/4\) is even. Reducing four times the equation modulo 32 gives \((d-1)(d-3)\equiv0\bmod32\). Of the two consecutive even factors, one has exactly one factor of two, so the other is divisible by sixteen. This proves the divisor restriction. Two distinct primes \(3\bmod16\) would give a divisor \(9\bmod16\), whereas \(n\equiv3\bmod16\) requires at least one such prime.

These are ordinary elementary proofs. The factor-pair analysis at two uses the kernel-verified squarefreeness theorem. No quartic classification or quadratic reciprocity is needed. The conditions still allow additional prime divisors congruent to one modulo \(8T\) for even parameters, or modulo sixteen for odd parameters. The smaller-factor primality question for \(u\ge2\) and the unrestricted registered H2 remain unresolved here. The original registered H1 is already refuted at \(u=1\). Parent and reduction at repository snapshot `1802130f1dd8e2b387fb77e9475d80218d2ddf04`. [Parent](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/statements/oeis-a235334.lean) · [Reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
