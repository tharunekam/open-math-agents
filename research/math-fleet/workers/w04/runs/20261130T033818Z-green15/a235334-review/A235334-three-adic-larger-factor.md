# A235334. The prime factors of the larger factor modulo a power of three

Let \(u\ge2\), set \(A=2u^2-1\), \(Q=2u^2+1\), and suppose every positive factor pair of \(n=AQ\) has square sum. The Cassels argument in the companion note gives \(3\mid u\). Write \(u=3^e k\), where \(e\ge1\), \(k\) is a positive integer and \(3\nmid k\). Put \(T=3^{2e}\).

**Theorem.** The prime divisors of \(Q\), taken modulo \(3T\), satisfy exactly one of the following alternatives.

1. One prime is \(1+2T\bmod 3T\). Every other prime is \(1\bmod 3T\).
2. Two primes are \(-1+2T\bmod 3T\). Every other prime is \(1\bmod 3T\).

In particular, if \(Q\) is composite, then
\[
 k^2\ge
 \begin{cases}
 20T-11 & (u\text{ odd}),\\
 26T-14 & (u\text{ even}).
 \end{cases}
\]
This proves H2 throughout the strict reverse inequalities, including parameters with primes congruent to \(1\bmod4\). There is no primality premise on \(A\).

## A restriction applying to every divisor of Q

For \(d\mid Q\), put \(c=Q/d\). Both \(d,c\) are positive and odd. The complementary pairs \((d,Ac),(c,Ad)\) give positive integers \(x,y\) satisfying
\[
 x^2=d-c+2u^2c,\qquad x^2+y^2=2u^2(d+c).
\]
In particular \(3^{2e}\mid x^2+y^2\). Let \(f\) be the smaller exponent of 3 in \(x,y\). On dividing by \(3^{2f}\), the sum of squares is nonzero modulo 3, since each nonzero square is 1 and at least one is nonzero. Thus \(3^e\mid x,y\). The first identity then gives \(d\equiv c\bmod T\). Since \(dc=Q\equiv1\bmod T\), we have \(d^2\equiv1\bmod T\). The odd prime 3 cannot divide both \(d-1\) and \(d+1\), so there is a unique sign \(\sigma\in\{1,-1\}\) with \(d\equiv\sigma\bmod T\).

Write \(d=\sigma+Ta\). Multiplying the identity for \(x^2\) by \(d\) gives \(dx^2=d^2+4u^4-1\). After dividing by \(T\) and reducing modulo 3, this becomes
\[
 \sigma (x/3^e)^2\equiv2\sigma a\pmod3.
\]
Here \(3\mid T\) and \(3\mid u^4/T\). Thus \(a\equiv0\) or \(2\bmod3\). In other words the allowed residues for **every** divisor of \(Q\) are
\[
     1,\ -1,\ 1+2T,\ -1+2T\pmod{3T}.                 \tag{1}
\]
Since \(3\nmid k\), the number \(Q=1+2Tk^2\) is itself congruent to \(1+2T\bmod3T\).

## What the products force

First, \(Q\) is squarefree. If \(q^2\mid Q\) for a prime \(q\), write \(n=q^2M\). The positive factor pair \((q,qM)\) forces \(M\equiv-1\bmod q\). The integer \(A\) divides \(M\), so the pair \((qA,qM/A)\) yields \(A^2\equiv-M\equiv1\bmod q\). But \(A=Q-2\equiv-2\bmod q\), hence \(q=3\), contrary to \(Q\equiv1\bmod3\).

At least one prime of \(Q\) is \(\sigma+2T\bmod3T\) for a sign \(\sigma\), as the product of primes all congruent to \(\pm1\bmod3T\) would itself be \(\pm1\bmod3T\). A prime congruent to \(-1\bmod3T\) would multiply this prime to \(-\sigma-2T\bmod3T\), which violates (1). It follows that all primes of \(Q\) are \(1,1+2T,-1+2T\bmod3T\).

Let \(b\) be the number of prime divisors in the class \(-1+2T\). It is even since \(Q\equiv1\bmod3\). The following prohibited products use \(T^2\equiv0\bmod3T\) and the condition (1).

- Two primes \(1+2T\) would have product \(1+T\).
- Four primes \(-1+2T\) would have product \(1+T\).
- One prime \(1+2T\) and two primes \(-1+2T\) would have product \(1+T\).

All displayed congruences here are modulo \(3T\). Thus \(b=0\) or \(2\). If it is 0, exactly one prime is \(1+2T\). If it is 2, all remaining primes are \(1\). This proves the classification.

## Sizes of distinct prime divisors

For an odd prime \(q\mid Q\), \(2u^2\equiv-1\bmod q\), so \(-2\) is a quadratic residue. The supplements to quadratic reciprocity give \(q\equiv1\) or \(3\bmod8\). Also at most one prime divisor of \(n\) can be \(3\bmod4\). Indeed, suppose \(q,r\) are distinct prime divisors of \(n\). Their product divides \(n\), so \(r\mid n/q\) and \(q\mid n/r\). The square \(q+n/q\) is therefore congruent to the nonzero class \(q\bmod r\). The square \(r+n/r\) is likewise congruent to the nonzero class \(r\bmod q\). If both primes were \(3\bmod4\), these two quadratic-residue conclusions would contradict quadratic reciprocity. For even \(u\), \(A\equiv7\bmod8\) already has a prime divisor \(3\bmod4\). The odd factors \(A,Q\) differ by 2 and are coprime, so every prime divisor of \(Q\) in this case is \(1\bmod8\).

Since \(T\equiv1\bmod8\), the three classes in the theorem give the following lower bounds on a prime \(q\). Each entry follows by writing \(q=1+jT\) or \(q=-1+jT\), with \(j\) even, and imposing its congruences modulo 3 and 8. In the first row \(j>0\) since \(q>1\).

| Class modulo \(3T\) | \(q\equiv1\bmod8\) | \(q\equiv3\bmod8\) |
| --- | --- | --- |
| \(1\) | \(24T+1\) | \(18T+1\) |
| \(1+2T\) | \(8T+1\) | \(2T+1\) |
| \(-1+2T\) | \(2T-1\) | \(20T-1\) |

Suppose \(Q\) is composite. In alternative 1 it contains both a prime in the second row and one in the first. If the second-row prime is \(3\bmod8\), the first-row prime must be \(1\bmod8\). Otherwise the second-row prime is at least \(8T+1\) and the first-row prime at least \(18T+1\). Consequently \(Q\ge(2T+1)(24T+1)\), giving \(k^2\ge24T+13\). For even \(u\) both primes are \(1\bmod8\), yielding \(Q\ge(8T+1)(24T+1)\) and \(k^2\ge96T+16\).

In alternative 2, if one of the two third-row primes is \(3\bmod8\), their product is at least \((2T-1)(20T-1)\). If both are \(1\bmod8\), they are distinct members of a single residue class modulo \(24T\), since \(3T\) and 8 are coprime. The larger is then at least \(26T-1\), and their product is at least \((2T-1)(26T-1)\). The latter case is forced for even \(u\). Substituting \(Q=2Tk^2+1\) gives \(k^2\ge20T-11\) in general and \(k^2\ge26T-14\) when \(u\) is even. The bounds from alternative 1 are stronger for \(T\ge9\), as required.

## Scope

The divisor argument from \(3\mid u\) onward uses elementary arithmetic and quadratic reciprocity. The reduction of every nontrivial parameter to \(3\mid u\) uses the published quartic Lemma 1.1 of J. W. S. Cassels, Glasgow Mathematical Journal 27 (1985), p. 11. [Cassels](https://doi.org/10.1017/S0017089500006030)

This is an ordinary proof. General corrected H1, registered H2 and the parent conjecture remain open in this work. No Lean-kernel or official checker result accompanies this note. Repository snapshot **tharunekam/open-math-agents**, commit **1802130f1dd8e2b387fb77e9475d80218d2ddf04**. Parent statement Git blob **32d17c25249dd937b0095d3c7b3f06daf1cb765d**, reduction Git blob **6e1dcff022eaa88e782db2d96e46ab0a11149445**. [Parent](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/statements/oeis-a235334.lean) · [Reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
