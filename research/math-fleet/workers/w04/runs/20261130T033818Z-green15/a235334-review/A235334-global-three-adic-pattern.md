# The prime divisors of an A235334 integer at the first nontrivial power of three

Let \(u=3^e k\) with \(e\ge1\), \(k>0\) and \(3\nmid k\). Set \(A=2u^2-1\), \(Q=2u^2+1\) and \(n=AQ\). Assume every positive complementary factor pair of \(n\) has square sum.

**Theorem.** There is an integer \(1\le f\le e\) such that, for \(T=3^{2f}\), the prime divisors of \(n\) have one of the following two distributions modulo \(3T\).

| Prime residue | First possibility | Second possibility |
| --- | --- | --- |
| \(1+2T\) | Exactly one | None |
| \(-1+2T\) | Exactly one | Exactly three |
| \(1\) | Every remaining prime | Every remaining prime |

Thus exactly one or three primes dividing \(n\) are \(2\bmod3\). They have the same exponent \(v_3(q+1)=2f\).

If \(f=e\), the smaller factor \(A\) has exactly one prime congruent to \(-1+2T\bmod3T\), and its other primes are all \(1\bmod3T\). If \(f<e\), every prime in either exceptional class belongs to \(A\), so \(A\) is composite. In particular, whenever \(3\mid u\) but \(9\nmid u\), the smaller factor has exactly one prime \(17\bmod27\), with all remaining primes \(1\bmod27\).

**Proof.** The squarefreeness theorem for this factor-pair condition shows that the prime divisors below are distinct. For any positive divisor \(d\mid n\), choose \(x>0\) from the pair \((d,n/d)\). Then
\[
 d x^2=d^2+4u^4-1. \tag{1}
\]
Every divisor of \(n\equiv-1\bmod3\) is a unit modulo three. Define \(h\) to be the minimum of \(v_3(q^2-1)\) over all prime divisors \(q\mid n\). If \(h>2e\), each prime is \(\pm1\bmod3^{2e+1}\). Indeed, three can divide only one of the two factors \(q-1,q+1\). Their product therefore places the full power of three in that factor. But then their product over the primes of \(Q\) would give \(Q\equiv\pm1\bmod3^{2e+1}\), contrary to \(Q=1+2\cdot3^{2e}k^2\) and \(3\nmid k\). Thus \(1\le h\le2e<4e\).

Take a minimizing prime \(q\) in (1). The two summands \(q^2-1\) and \(4u^4\) have unequal valuations \(h,4e\), so their sum has valuation \(h\). As \(3\nmid q\), the left side has even valuation. Write \(h=2f\) and \(T=3^h\).

Every divisor \(d\mid n\) is \(\sigma\bmod T\) for a sign \(\sigma\), since this holds for all prime factors. Put \(d=\sigma+Tj\). Equation (1) implies \(T\mid x^2\) and \(3^f\mid x\). Dividing by \(T\) and reducing modulo three gives
\[
 \sigma(x/3^f)^2\equiv2\sigma j\pmod3.
\]
Since a square modulo three is zero or one, \(j\equiv0\) or \(2\bmod3\). At least one prime has \(j\equiv2\) by the definition of \(h\). A prime \(-1\bmod3T\) would multiply this prime to a divisor of the form \(-\sigma+T\bmod3T\), which is forbidden. Hence the only prime classes are \(1\), \(P=1+2T\) and \(N=-1+2T\).

Let \(a,b\) count the primes in classes \(P,N\), respectively. The products \(P^2,N^4,PN^2\) all equal \(1+T\bmod3T\), since \(3T\mid T^2\). None is a permissible divisor, so \(a\le1\), \(b\le3\), and \(a=1\) forces \(b\le1\). Because \(n\equiv-1\bmod3T\), the number \(b\) is odd. The full product modulo \(3T\) is \((-1)^b(1+2T(a-b))\), giving \(a\equiv b\bmod3\). The only possibilities are \((a,b)=(1,1),(0,3)\).

Finally, \(Q\equiv1\bmod3\) must contain an even number of the \(N\)-class primes. In the first distribution its nontrivial contribution can only be \(P\). In the second, its only possible nontrivial contribution is \(N^2\equiv1+2T\bmod3T\). For \(f=e\), the actual residue of \(Q\) is \(1+2T\), so this contribution occurs and exactly one \(N\)-class prime remains in \(A\). For \(f<e\), the actual residue is \(1\), so no exceptional prime can occur in \(Q\). This proves all the claims. ∎

The elementary proof assumes \(3\mid u\). In the parent problem, normalization and Cassels's quartic Lemma 1.1 yield that assumption for every \(n>3\) with the factor-pair condition. [Companion proof](A235334-multiples-of-three.md) · [J. W. S. Cassels, “A diophantine equation”, p. 11](https://doi.org/10.1017/S0017089500006030)

This is an independently reviewed ordinary proof. The squarefreeness input has a Lean-kernel check. The residue-distribution theorem has no Lean check. The classes permit additional primes congruent to one, so primality of both normalized factors in general remains unresolved. Project snapshot `1802130f1dd8e2b387fb77e9475d80218d2ddf04`, parent statement blob `32d17c25249dd937b0095d3c7b3f06daf1cb765d`. [Parent statement](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/statements/oeis-a235334.lean)
