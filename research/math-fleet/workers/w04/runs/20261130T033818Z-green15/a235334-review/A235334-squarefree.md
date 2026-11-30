# Squarefreeness for the A235334 factor-pair condition

Let \(P(n)\) mean that whenever positive integers \(a,b\) satisfy \(ab=n\), their sum \(a+b\) is a square.

**Theorem.** Every positive integer \(n\) satisfying \(P(n)\) is squarefree.

**Proof.** The integers \(1,2,3\) are squarefree. Suppose \(n>3\). The pair \((1,n)\) gives \(n+1=s^2\) with \(s\ge3\). The pair \((s-1,s+1)\) therefore has square sum \(2s=r^2\). Since \(r\) is even, write \(r=2u\), giving \(s=2u^2\) and \(u\ge2\). Thus
\[
 n=(2u^2-1)(2u^2+1)=AQ.
\]
The factors \(A,Q\) are odd and differ by two, so they are coprime.

Suppose a prime \(p\) satisfies \(p^2\mid n\). The full square divides one of \(A,Q\). Write that factor as \(p^2 k\) and the other as \(b\), with \(b,k>0\). Whenever \(p(x+y)\) is a square, \(p\) divides its square root and hence \(p\mid x+y\). Apply this observation to the complementary pairs \((p,pkb)\) and \((pb,pk)\). It follows that
\[
  1+kb\equiv0\pmod p,\qquad b+k\equiv0\pmod p.
\]
Multiplying the second congruence by \(b\) and subtracting the first gives \(b^2\equiv1\pmod p\). On the other hand \(b=p^2k\pm2\), so \(b^2\equiv4\pmod p\). It follows that \(p\mid3\), hence \(p=3\).

Now write \(n=9m\). The pair \((3,3m)\) gives \(3\mid1+m\), so \(m\equiv2\pmod3\). The pair \((9,m)\) would make \(9+m\) a square congruent to \(2\pmod3\). Squares modulo three are \(0\) and \(1\). This contradiction excludes every prime square divisor. ∎

**Scope and verification.** This is an elementary structural consequence for the parent problem. Whether both normalized factors must be prime remains unresolved here. The argument uses no published quartic classification. The guarded standalone Lean source is `A235334Squarefree.lean`, SHA-256 `acadb03dbd7da7e7e2f93dc7997837559b7329001603c27a7d0d3fcc70feb32c`. On pinned Lean 4.33.1, the full file compiled in 5.326 seconds, and a separate file imported it and checked the exact theorem in 3.122 seconds. Both checks exited zero and reported only `propext`, `Classical.choice`, and `Quot.sound`. The diagnostic ran at commit `5c77a749654fb7cc3d88ab24914cd7f2f2ef3544`. An earlier version failed while computing squarefreeness for the small integers. The repaired proof uses the squarefreeness of one and of the primes two and three explicitly. This verifies the structural theorem as a project diagnostic. Official catalog acceptance remains separate. [Lean run 46364701608, job 141667571884](https://github.com/tharunekam/open-math-agents/actions/runs/46364701608/job/141667571884)

The parent statement is pinned to Git blob `32d17c25249dd937b0095d3c7b3f06daf1cb765d` in project snapshot `1802130f1dd8e2b387fb77e9475d80218d2ddf04`. The associated reduction has Git blob `6e1dcff022eaa88e782db2d96e46ab0a11149445`. [Parent statement](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/statements/oeis-a235334.lean) · [Registered reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
