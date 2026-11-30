# An explicit cofactor bound for a possible A235334 counterexample

**Theorem.** Write \(u=kv\), where \(k\ge1\) and \(v=p^e\) is any prime power with \(e\ge1\). Set \(A=2u^2-1,\ Q=2u^2+1,\ n=AQ\). Suppose every positive complementary divisor pair of \(n\) has square sum and \(A\) is composite. Then
\[
u\le (4k)^{24}.
\]
No coprimality assumption on \(k\) and \(p\) is needed. Thus for every fixed cofactor \(k\) only finitely many parameters \(u=kp^e\) can violate corrected A235334 H1, with both \(p\) and \(e\) unrestricted. Equivalently, removing any prime-power divisor of a counterexample leaves a cofactor at least \(u^{1/24}/4\). The constants are chosen for simplicity.

## Complementary square roots

Put \(U=u^2\). First, \(A\) is squarefree. Indeed, suppose \(r^2\mid A\) for a prime \(r\), and put \(m=n/r^2\). The complementary pairs \((r,rm)\) and \((rQ,r m/Q)\) have square sums. For a square \(rz\), primality of \(r\) implies \(r\mid z\). Thus \(m\equiv-1\bmod r\) and \(Q+m/Q\equiv0\bmod r\), giving \(Q^2\equiv1\bmod r\). Since \(Q\equiv2\bmod r\), this forces \(r=3\), but \(3\nmid 2u^2-1\). This proves the claim.

Let \(B\) be the least prime divisor of the composite \(A\) and \(C=A/B\). Hence \(2\le B<C\). Using the pairs \((B,QC),(C,QB)\), take positive square roots \(x,y\) with
\[
x^2=B+QC,\quad y^2=C+QB,\quad (x-y)(x+y)=2U(C-B),\quad x^2+y^2=2(U+1)(B+C).
\]
In particular \(x>y\), and \(B(B+C)\le2BC=4U-2\). Consequently
\[
B(x+y)^2\le 4(U+1)(4U-2)=16U^2+8U-8. \tag{1}
\]
If \(v\le4k\), then \(u\le4k^2<(4k)^{24}\). In the rest of the proof \(v>4k\), so \(U\ge9\) and \(B+1\le\sqrt{2}kv+1<v^2/2\). For the strict inequality use \(k<v/4,\ \sqrt2<3/2,\ v\ge5\).

## Isolating the prime power

Let \(f=\min(v_p(x),v_p(y))\), where \(v_p(z)\) is the exponent of \(p\) dividing a positive integer \(z\). For \(p\) odd, the smaller of \(v_p(x-y),v_p(x+y)\) is \(f\). For \(p=2\), it is at most \(f+1\). Divide \(x,y\) by \(p^f\) to see this: at least one quotient is a unit; an odd prime cannot divide both their sum and difference, and if both quotients are odd one of their sum and difference is exactly \(2\bmod4\). If their parities differ, both sum and difference are odd.

For every power \(w=p^j\) which divides both \(x\) and \(v\), the equalities \(x^2=B+QC\), \(Q=2U+1\) and \(BC=2U-1\) give \(B+C\equiv0\bmod w^2\), hence \(B^2\equiv1\bmod w^2\). If \(p\) is odd, one of \(B-1,B+1\) is divisible by \(w^2\). If \(p=2\) and \(w>1\), one is divisible by \(w^2/2\), since \(B\) is odd and the two factors differ by two. If \(f\ge e\), taking \(w=v\) contradicts \(0<B-1<B+1<v^2/2\). Thus \(f<e\).

Put \(t=p^f\), allowing \(t=1\). Applying this same congruence with \(w=t\) shows that
\[
B=(b/2)t^2+s,\qquad b\in\mathbb Z_{>0},\quad s\in\{-1,1\}.
\]
For \(t=1\) take \(s=1,\ b=2(B-1)\). In particular \(t^2\le2(B+1)\le3B\). From \((x-y)(x+y)=2U(C-B)\), and the bounds on the smaller valuation, at least one of the two positive edges \(x-y,x+y\) has the form
\[
E=h v^2/t,\qquad h\in\mathbb Z_{>0}.
\]
At \(p=2\) the factor \(2\) in the product supplies the extra valuation needed. Inserting \(E\le x+y\) in (1) gives \(h^2B\le17k^4t^2\). We will use the following immediate bounds:
\[
B/t^2\le17k^4,\qquad h^2\le51k^4,\qquad b\le36k^4. \tag{2}
\]

## A real estimate and an integer gap

The identities \(B x^2=4U^2+B^2-1\) and \(B y^2=2U-1+(2U+1)B^2\) give
\[
0\le x\sqrt B/U-2\le B^2/(4U^2)\le B/u,\qquad y\sqrt B/U\le2B/u .
\]
For the second bound use \(U\ge1\) and \(2+3B^2\le4B^2\); for the first use \(B\le\sqrt{2}u\). Thus \(|E\sqrt B/U-2|\le3B/u\). By (1), \(E\sqrt B/U+2\le\sqrt{17}+2<7\), so
\[
\left|\frac{h^2B}{k^4t^2}-4\right|\le21B/u. \tag{3}
\]
The integer \(h^2B-4k^4t^2\) is nonzero: equality would make the prime \(B\) a rational square. In particular
\[
u\le21k^4t^2B. \tag{4}
\]

## Small and large ratios

Let \(D=v/t^2=p^{e-2f}\). This is either a positive integer or a reciprocal of one. Since \(B<\sqrt2 k v\) and \(t^2\le3B\), we have \(D>1/(5k)\).

If \(D\le2000k^7\), write \(D=c/d\) in lowest terms. Then \(c\le2000k^7\) and \(d\le5k\). We have \(BC=2k^2(c/d)^2t^4-1\) and \(bt^2\equiv-2s\bmod B\). Multiplying the first identity by \(d^2b^2\) and substituting the second gives
\[
B\mid 8k^2c^2-b^2d^2.
\]
The integer on the right cannot vanish, because \((bd)^2=2(2kc)^2\) has no positive integer solution. Using (2) yields \(B\le 8k^2(2000k^7)^2+(36k^4)^2(5k)^2<33{,}000{,}000\,k^{16}\). Then
\[
u=kDt^2\le k(2000k^7)(3B)<198{,}000{,}000{,}000\,k^{24}<(4k)^{24}.
\]

Suppose instead \(D>2000k^7\). Then \(D\) is an integer and \(t^2\mid v\). We show \(t^2\le256k^4\). Assume the contrary. Substituting \(B=(b/2)t^2+s\) into (3) gives
\[
|h^2b-8k^4|
\le42k^4 B/u+2h^2/t^2
\le714 k^7/D+102k^4/t^2<1,
\]
where \(B/u=(B/t^2)/(kD)\) and (2) was used. Integrality forces \(h^2b=8k^4\).

Put \(M=t^2/\gcd(2,t^2)\). We have \(B\equiv s\bmod M\); for odd \(t\) use \(2B=bt^2+2s\) and invert 2, and for even \(t\) use \(B=bM+s\). Since \(BC=2U-1\), also \(C\equiv-s\bmod M\). Write \(X=x/t\). The other edge besides \(E=h v^2/t\) is \(2k^2t(C-B)/h\). The sum of the two edges is \(2x\), so
\[
2hX=h^2 v^2/t^2+2k^2(C-B)\equiv-4k^2s\pmod M .
\]
Here \(M\mid v^2/t^2\) follows from \(t^2\mid v\). Therefore \(4h^2X^2\equiv16k^4\bmod M\). On the other hand, from \(Bx^2=4U^2+B^2-1\) we obtain
\[
4BX^2=b^2t^2+4sb+16U^2/t^2\equiv4sb\pmod M.
\]
Since \(B\equiv s\) and \(s=\pm1\), we have \(4X^2\equiv4b\bmod M\). Together these congruences imply \(M\mid4h^2b-16k^4=16k^4\). This contradicts \(M\ge t^2/2>128k^4\), proving \(t^2\le256k^4\). Now (2) gives \(B\le4352k^8\), and (4) yields
\[
u\le21\cdot256\cdot4352\,k^{16}<(4k)^{24}.
\]
This proves the announced bound in every case.

## Scope

This is a necessary condition for a counterexample to corrected A235334 H1. For each fixed \(k\), it is effective, though the displayed bound can be very large. The unrestricted primality claim for \(A\) remains unresolved. The separate all-prime-powers theorem excludes every counterexample when \(k=1\), including the parameters below this bound. The as-registered H1 fails at \(u=1\), whereas the source parent requires \(n>3\).

Repository snapshot **tharunekam/open-math-agents** at **1802130f1dd8e2b387fb77e9475d80218d2ddf04**. The parent has Git blob **32d17c25249dd937b0095d3c7b3f06daf1cb765d** and the reduction has Git blob **6e1dcff022eaa88e782db2d96e46ab0a11149445**. This is an ordinary proof. A Lean-kernel or official-checker result remains outstanding. [Pinned reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/oeis-a235334.R1.lean)
