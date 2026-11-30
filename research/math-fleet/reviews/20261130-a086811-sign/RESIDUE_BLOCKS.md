# Positive divisor blocks for the prescribed modulus in A086811

For \(n\ge2\), let \(M=n\prod_{p\le n}p\), \(C_1=1-x\), and \(C_d=\Phi_d\) for \(d>1\). Write \(w_n(d)=[x^n](C_d+C_d^{-1})/d\). All formulas below omit the target's common positive normalizing factor. The full inequality concerns the sum over **all** divisors of \(M\). The results below evaluate subfamilies of those divisors. They use finite polynomial identities and do not require a compiler or numerical extrapolation.

## Residue identity

For \(d>1\), \(Q_d=(1-x^d)/C_d\) is a polynomial of degree \(d-\varphi(d)<d\). Therefore \(1/C_d=Q_d/(1-x^d)\) has coefficients periodic from degree zero with period \(d\). For \(0\le j<n\), put \(G_j=\gcd(M,n-j)\) and \(T_j=\sum_{d\mid G_j}w_n(d)\). Every \(d\mid G_j\) satisfies \(d\le n\) and \(n\equiv j\bmod d\). The polynomial \(C_d\) has degree less than \(n\) for such \(d>1\). For \(d=1\), \(n\ge2\) gives \(w_n(1)=1\). Consequently

\[
T_j=\sum_{d\mid G_j}\frac{[x^j]C_d^{-1}}d .
\tag{1}
\]

This remains valid if the prime cutoff defining \(M\) is enlarged past \(n\), because every divisor in (1) divides \(n-j\).

## Offsets zero and one

Equation (1) gives \(T_0=\sigma_{-1}(n)\). The integer \(G_1=\operatorname{rad}(n-1)\) is squarefree since \(\gcd(n,n-1)=1\), and \([x]C_d^{-1}=\mu(d)\) including \(d=1\). Hence

\[
T_1=\prod_{p\mid n-1}(1-1/p)=\varphi(n-1)/(n-1)>0.
\]

The trivial divisor participates in both blocks. Their union has weight \(T_0+T_1-1>0\).

## Two more complete offsets

If all primes of a squarefree \(b\) exceed \(j\) and \(\gcd(a,b)=1\), the defining divisor product gives
\[
C_{ab}(x)\equiv C_a(x)^{\mu(b)}\pmod{x^{j+1}}.
\tag{2}
\]
Indeed, among the divisor indices \(\ell\mid ab\) with \(\ell\le j\), only \(\ell\mid a\) can occur, and \(\mu(ab/\ell)=\mu(a/\ell)\mu(b)\). For any squarefree \(D\) supported on such primes, set \(U=\prod_{p\mid D}(1+1/p)\), \(V=\prod_{p\mid D}(1-1/p)\), and \(X=(U+V)/2\). The weights \(1/b\) of divisors \(b\mid D\) with even and odd numbers of prime factors sum to \(X\) and \((U-V)/2\), respectively.

For \(n\ge3\), write \(G_2=2^eD\). All odd primes of \(D\) have exponent one. The exponent \(e\) is zero for odd \(n\), one for \(n\equiv0\bmod4\), and two for \(n\equiv2\bmod4\). In the last case \(v_2(n)=1\) caps \(v_2(M)\) at two. At degree two the coefficients \(([x^2]C_a^{-1},[x^2]C_a)\) for \(a=1,2,4\) are respectively \((1,0),(1,0),(-1,1)\). Equations (1) and (2) give
\[
T_2=(1+\tfrac12\mathbf1_{e\ge1})X-\tfrac14\mathbf1_{e=2}V .
\]
The lower bounds for \(e=0,1,2\) are \(1,3/2,5/4\), respectively. For the last, \(T_2=3U/4+V/2\), and adjoining a prime \(p\) increases it by \((3U/4-V/2)/p>0\). The earlier bounds follow from \(X\ge1\).

For \(n\ge4\), write \(G_3=2^f3^eD\) with primes of \(D\) exceeding three. Here \(f=\mathbf1_{n\ \mathrm{odd}}\), \(h=\mathbf1_{3\mid n}=\mathbf1_{e\ge1}\), and \(t=\mathbf1_{9\mid G_3}=\mathbf1_{n\equiv3\bmod9}\). The exponent \(e\le2\), by the same argument as for \(G_2\). Use \(U,V,X\) for this \(D\), and set \(c=1-f/2\). At degree three the coefficient pairs for \(a=1,3,9\) are respectively \((1,0),(1,0),(-1,1)\). The substitution \(C_{2a}(x)=C_a(-x)\) for odd \(a\), including \(a=1\), reverses the degree-three signs. Applying (2) yields
\[
T_3=c\big((1+h/3)X-tV/9\big)>0.
\tag{3}
\]
In (3), \(X\ge1\) and \(0<V\le1\).

## One positive union for every degree

Let \(W_j\) be the sum over the union of the divisor sets for offsets \(0,\ldots,j\), with each divisor counted once. For \(n\ge3\), intersections through offset two consist of \(1\), and \(2\) in the two even-number blocks if \(n\) is even. Thus
\[
W_2=T_0+T_1+T_2-2-\tfrac12\mathbf1_{2\mid n}.
\]
For \(n\ge4\), the overlap of the new offset-three block with that union consists of \(1\), also \(2\) when \(n\) is odd, and also \(3\) when \(3\mid n\). Every overlap divisor divides a difference in \(\{1,2,3\}\). The weights at \(2\) and \(3\) in these cases are \(-1/2\) and \(+1/3\). Therefore
\[
W_3=W_2+T_3-1+f/2-h/3 .
\]
If \(n\) is odd, \(W_2\ge T_1+h/3\) since \(T_0\ge1+h/3\). The increment satisfies \(W_3-W_2\ge-h/6-t/18\) by (3). Hence \(W_3\ge T_1+h/6-t/18>0\), using \(t\le h\). If \(n\) is even, \(W_2\ge T_1+1/4\) since \(T_0\ge3/2\) and \(T_2\ge5/4\). Equation (3) gives \(W_3-W_2\ge-t/9\), so \(W_3\ge T_1+1/4-t/9>0\). The union through offset one covers the stated \(n=2\) boundary and the union through offset two covers \(n=3\).

## A further disjoint family

For \(2\le j<n\), let \(P_j=\prod_{p\mid n-j,\ p>j}p\). For every \(d>1\) dividing \(P_j\), \(d>j\) so \(j=n\bmod d\). The corresponding divisor families for different \(j\) are disjoint. Equations (1) and (2) with \(a=1\) give \(d\,w_n(d)=1\) when \(\omega(d)\) is even and zero when it is odd. Their total at offset \(j\) is
\[
\tfrac12\left(\prod_{p\mid P_j}(1+1/p)+\prod_{p\mid P_j}(1-1/p)\right)-1\ge0.
\]
All such divisors with \(j\ge4\) are disjoint from the four-offset union, because their least residue is \(j<d\). Adjoining every one of them preserves strict positivity.

## A complete prime sector can be arbitrarily negative

For a prime \(p\le n\), \(1/\Phi_p=(1-x)/(1-x^p)\) and \(\deg\Phi_p<n\). The entire sector consisting of \(1\) and every prime divisor of \(M\) therefore has weight
\[
1+\sum_{p\mid n}1/p-\sum_{p\mid n-1}1/p .
\]
At \(n=31\) this equals \(-1/930\). Along \(n=2^{m!}\) it tends to minus infinity: each odd prime \(p\le m+1\) has \(p-1\mid m!\), hence \(p\mid n-1\) by Fermat's theorem, and the sum of prime reciprocals diverges. This divergence concerns the displayed unnormalized weight. The positive \(T_1\) block shows exactly how divisors with multiple prime factors can cancel the negative terms inside that residue.

The complement of the four-offset union can already be negative. At \(n=4, M=24\) its divisors are \(6,8,12,24\), with weights \(-1/6,0,1/12,0\). Thus it contributes \(-1/12\). The complete positive subfamilies here give no lower bound on the full target without an additional estimate for the complement. The accompanying exact arithmetic check compares the identities with independently expanded cyclotomic polynomials and reciprocals through \(n=256\); the proofs above establish the infinite statements.
