# Stability of the full coefficient under adjoining large primes

These are ordinary mathematical proofs. Their status is separate from the kernel-checked integrality theorem. The sole project repository is tharunekam/open-math-agents. No historical novelty claim is made.

## Target

For positive integers \(m,d\), use
\[
 C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\quad
 S_m(x)=\sum_{d\mid m}\frac{C_d(x)+C_d(x)^{-1}}{2d},\quad
 s_m(k)=[x^k]S_m(x).
\]
Here \(C_1=1-x\), and \(C_d=\Phi_d\) for \(d>1\). Set
\(M_n=n\prod_{p\le n}p\), \(D_n=\prod_{p\le n}(1+1/p)\), and \(e_n=s_{M_n}(n)/D_n\).
The catalogue expression is \(n\prod_{p\le n}(p+1)e_n\) for every prime \(q>n\). Its remaining sign assertion is \(s_{M_n}(n)\ge0\) for all \(n\ge2\).

## Theorem 1. A positive aggregate for every index

Let \(R\) consist of the primes in \((n/2,n]\), \(L=\prod_{p\in R}p^{v_p(M_n)}\), and \(D_R=\prod_{p\in R}(1+1/p)\).
For all \(n\ge2\),
\[
 \frac{s_L(n)}{D_R}
 =\frac12\left(1-\sum_{\substack{n/2<p<n\\p\ {\rm prime}}}\frac1{p+1}
                 -\frac{\mathbf1_{n-1\ {\rm prime}}}{n}\right).
\]
It equals \(1/2\) for \(n=2\), \(1/6\) for \(n=3\), and is at least \(1/4\) for every \(n\ge4\). Equality in the last bound occurs at \(n=4\).

**Proof.** For a squarefree product \(d\) of primes from \(R\), the two orientations, in some order, are \((1-x)^{-1}\prod_{p\mid d}(1-x^p)\) and its reciprocal modulo \(x^{n+1}\). The product and the sum of any two distinct primes in \(R\) exceed \(n\), as does twice any such prime. Averaging with weight \((1/d)/D_R\) includes each prime independently with probability \(w_p=1/(p+1)\). The first orientation has coefficient \(1-\sum_{p\in R}w_p\). The second has coefficient \(\mathbf1_{n\in R}w_n-\mathbf1_{n-1\in R}w_{n-1}\), with missing terms interpreted as zero. Primality of \(n-1\) implies \(n-1\in R\) for \(n\ge3\). The sole possible square factor is \(p^2\) at \(p=n\) prime, and it contributes the vanishing linear coefficient of a symmetric pair. This proves the identity.

For \(n\ge4\) let \(h=\lfloor n/2\rfloor\ge2\). Every prime in \((n/2,n)\) is odd, lies strictly between \(h\) and \(2h\), and has \(p+1\ge h+2\). There are at most \(h/2\) odd integers in that interval. The quantity subtracted from one is at most
\[
 \frac{h}{2(h+2)}+\frac1{2h}\le\frac12 .
\]
The boundary values follow by substitution.

This sector contributes \((s_L(n)/D_R)\prod_{p\le n/2}(1+1/p)^{-1}\) to \(e_n\). At \(n=5\) it contributes \(1/4\) while \(e_5=1/8\), so the complementary divisors contribute \(-1/8\).

## Theorem 2. Stability for a fixed small modulus

Fix any positive integer \(K\), an integer \(\sqrt n<y<n\), and any set \(P\) of primes in \((y,n]\) coprime to \(K\). Put
\[
 L=K\prod_{p\in P}p^{1+v_p(n)},\quad D_P=\prod_{p\in P}(1+1/p),\quad
 \lambda=\sum_{p\in P}\frac1{p+1},\quad W=n\sum_{p\in P}\frac1{p(p+1)} .
\]
For \(d\mid K\), let \(B_d\ge1\) bound the absolute coefficients of \(C_d^{-1}\), \(J_d=\sum_{i\ge1}|[x^i]C_d|\), and \(T_d=1+J_d\). Such bounds exist because \(C_d\) is a polynomial, and \(C_d^{-1}=((1-x^d)/C_d)/(1-x^d)\) has periodic coefficients, including \(d=1\). Put \(B_*=\max_{d\mid K}B_d\). Then
\[
 \left|\frac{s_L(n)}{D_P}-s_K(n)-
    \sum_{\substack{p\in P\\p\mid n}}\frac{s_K(n/p)}{p(p+1)}\right|
 \le \sum_{d\mid K}\frac{B_d}{2d}
 \left(e^{J_d\lambda}-1+
       \frac{T_d}{y+1}e^{2\sqrt{B_d W}}\right). \tag{1}
\]
The extra sum has at most one term and is omitted for an extension with all prime exponents one. For every \(A>16B_*\log 2\), taking \(y=\lceil A n/(\log n)^3\rceil\) gives
\[
 \frac{s_L(n)}{D_P}=s_K(n)+o(1)\quad(n\longrightarrow\infty)
\]
uniformly over all the indicated subsets \(P\), for fixed \(K,A\).

**Squarefree extension.** Put \(U=C_d\). For squarefree \(t\) supported on \(P\), the prime product identity \(C_{pd}(x)=C_d(x^p)/C_d(x)\) gives
\[
 C_{dt}(x)=\prod_{u\mid t}U(x^u)^{\mu(t/u)} .
\]
Any \(u\) containing two primes of \(P\) exceeds \(n\) and contributes one modulo \(x^{n+1}\). Summing the two orientations removes the overall sign \(\mu(t)\) in their exponents. Averaging over \(t\) with weight \(1/(tD_P)\) yields the half-sum over \(s=\pm1\) of
\[
 U(x)^s H_s(x),\qquad H_s(x)=
 \prod_{p\in P}\left(1+w_p(U(x^p)^{-s}-1)\right),\quad w_p=(p+1)^{-1}. \tag{2}
\]
The interchange of orientations takes place inside each symmetric pair.

For \(s=-1\), each factor increment has absolute coefficient sum \(w_pJ_d\). Multiplying by the bounded series \(U^{-1}\) gives
\[
 |[x^n]U^{-1}(H_--1)|\le B_d(e^{J_d\lambda}-1).
\]
For \(s=1\), define the nonnegative polynomial
\[
 V(x)=B_d\sum_{p\in P}w_p\sum_{1\le j\le n/p}x^{jp}.
\]
The coefficients of \(H_+-1\) through degree \(n\) are bounded in absolute value by those of \(\exp(V)-1\). Indeed, replace each factor increment by its coefficientwise absolute majorant \(V_p\), and use \(1+V_p\preceq e^{V_p}\). Every \(1\le k\le n\) is divisible by at most one prime of \(P\). Consequently every coefficient of \(V\) is at most \(B_d/(y+1)\). For \(t>0\) and \(\rho=e^{-t/n}\), its coefficient sum at \(\rho\) satisfies
\[
 V(\rho)\le B_d\sum_{p\in P}\frac{w_p}{e^{tp/n}-1}\le B_dW/t.
\]
By convolution, the largest coefficient of \(V(\rho x)^j\) is at most \((B_d/(y+1))(B_d W/t)^{j-1}\). Sum this bound with \(1/j!\), then undo the tilt through degree \(n\). The resulting bound on each coefficient of \(H_+-1\) is \(B_d e^{t+B_dW/t}/(y+1)\). Take \(t=\sqrt{B_dW}\) when \(W>0\); for empty \(P\) the error is zero. Multiplication by the fixed polynomial \(U\) costs at most \(T_d\). Summing both orientations with weights \(1/(2d)\) gives the right side of (1).

**Extra canonical exponent.** At most one prime \(p\in P\) divides \(n\), necessarily to exponent one. For squarefree \(u\) supported on the other primes, \(C_{dp^2u}(x)=C_{dpu}(x^p)\). As \(n/p<y\), the symmetric pair in degree \(n/p\) is that of \(C_d\), independently of \(p,u\). Summing the weights and dividing by \(D_P\) gives exactly \(s_K(n/p)/(p(p+1))\). The coefficients of \(S_K\) are uniformly bounded.

**Uniform asymptotics.** Every prime in \((m,2m]\) divides \(\binom{2m}{m}\le4^m\) for integers \(m\ge2\). Such primes number at most \(2m\log2/\log m\). Summing over dyadic intervals from \(y\) gives
\[
 W\le\frac{4(\log2)n}{y\log y},
 \qquad \lambda\le\frac{2\log2}{\log y}\left\lceil\log_2(n/y)\right\rceil .
\]
For the stated \(y\), \(\lambda=o(1)\) and \(W\le(4\log2/A+o(1))(\log n)^2\). Thus \(e^{2\sqrt{B_*W}}/(y+1)\to0\) under the strict condition on \(A\). The extra prime-power contribution is \(O_K(y^{-2})\).

**A sector of the canonical modulus.** Take \(K=6\), all primes in \((y,n]\), and \(A>16\log2\). Then \(L\mid M_n\) for all sufficiently large \(n\), and every \(B_d\) for \(d\mid6\) may be taken as one. For \(n\ge3\), the values of \(s_6(n)\) in residues \(0,1,2,3,4,5\bmod6\) are
\[
 1,\quad 1/6,\quad 3/4,\quad 1/3,\quad 1/2,\quad 1/4 .
\]
Indeed the four polynomial summands vanish above degree two. The reciprocals of \(1-x,1+x,1+x+x^2,1-x+x^2\) give the displayed values. Thus \(s_L(n)/D_P\ge1/6-o(1)\) and this complete divisor sector is eventually strictly positive. With \(K=1\), the limit is \(1/2\).

## Exact finite verification

Write \(d=\ell r\) with \(r=\operatorname{rad}d\). Divisors of \(M_n\) are in bijection with pairs \(\ell\mid n,\ r\mid\prod_{p\le n}p\) satisfying \(\operatorname{rad}\ell\mid r\). The Möbius product gives \(C_d(x)=C_r(x^\ell)\). Hence
\[
 e_n=\sum_{\ell\mid n}\frac1{2\ell}\mathbb E\left[
   \mathbf1_{\operatorname{rad}\ell\mid r}[x^{n/\ell}](F_r+F_r^{-1})\right],
 \quad F_r=\prod_{j\mid r}(1-x^j)^{-\mu(j)}=C_r^{-\mu(r)} ,
\]
where prime memberships of \(r\) are independent with probabilities \(1/(p+1)\). The degree-one pair coefficient vanishes.

For a prefix ending at \(N\), fix \(\ell\) and set \(u=\lfloor N/\ell\rfloor\). Enumerate only prime choices through \(\sqrt u\). For their selected product \(B\), the factor for an optional \(p\in(\sqrt u,u]\) in orientation \(s\) is \((p+F_B(x^p)^{-s})/(p+1)\), by the same truncation as (2). A forced \(p\mid\ell\) in that interval instead has factor \(F_B(x^p)^{-s}/(p+1)\). Forced \(p>u\) contributes \(1/(p+1)\). Forced primes at most \(\sqrt u\) must be selected with their actual weight. All other primes above \(u\) have no effect. Optional primes above the individual \(n\) also have factor one through the coefficient requested. This proves the exact formula implemented in verify_cutoff.py.

The prefix through 512 has 511 positive full coefficients at \(2\le n\le512\); its minimum is
\[
 e_{211}=\frac{26380207170840134861140277244826762273}{2111119526352109016190783877766184960000}.
\]
At the negative fourth-order index, the full scalar is
\[
 e_{106}=\frac{28769568774539206967}{788792245221685985280}>0 .
\]
The table stores every exact normalized rational and scaled integer. Direct enumeration over the defining modulus, using the independent Ramanujan recurrence for each orientation, agrees through index 20. These are finite computations. Run python verify_cutoff.py 512 --direct 20 --output full_coefficients_512.json from this directory.

## Remaining issue

The estimates control adjoining rough primes to each fixed core. The constants \(B_d,J_d,T_d\) depend on \(d\); (1) gives no summable control when cores run through all divisors built from primes at most \(y\). Bounds averaged over those cores, or an alternative signed comparison, would be needed to extend the argument to the full canonical modulus. The complement can already be negative at \(n=5\).

## Source pins

- w07 normalized coefficient, same repository, commit 75fe60b44c9b73913f62e6a7142aade8dd1f9cc0, research/math-fleet/workers/w07/runs/20261130T035513Z/math/NONNEGATIVITY_REDUCTIONS.md.
- w10 full modulus convention, same repository, research/math-fleet/workers/w10/runs/20261130T040152Z/prime-power-sign-reduction/PRIME_POWER_REDUCTION.md.
- w03 earlier sign bounds, same repository, a667ae3ec8ec9390d0f9b71c131f06483d52a6eb, research/math-fleet/workers/w03/runs/20261130T035409Z/CHECKPOINT.md.
- Gallot, Moree and Hommersom, Value distribution of cyclotomic polynomial coefficients, arXiv:0803.2483, for the normalized cyclotomic products and coefficient averages.

## Theorem 3. Inclusion of the primes two and three at every index

For \(n\ge2\), let \(P\) be **any** subset of the primes in \((n/2,n]\) coprime to 6. Then
\[
 L=6\prod_{p\in P}p^{1+v_p(n)}
 \quad\Longrightarrow\quad s_L(n)>0 .
\]
For \(n\ge3\), \(L\) divides the canonical \(M_n\). Hence this gives an all-index positive sector including every divisor of 6 and every subset of the selected large primes. The number of optional large primes is unrestricted.

**Affine formula for any fixed core.** In this paragraph \(K\) is any positive integer coprime to \(P\), with \(L\) defined using \(K\) in place of 6. Define
\[
 U_K(k)=\sum_{d\mid K}\frac{\mu(d)}{2d}[x^k](C_d-C_d^{-1}).
\]
For a prime \(p>n/2\), only the linear term in \(C_d(x^p)^{\pm1}-1\) can occur. Two such increments have product of degree greater than \(n\). The linear coefficient of \(C_d\) is \(-\mu(d)\) by its defining product, and that of the reciprocal is \(\mu(d)\). Thus (2), also valid in this range by the same product truncation, gives
\[
 \frac{s_L(n)}{D_P}=s_K(n)+\sum_{p\in P}\frac{U_K(n-p)}{p+1}. \tag{3}
\]
The only possible extra square is at \(p=n\), and its contribution is \(s_K(1)/(p(p+1))=0\). The product truncation for this interval also holds at \(n=2,3\), because any two eligible distinct primes have product larger than \(n\).

**Core calculation.** For \(K=6\) the four polynomials are \(1-x,1+x,1+x+x^2,1-x+x^2\); their reciprocal coefficients repeat respectively as \((1),(1,-1),(1,-1,0),(1,1,0,-1,-1,0)\). Direct substitution into \(U_6\) gives \(U_6(0)=0,U_6(1)=-2,U_6(2)=-1/3\). For \(k\ge3\) the period-six table is
\[
 \begin{array}{c|rrrrrr}
 k\bmod6&0&1&2&3&4&5\\\hline
 s_6(k)&1&1/6&3/4&1/3&1/2&1/4\\
 U_6(k)&-1/6&-1&-1/4&-1/2&-1/3&-3/4
 \end{array}
\]
In particular \(s_6(2)=1\) separately. These are full scalar coefficients.

For odd \(n\ge5\), \(s_6(n)\ge1/6\), while all the degrees \(n-p\) are even and have \(U_6(n-p)\ge-1/3\). The \(p=n\) term vanishes. With \(h=\lfloor n/2\rfloor\), Theorem 1's elementary count gives
\[
 \frac{s_L(n)}{D_P}\ge\frac16-\frac{h}{6(h+2)}=\frac1{3(h+2)}>0 .
\]
For even \(n\ge6\), \(s_6(n)\ge1/2\). All relevant values of \(U_6\) are at least \(-1\), except \(U_6(1)=-2\). This exception can contribute an extra loss at most \(1/n\). Therefore
\[
 \frac{s_L(n)}{D_P}\ge\frac12-\frac h{2(h+2)}-\frac1{2h}
 =\frac{h-2}{2h(h+2)}>0 .
\]
At \(n=2,3,4\), the set \(P\) is empty, and \(s_6(n)=1,1/3,1/2\), respectively. This proves the stated universal result.

## Theorem 4. The three-prime core \(K=30\) at every index

For all \(n\ge2\) and every subset \(P\) of the primes in \((n/2,n]\) coprime to 30,
\[
 s_{30\prod_{p\in P}p^{1+v_p(n)}}(n)>0 .
\]
This is a divisor sector of \(M_n\) for \(n\ge5\). The proof combines a uniform inequality for every \(n>226\) with exact checks for the 225 smaller indices. It bounds the worst possible subset \(P\) at each index.

Here is the residue argument, useful for other squarefree cores \(K\) as well. For \(K=30\), let \(h=\varphi(30)=8\). Beyond degree \(h\), the fixed polynomial pieces of \(s_K(k)\) and \(U_K(k)\) vanish. Their reciprocal pieces are \(K\)-periodic, so let \(s_\infty(r)\), \(u_\infty(r)\) be their tails at residue \(r\) modulo \(K\). Let
\[
 V(r)=\sum_{a\in(\mathbb Z/K)^\times}\max(0,-u_\infty(r-a)),\quad
 \delta=\min_r(s_\infty(r)-V(r)/K),\quad
 E=\sum_{k=0}^h|U_K(k)-u_\infty(k\bmod K)|.
\]
The exact finite tables give
\[
 \delta=29/360,\qquad \max_r V(r)=147/20,\qquad E=7/4 .
\]
Indeed one can reconstruct both 30-entry tail tables from the literal products for the eight divisors of 30, truncated through 59. The certificate and its exact integer/rational replay are in core30_certificate.json and certify_core30.py.

In an interval of length \(n/2\), a single residue class modulo \(K\) occurs at most \(n/(2K)+1\) times. Every \(p\in P\) has \(1/(p+1)\le2/n\), and belongs to a unit residue class. Bounding the negative tail contributions in (3) residue by residue, then correcting the few \(n-p\le h\) at most once each, gives for all \(n>h\)
\[
 \frac{s_L(n)}{D_P}\ge s_\infty(n)-\frac{V(n)}K-
       \frac{2}{n}(V(n)+E)
 \ge\frac{29}{360}-\frac{91}{5n}.
\]
This is positive for \(n>226\). For \(2\le n\le226\) a minimizing subset consists of those eligible primes with \(U_K(n-p)<0\), by (3). Primes with zero correction may also be included. Exact calculation through degree 226 gives a strictly positive minimum \(317/3600\) at \(n=31\). These initial cases together with the uniform bound prove the theorem. Its sign concerns the whole fixed-core-plus-large-primes sector, not a conditional choice requiring every small prime of the core to divide the sampled divisor.

