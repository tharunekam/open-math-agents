# Arbitrary powers of 2 over the four-prime family {3,5,7,r}

Status: ordinary mathematical proof with an exact author certificate.
The previously reviewed parent packets remain unchanged. Independent
review, when completed, is recorded separately. This packet contains no
Lean theorem or official catalogue acceptance.

## 1. Exact statement and definitions

Work in the formal power series ring \(\mathbb Q[[x]]\), with the fixed
normalization

\[
C_1(x)=1-x,\qquad C_d(x)=\Phi_d(x)\quad(d>1),
\]
\[
h_d(n)=[x^n]\frac{C_d(x)+C_d(x)^{-1}}2,\qquad
S_M(x)=\sum_{d\mid M}\frac{C_d(x)+C_d(x)^{-1}}{2d},
\qquad s_M(n)=[x^n]S_M(x).
\]

**Theorem.** For every prime \(r>7\), every five nonnegative integers
\(a,b,c,d,e\), and every integer \(n\ge2\),

\[
\boxed{\displaystyle
s_{2^a3^b5^c7^d r^e}(n)\ge\frac{29}{327040}>0.}
\tag{1}
\]

All five exponents and the coefficient degree are unbounded. Zero
exponents are included. The first three possible odd prime factors are
specifically \(3,5,7\); the fourth prime varies without an upper bound.

The parent four-prime theorem proves the odd-modulus case and a corollary
with one factor of 2. The new content of (1) permits arbitrary powers of 2
while keeping the same lower bound as that corollary. The complete divisor
average is used throughout, including all negative summands.

This remains an auxiliary family for A086811. The canonical modulus
\(M_n=n\prod_{p\le n}p\) has five distinct odd prime factors as soon as
\(n\ge13\). The unrestricted canonical positivity statement and arbitrary
sets of four odd primes are outside (1).

## 2. Bounds inherited from the frozen parent proofs

For the rest of the proof put

\[
N=3^b5^c7^d r^e,\qquad N_0=3^b5^c7^d,
\qquad L=\frac{29}{163520},\qquad \delta=\frac L2.
\]

The exact result in `../four-prime-probe/FOUR_PRIME_FAMILY.md` gives

\[
s_N(k)\ge L\qquad(k\ge2).
\tag{2}
\]

Its added-prime estimate also gives

\[
|s_N(k)-s_{N_0}(k)|\le\frac{131}{48(r-1)}\qquad(k\ge1).
\tag{3}
\]

The parent states the application for degrees at least two. Degree one
also satisfies (3): each \(C_d\) has constant term one, so its linear
coefficient cancels that of its reciprocal. Thus

\[
h_d(1)=0,\qquad s_M(1)=0
\tag{4}
\]

for every positive \(d,M\). This observation also fixes every later use of
degree one in a negative term.

For completeness, the constant in (3) sums the already proved absolute
coefficient bounds for the new supports containing \(r\):

\[
\frac12+
\left(\frac12+\frac14+\frac16\right)+
\left(\frac2{2\cdot4}+\frac2{2\cdot6}+\frac4{4\cdot6}\right)
+\frac{35}{2\cdot4\cdot6}=\frac{131}{48}.
\]

The complete positive-power weight for a prime \(p\) is at most
\(1/(p-1)\). The quaternary height bound 35 in that parent proof follows
directly from
\(C_{105r}=C_{105}(x^r)/C_{105}(x)\), the polynomial coefficient norm
\(\|C_{105}\|_1=35\), and reciprocal height at most one. The binary and
ternary height inputs, including their odd-prime hypotheses, were already
checked against primary sources in the frozen parent packets. No new
external height theorem is used here.

The positive-degree bounds \(1/2,1,2\) for the seven nonempty supports of
\(\{3,5,7\}\) give

\[
s_{N_0}(k)\le\frac12+
\frac12\left(\frac12+\frac14+\frac16\right)+
\left(\frac1{2\cdot4}+\frac1{2\cdot6}+\frac1{4\cdot6}\right)
+\frac2{2\cdot4\cdot6}=\frac54.
\]

The certificate checks these seven bounds directly on the complete
polynomial prefixes and reciprocal periods. Using (3) and \(r\ge11\),

\[
s_N(k)\le\frac54+\frac{131}{480}=\frac{731}{480}=:U
\qquad(k\ge1).
\tag{5}
\]

## 3. The exact dyadic reduction and its infinite tail

Write \(n=2^t m\), where \(m\) is odd and positive. For odd \(d\), including
\(d=1\) under the fixed convention,

\[
C_{2d}(x)=C_d(-x),\qquad
C_{2^j d}(x)=C_{2d}(x^{2^{j-1}})\quad(j\ge1).
\]

Summing over every divisor gives the exact identity

\[
s_{2^aN}(n)=s_N(n)+
\sum_{j=1}^{\min(a,t+1)}2^{-j}(-1)^{n/2^{j-1}}
s_N(n/2^{j-1}).
\tag{6}
\]

When \(a=0\), equation (2) applies. When \(1\le a\le t\), all extra terms
in (6) are nonnegative and have degree at least two, so (2) again suffices.
When \(t=0\) and \(a\ge1\), (6) is \(s_N(n)/2\ge\delta\).

It remains to treat \(a\ge t+1\), \(t\ge1\). Define

\[
\mathcal D_t f(m)=\frac32 f(2^t m)
+\sum_{\ell=1}^{t-1}2^{-(t-\ell+1)}f(2^\ell m)
-2^{-(t+1)}f(m).
\tag{7}
\]

Then the remaining coefficient in (6) is exactly
\(\mathcal D_t(s_N)(m)\). The positive weights sum to \(2-2^{-t}\), and
the absolute weights sum to

\[
\alpha_t=2-2^{-(t+1)}.
\tag{8}
\]

All positive terms in (7) have degree at least two. Therefore (2) and (5)
give

\[
\mathcal D_t(s_N)(m)
\ge (2-2^{-t})L-2^{-(t+1)}U.
\]

The right side increases with \(t\). In particular, for every \(t\ge12\),

\[
\mathcal D_t(s_N)(m)
\ge\frac{84769}{502333440}>\delta.
\tag{9}
\]

This proves the entire infinite dyadic tail using the established odd
theorem. No assumption about the distribution of primes or coefficient
signs is introduced.

## 4. A small finite remainder for the fourth prime

The frozen fixed-support dyadic theorem gives
\(\mathcal D_1(s_{N_0})(m)\ge3/20\) for all odd \(m\ge1\) and arbitrary
exponents in \(N_0\). Its exact envelopes also give the next four base
bounds below. The same finite polynomial-prefix and periodic-tail
calculation, detailed in Section 5, supplies \(t=6,\ldots,11\).

Let \(\beta_t\) be the resulting lower bound for
\(\mathcal D_t(s_{N_0})(m)\). Equations (3), (7), and (8) imply

\[
\mathcal D_t(s_N)(m)
\ge\beta_t-\frac{131\alpha_t}{48(r-1)}.
\tag{10}
\]

For each listed threshold \(R_t\), the right side at \(r=R_t\) is already
at least \(\delta\), and it increases with \(r\). The remaining primes are
exactly those with \(11\le r<R_t\).

| \(t\) | \(\beta_t\) | \(R_t\) | Bound in (10) at \(R_t\) | Minimum over the finite cases, after repair |
|---:|---:|---:|---:|---:|
| 1 | 3/20 | 37 | 599/34560 | 113/76440 |
| 2 | 29/140 | 29 | 437/17920 | 1/20 |
| 3 | 143/672 | 29 | 515/21504 | 95/1232 |
| 4 | 53/168 | 19 | 365/21504 | 905/4928 |
| 5 | 1439/4480 | 19 | 39353/1935360 | 17/88 |
| 6 | 9047/26880 | 19 | 44531/1290240 | 1467/7040 |
| 7 | 9097/26880 | 19 | 277001/7741440 | 4441/21120 |
| 8 | 7349/21504 | 17 | 2581/2752512 | 31567/147840 |
| 9 | 919/2688 | 17 | 1671/1835008 | 36107/168960 |
| 10 | 73721/215040 | 17 | 97001/55050240 | 338533/1576960 |
| 11 | 98403/286720 | 17 | 231017/110100480 | 135615/630784 |

There are 37 finite \((t,r)\) cases: seven at \(t=1\), five each at
\(t=2,3\), three each at \(t=4,5,6,7\), and two each at
\(t=8,9,10,11\). Exact trial division generates their prime lists. The
largest fourth prime needed in the finite calculation is 31.

## 5. Why the finite envelope covers every odd exponent and degree

This is the same mass-envelope principle as in the frozen dyadic proof,
now applied to either three or four primes. The argument is included to
specify the universal quantifiers.

Fix a prime support \(P\), a nonempty subset \(T\subseteq P\), and put
\(D=\prod_{p\in T}p\). For \(V\subseteq T\), define

\[
c_{t,T}(V)=\min\{\mathcal D_t(h_D)(k):
k\ge1\text{ odd},\ p\nmid k\ (p\in V),\ p\mid k\ (p\in T\setminus V)\}.
\tag{11}
\]

For \(k\ge D\), every polynomial term in this kernel has vanished, since
\(\deg C_D=\varphi(D)<D\). The reciprocal coefficient sequence has period
\(D\), as follows from

\[
C_D(x)^{-1}=\frac{(1-x^D)/C_D(x)}{1-x^D},
\qquad \deg((1-x^D)/C_D)<D.
\]

The reciprocal kernel is therefore periodic in \(k\) modulo \(D\).
Translation by \(2D\) also preserves oddness, and translation by \(D\)
preserves all divisibility classes in (11). Thus
\(1\le k\le3D\), restricted to odd \(k\), contains the polynomial prefix
and a complete periodic tail for every class. Every minimum in (11) is
certified by that finite window.

Write an arbitrary odd modulus supported on \(P\) as
\(N=\prod p^{a_p}\), and put \(u_p=v_p(m)\). A divisor with positive
exponents \(e_p\) and support \(T\) has

\[
C_{\prod p^{e_p}}(x)=C_D\bigl(x^{\prod p^{e_p-1}}\bigr).
\]

If this odd scale does not divide \(m\), every term of its dyadic kernel
is zero. Otherwise its reduced argument is odd, with a nondivisible
boundary at \(p\) exactly when \(e_p=u_p+1\). Interior exponents
\(1\le e_p\le u_p\) leave the reduced argument divisible by \(p\).
Their exact weight sums are

\[
I_p=\sum_{j=1}^{\min(a_p,u_p)}p^{-j},\qquad
B_p=\begin{cases}p^{-(u_p+1)},&a_p>u_p,\\0,&a_p\le u_p.\end{cases}
\]

Apply the class minimum to each divisor first, then sum its positive
weight. This proves

\[
\mathcal D_t(s_N)(m)\ge
1-\frac3{2^{t+2}}+
\sum_{\varnothing\ne T\subseteq P}\sum_{V\subseteq T}
c_{t,T}(V)\prod_{p\in V}B_p\prod_{p\in T\setminus V}I_p.
\tag{12}
\]

The constant in (12) is the exact \(d=1\) contribution for odd \(m>1\).
At \(m=1\), \(h_1(1)=0\), so the actual contribution is larger by
\(2^{-(t+2)}\). Thus (12) remains a valid lower bound at this boundary.

If \(a_p>u_p\), set \(x=p^{-u_p}\). The mass pair is

\[
(I_p,B_p)=\left(\frac{1-x}{p-1},\frac{x}{p}\right).
\]

If \(a_p\le u_p\), use \(x=p^{-a_p}\) and replace the second coordinate
by zero. Each pair therefore lies on a segment joining
\((1/(p-1),0)\) either to \((0,1/p)\) or to \((0,0)\).
The expression in (12) is affine separately in each pair. Its lower
bounds follow from the products of these three endpoints: 27 vertices
for three primes and 81 vertices for four primes. The limiting interior
endpoint is permitted as an enlarged domain; it need not be attained by
a finite exponent.

This covers valuation zero, finite exponent truncation, and unbounded
exponents. No assumption that separate coefficient minima are attained
at the same degree is used: each is a valid lower bound before averaging.

For \(t=2,\ldots,11\), every one of the required four-prime vertices is
positive. Their aggregate minimum is \(1/20\), attained at
\(t=2,r=11\). Only the \(t=1\) cases require a more correlated estimate.

## 6. Repair at dyadic valuation one

Write the vertex states as 0 for absent mass, B for boundary mass, and I
for interior mass. For each of the seven remaining primes

\[
r\in\{11,13,17,19,23,29,31\},
\]

all vertices whose first three coordinates are not BBB are positive.
The line BBB0, BBBB, BBBI can have negative raw lower bounds. These are
envelope failures, not negative full divisor averages. We exhaust the
actual mass domains as follows.

### A boundary among 3,5,7 is absent

If some \(a_p\le u_p\) for \(p\in\{3,5,7\}\), that mass pair uses the
0/I segment. The entire problematic BBB line is inaccessible. The
minimum over the other vertices supplies a positive lower bound.

### All three boundaries are present and one valuation is positive

If \(u_p\ge1\) for one of \(p=3,5,7\), its interpolation parameter
satisfies \(x_p\le1/p\). Restrict that coordinate to the shorter segment.
For each fourth-coordinate state \(z\in\{0,B,I\}\), the only new endpoint
requiring a check is

\[
\frac1pF(BBBz)+\left(1-\frac1p\right)
F(\text{BBBz with the }p\text{-coordinate changed to I}).
\tag{13}
\]

Every other new vertex combines two old vertices outside the BBB line.
The certificate checks all nine values (13) for each of the seven primes.
Their exact aggregate minimum is \(113/76440\), at \(r=13,p=7,z=B\).

### All three boundaries are present and all three valuations vanish

Now \(3,5,7\) divide the modulus, but \(\gcd(m,105)=1\). Their higher
powers contribute zero at every degree used by the dyadic kernel. Let
\(u=v_r(m)\), and let \(e\) be the exponent of \(r\) in the modulus.
Keep the complete correlated block

\[
B(k)=\mathcal D_1(s_{105})(k),\qquad
J_r(k)=\sum_{d\mid105}\frac{\mathcal D_1(h_{dr})(k)}d.
\]

The prime-power substitution identity gives the exact equation

\[
\boxed{\displaystyle
\mathcal D_1(s_N)(m)=B(m)+
\sum_{j=1}^{\min(e,u+1)}r^{-j}
J_r\bigl(m/r^{j-1}\bigr).}
\tag{14}
\]

All reduced arguments in (14) are odd and coprime to 105. They are
divisible by \(r\) when \(j\le u\), and are not divisible by \(r\) at
the possible boundary \(j=u+1\).

The frozen coupled computation proves

\[
B(k)\ge\frac{13}{60}\quad(k\ge1\text{ odd},\ \gcd(k,105)=1).
\tag{15}
\]

It is recomputed here on the complete window \(1\le k\le315\), with
minimum at \(k=53\), including the special \(d=1,k=1\) normalization.

Let \(J_I\) and \(J_B\) be the minima of \(J_r(k)\) in the two classes
\(r\mid k\) and \(r\nmid k\), retaining oddness and coprimality to 105.
Every polynomial in this complete block has degree below \(105r\), and
every reciprocal period divides \(105r\). Hence the window
\(1\le k\le315r\), \(k\) odd, proves both minima for all degrees.
Their exact values are:

| \(r\) | \(J_I\) | \(J_B\) | Minimum of the three mass endpoints below |
|---:|---:|---:|---:|
| 11 | 67/420 | -859/840 | 381/3080 |
| 13 | 57/280 | -167/140 | 341/2730 |
| 17 | 19/84 | -853/840 | 747/4760 |
| 19 | 7/30 | -8/7 | 1249/7980 |
| 23 | 41/210 | -409/420 | 421/2415 |
| 29 | 13/60 | -61/70 | 2273/12180 |
| 31 | 9/40 | -143/105 | 2249/13020 |

Summing the two classes in (14) and using (15) gives

\[
\mathcal D_1(s_N)(m)\ge\frac{13}{60}+I_rJ_I+B_rJ_B.
\]

The same mass triangle bounds this by the minimum of

\[
\frac{13}{60},\qquad
\frac{13}{60}+\frac{J_I}{r-1},\qquad
\frac{13}{60}+\frac{J_B}{r}.
\tag{16}
\]

This is the needed repair: the full \(\{3,5,7\}\) contribution is kept
together before the remaining \(r\)-power weights are bounded. It retains
the same reduced argument across all eight divisors in each \(J_r\) block.

The three mechanisms together give:

| \(r\) | Minimum outside the BBB line | Minimum restricted value (13) | Corrected lower bound |
|---:|---:|---:|---:|
| 11 | 23/660 | 417/21560 | 417/21560 |
| 13 | 7/390 | 113/76440 | 113/76440 |
| 17 | 61/1020 | 4609/99960 | 4609/99960 |
| 19 | 47/570 | 1049/13965 | 1049/13965 |
| 23 | 251/2760 | 2341/27048 | 2341/27048 |
| 29 | 359/3480 | 16991/170520 | 16991/170520 |
| 31 | 137/1240 | 6567/60760 | 6567/60760 |

All exceed \(\delta\). The cases exhaust all odd valuations and modulus
exponents, including the absence of the fourth prime.

## 7. Completion of the proof

The cases in Section 3 cover odd modulus, insufficient 2-exponent, and
odd coefficient degree. Equation (9) covers every critical dyadic
valuation at least 12. For each remaining valuation, equation (10)
covers all primes above its threshold, and Sections 5–6 cover every
remaining prime. Every resulting bound is at least \(\delta\).
This proves (1) for all of its stated parameters.

The proof uses finite windows because each fixed support has a polynomial
prefix and an exact reciprocal period. Those windows are not restrictions
on the coefficient degree in (1), and the finite prime lists are justified
by the analytic bound (10).

## 8. Compact certificate and reproduction

Run from any working directory:

```sh
python3 /path/to/four-prime-dyadic/four_prime_dyadic.py
```

When this new packet is separate from the earlier frozen packet, supply
the earlier packet's mathematical root explicitly:

```sh
python3 /path/to/new-packet/four_prime_dyadic.py --frozen-root /path/to/prior-packet/math/a086811-three-prime
```

The default frozen root is the parent directory of the new script. The
argument is parsed before any dependency file is read or imported.

The default command recomputes and compares the certificate without writing.
`--emit` writes only `FOUR_PRIME_DYADIC_CERTIFICATE.json`. The script uses
the Python standard library and the frozen parent construction routines;
it checks all dependency SHA256 values before importing them and again
after computation. It changes no parent file and suppresses bytecode files.

The parent builder reconstructs every core both from literal Euler factors
and from the prime-extension quotient identity, through degree \(2D\).
It verifies the polynomial degree and reciprocal period. The resulting
array hashes must also equal the earlier independently reviewed four-prime
certificate. The new certificate stores only these hashes and finite
minima, vertices, witnesses, and counts; complete coefficient arrays stay
in memory.

For exact arithmetic, put \(A_D(k)=2h_D(k)\). The kernel calculation uses
the integer numerator

\[
2^{t+2}\mathcal D_t(h_D)(k)
=3\cdot2^t A_D(2^t k)
+\sum_{\ell=1}^{t-1}2^\ell A_D(2^\ell k)-A_D(k).
\]

Each compact class row records the support mask, boundary mask, this
minimum numerator, an odd witness, and the number of checked candidates.
The denominator is \(2^{t+2}\), recorded per case. A vertex row records
its endpoint states and its exact rational numerator and denominator.
The JSON contains explicit column and state descriptions.

| Certificate item | Count |
|---|---:|
| Base three-prime valuation cases | 11 |
| Remaining four-prime valuation/prime cases | 37 |
| Distinct squarefree cores | 63 |
| Largest core | 3255 |
| Integer coefficients compared between two constructions | 110714 |
| Class minima in case records | 3246 |
| Product vertices in case records | 3294 |
| Restricted endpoints for \(t=1\) | 63 |
| Correlated added-prime block classes | 14 |
| Candidate odd degrees in those block classes | 10296 |

All existing base vertices at \(t=1,\ldots,5\) are compared against the
frozen dyadic certificate. The newly needed base valuations are
\(6,\ldots,11\). The final certificate is approximately 163 KB.

The exact dependency list and hashes are included in the certificate and
the author manifest. The new result is a dyadic extension of the existing
four-prime family; the parent mathematical results and their authorship
are retained. The growing canonical prime-cutoff sign problem remains
unresolved by this theorem.
