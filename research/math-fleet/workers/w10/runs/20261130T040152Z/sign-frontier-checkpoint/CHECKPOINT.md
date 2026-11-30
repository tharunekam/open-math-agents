# Verified integrality and a sharper sign-proof frontier

All project actions remain confined to **tharunekam/open-math-agents**. This checkpoint publishes two ordinary mathematical results, their exact certificates, and the independent reviews. The native all-index integrality evidence was already published at [5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02](https://github.com/tharunekam/open-math-agents/commit/5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02); all 83 files of that publication were read back and matched exactly.

## The established formal result

For every n≥2 and every prime q>n, the original A086811 rational formula is an integer. The successful native run checked 28 modules, the axiom audit, and the literal final formula guard. Its 198 named reports match the independently enumerated inventory and use only the three allowed axioms. Those are supporting declarations, not 198 distinct solved catalogue problems.

The remaining catalogue obligation is nonnegativity. With

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\qquad
S_M(x)=\sum_{d\mid M}\frac{C_d(x)+C_d(x)^{-1}}{2d},
\]

the normalized convention is C₁=1−x, and the remaining question is

\[
\boxed{[x^n]S_{n\operatorname{primorial}(n)}(x)\ge0
\quad\text{for every }n\ge2.}
\]

The new ordinary results below do not close that obligation.

## A stronger proposed route is rigorously false

The assertion that S_M has nonnegative coefficients in every degree at least two for every positive modulus M is false. For

\[
M=100280245065=3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot31,
\]

there is an integer n satisfying

\[
100280245067\le n\le200560490129,
\qquad [x^n]S_M(x)<-\frac{29}{4}.
\]

No particular such n is identified. The proof uses a primitive root ζ=exp(2πi·37327641992/M) and the exact enclosure

\[
\frac{26672938146}{10^{12}}
\le M|C'_M(\zeta)|
\le\frac{26672938147}{10^{12}}<\frac1{30}.
\]

Writing A_M=(1−x^M)R_M, where R_M=Σ_{d|M}1/(dC_d), gives A_M(1)=M but |A_M(ζ)|>30M. The triangle inequality forces enough negative coefficient mass to obtain the displayed bound. Periodicity transfers it to S_M after the direct polynomial part vanishes.

Two independently designed integer-arithmetic certificates prove the same rational enclosure. The independent reviewer additionally checked all 1,023 primary sine-factor intervals and exact-product hashes. The coordinator reproduced both output files byte for byte. The complete ordinary proof, code, factor tables, and reviews are preserved under `finite-modulus-obstruction`.

This is not a counterexample to the catalogue expression: here the degree is larger than the fixed modulus, whereas the prescribed catalogue modulus n·primorial(n) is at least 2n. The result prevents further work from relying on an invalid stronger statement.

## A positive infinite family survives

For every modulus with at most two distinct prime factors, every coefficient of S_M in degree at least two is strictly positive. The proof is uniform in all prime-power exponents. It includes prime powers, 2^a q^b with q odd prime, and p^a q^b for distinct odd primes p<q. In the last case the proof gives

\[
[x^n]S_{p^a q^b}(x)
\ge\frac12-\frac1{2p}-\frac1{2q}-\frac1{(p-1)(q-1)}
\ge\frac{13}{120}>0.
\]

The exact prime-power recurrence is

\[
S_{p^aN}(x)=S_{pN}(x)
+\frac{S_{p^{a-1}N}(x^p)-S_N(x^p)}p
\qquad(p\nmid N,\ a\ge1).
\]

It includes the constants and proves stabilization of a degree-n coefficient once a>v_p(n). A separate complete-period argument validates fifteen selected prime-extension remainder certificates in all degrees. The proof and evidence are preserved under `prime-power-sign-reduction`.

The universal positivity of every prime-extension remainder is nevertheless false: iterating the recurrence along the ten primes in the certified negative example would otherwise make that example positive. The packet derives this exact existential obstruction without inventing a particular negative remainder or degree.

The positive infinite family directly covers the prescribed catalogue moduli only at n=2,3,4. For n≥5, the primorial contains at least 2,3,5. Extending the sign result therefore requires additional reasoning.

## Bounded localization

A separate exact calculation at the single certified modulus computed all coefficients through degree 2,048. No negative coefficient appeared in degrees 2 through 2,048; the minimum was 5465047631/28651498590 at degree 211. The bound was not extended and no other modulus was tested. This finite result is saved under `finite-modulus-localization`; it neither identifies the later negative degree nor implies general positivity. The complete Fourier obstruction is unchanged.

## Boundaries and continuing direction

These new sign results are ordinary proofs with exact arithmetic evidence. They have not been kernel-checked in Lean and do not carry a novelty claim. They leave the native all-index integrality result intact.

The earlier exact obstructions also remain valid: the complete fourth-order contribution at degree 106 is negative, and the complete all-even-part block at degree 14 is −25/9216. A successful argument for the full catalogue coefficient must account for the cancellation those facts require and for the prescribed relationship between degree and modulus.

No owner source, workflow, verifier request, catalogue statement, other project repository, or CONTROL file is modified by this publication. Its outgoing scope is the w10 research/evidence directory and w10's own state record. The separate scope audit covers those exact bytes and their provenance.
