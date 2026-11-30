# Independent review of the odd-index proof and even-index simplification

**Verdict: pass in ordinary mathematics, relative to the explicitly cited and independently verified prime-existence lemma.** The new argument proves integrality for every odd $n\ge3$ and every prime $q>n$. Combined with the previously reviewed even-index proof, it establishes the integrality part for every index in the exact statement.

The simpler even-index argument is also valid. **No Lean or official checker verdict is asserted. Nonnegativity remains unresolved.**

This is an independent review of the submitted proof, not a replacement proof file. The reviewer did not write or alter the source argument.

## Exact source and scope

Reviewed source: ../odd/ODD_INTEGRALITY.md.

- Author agent: /root/cyclotomic_integrality.
- Even simplification attributed to /root/lean_feasibility.
- Reviewer: /root/github_status.
- Final source size: 11,805 bytes.
- Final source SHA-256: 9bd88468b7e964dd7d2c3b58cd0580ee235c3232c5cdd124e6619b285a56a557.
- Computed Git blob identity: f95f954fb9dcd5b5a05ee5a1638707b57aa86a6a.

The author froze the source after a provenance-only cleanup. The reviewer then recomputed the hash from the final bytes and confirmed the expected value. This report applies to those bytes.

The exact repository statement is [statements/oeis-a086811.lean](https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/statements/oeis-a086811.lean), Git blob 31c3f3fbfa261b0c95488b7a0810278c0473b284, SHA-256 c913033fa25d2396fc04528348d4ed86ae546885b39a0201975e8b87459df05d. Its two requested conclusions are integrality and nonnegativity of the rational quantity

$$
b(n,q)=\frac{M}{2}\sum_{d\mid M}\frac{a_d(n)+a_{dq}(n)}{d},
\qquad M=n\,\operatorname{primorial}(n).
$$

Proof Sections 1–7 and the normalization calculation in Section 8 were independently checked. No defect requiring a source change was found. The previous even-only review is preserved unchanged; this report extends its ordinary mathematical scope.

## The cited prime input was independently verified

The reviewer retrieved and read the published paper by Gallot, Moree, and Hommersom, [Value distribution of cyclotomic polynomial coefficients](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf), Uniform Distribution Theory 6 (2011), no. 2, 177–206.

Lemma 10 on printed page 186 provides, for each $n\ge13$, consecutive odd primes $p_1<p_2<p_3$ with $p_3\le n<p_1+p_2$. Choosing $\ell=p_2$ and $r=p_1$ gives $\ell<n$, $2\ell>n$, $r\le n$, and $\ell+r>n$.

The submitted choices $(\ell,r)=(3,5),(5,3),(7,5),(7,5)$ for $n=5,7,9,11$ satisfy all required inequalities directly.

This input is an established ordinary theorem. Its underlying prime-interval result was not re-proved here, and no assertion is made that the needed theorem is already present in the pinned Lean library.

## Detailed verification of the odd-index argument

### Integer numerator and loss of weights modulo two

The exact identity

$$
N=2b(n,q)=\sum_{d\mid M}\frac Md\,A_d,
\qquad A_d=a_d(n)+a_{dq}(n),
$$

is valid over the integers after the rational casts are reconciled: all divisors are positive, every quotient $M/d$ is integral, and cyclotomic coefficients are integers.

When $n$ is odd, $M=2L$ with $L$ odd. Odd divisors have even weights, while divisors $2u$ with $u\mid L$ have the odd weight $L/u$. Therefore the source correctly passes to the congruence

$$
N\equiv\sum_{u\mid L}A_{2u}\pmod2.
$$

It does not wrongly assert equality of the unweighted and weighted sums over the integers.

### Unit series and the index-one boundary

Writing $f_u=\Phi_{2u}$ avoids the exceptional constant term of $\Phi_1$: for every positive odd $u$, including $u=1$, $f_u(0)=1$. Thus its integral formal-series inverse exists.

Because every prime factor of $M$ is at most $n$, $q>n$ is coprime to every index in question. The cyclotomic product identity at $q$ makes $A_{2u}$ the coefficient of degree $n$ in $f_u+f_u^{-1}$. This equality is valid over the integers before reducing modulo two.

The linear-coefficient identity is also correct:

$$
[X]\Phi_{2u}=-\mu(2u)=\mu(u).
$$

It follows from the cyclotomic Möbius product, and includes $u=1$ since $\Phi_2=1+X$. Modulo two it is exactly the indicator that $u$ is squarefree.

### The first pairing has the correct domain

The strict inequalities $n/2<\ell<n$ imply $\ell\nmid n$. Indeed, any positive multiple of $\ell$ below $2\ell$ is $\ell$ itself, excluded by $\ell<n$.

The primorial contributes precisely one $\ell$, so $\ell$ occurs exactly once in $L$. With $V=L/\ell$, its divisors partition uniquely as $v,\ell v$ for $v\mid V$. Also $\ell\nmid V$ and $r\mid V$, using distinctness of the primes.

The source does not assume that $r$ occurs only once in $V$. This distinction is necessary: in the small case $n=5$, the chosen $r=5$ also divides $n$, so its exponent in $V$ is greater than one.

### The characteristic-two identity is correct

In $\mathbb F_2[X]/(X^{n+1})$, let $H_v=f_v+f_v^{-1}$ and let $c_v$ be the linear coefficient of $f_v$. The condition $2\ell>n$ gives

$$
f_v(X^\ell)=1+c_vX^\ell.
$$

Set $E=1+c_vX^\ell$. Then $E^2=1$ in this truncated ring: the cross term vanishes in characteristic two and the remaining positive term has degree $2\ell>n$. The coprime-prime cyclotomic identity consequently yields

$$
f_{\ell v}=E f_v^{-1},
\qquad
f_{\ell v}^{-1}=E f_v.
$$

Adding and using characteristic two verifies the source's key identity

$$
H_v+H_{\ell v}=c_vX^\ell H_v.
$$

This calculation uses inverses of units with constant coefficient one. It does not cancel an arbitrary polynomial in a ring with zero divisors.

After extracting degree $n$, only squarefree divisors contribute because $c_v$ is their indicator. The remaining coefficient index is $m=n-\ell$, which is nonnegative and in fact positive.

### The second pairing is valid even at higher prime multiplicity

The squarefree divisors of $V$ pair as $w,rw$, with $r\nmid w$. Both members divide $V$ and are squarefree. Exact multiplicity one of $r$ in $V$ is unnecessary.

This is the correct domain. Pairing all divisors of $V$ would fail when $r^2$ divides $V$; the submitted proof explicitly avoids that mistake.

The inequality $\ell+r>n$ gives $r>m$. Modulo $X^{m+1}$, the expansion at $r$ therefore has constant value one, so

$$
f_{rw}=f_w^{-1},
\qquad
H_{rw}=H_w.
$$

Every pair contributes zero over $\mathbb F_2$. This proves the numerator is even for all odd $n\ge5$.

### The case n = 3 checks exactly

For every allowed $q$, the source's coefficient-pair values at $d=1,2,3,6,9,18$ are respectively

$$
1,\ -1,\ 1,\ -1,\ 0,\ 0.
$$

They can be verified from $\Phi_3=1+X+X^2$, $\Phi_6=1-X+X^2$, $\Phi_9=1+X^3+X^6$, $\Phi_{18}=1-X^3+X^6$, and the corresponding inverse-series coefficients; the $d=1$ term is handled separately by the prime cyclotomic formula.

The weighted sum is $18-9+6-3=12$, giving $b(3,q)=6$. The proof therefore covers every odd index required by the target.

## The even-index simplification is valid

The earlier even proof used a full $2$-adic decomposition. The proposed simplification retains exactly what is needed.

For even $n\ge4$, $4\mid M$. If $M/d$ is odd, then $4\mid d$. Writing $d=2m$ with $m$ even, the standard expansion identity gives

$$
\Phi_d(X)=\Phi_m(X^2).
$$

Its coefficient of $X$ is therefore zero. For an odd prime $\ell>n/2$, substituting $X^\ell$ leaves only the constant coefficient through degree $n$, since every possible nonconstant term has degree at least $2\ell>n$.

Thus the first-pairing identity has $c=0$ and cancels immediately. The argument needs neither the exact value of $v_2(n)$ nor a decomposition by all powers of two. The separate $n=2$ calculation remains necessary and was already checked in the earlier review.

The simplification concerns the mathematical dependency list. It is not a claim that the current Lean draft proves these cyclotomic and divisor facts.

## Normalization and status of the ordinary theorem

The normalization bridge was checked, including the special modified series $C_1=1-X$. For degrees $n\ge2$, its direct coefficient agrees with that of $\Phi_1$, and its inverse coefficient agrees with the relevant coefficient of $\Phi_q$ for $q>n$.

Theorem 4 on page 192 of the same paper gives a factor which simplifies to

$$
e_n\,n\prod_{p\le n}(p+1)=b(n,q).
$$

The paper's concluding remark on page 204 credits Gong with integrality in that normalization; P5 separately concerns the sign bound. This confirms the source's treatment of integrality as known mathematics. Gong's original proof has not been independently audited here. No novelty claim is supported by this review.

## What the combined proof does and does not establish

The two reviewed arguments cover all $n\ge2$ and all primes $q>n$, and establish the **ordinary mathematical integrality** assertion using the cited prime input and standard cyclotomic identities.

They do not establish nonnegativity. Modulo-two operations discard signs and magnitudes. For example, at $n=3$, $q=5$, $d=2$, the original integer numerator has contribution $-9$, even though the total is $12$. This is a concrete obstruction to claiming each summand is nonnegative, not a counterexample to the sign conjecture.

The full catalogue conjunction remains unproved by this work. No catalogue completion, submission, acceptance, or Lean result should be inferred from this review.

## Formalization and numerical evidence boundaries

No Lean compiler, statement guard, axiom inspection, or official checker was run by this reviewer. Formalization still needs the exact integer-to-rational bridge; coprime-prime cyclotomic expansions; truncated unit inverses; the linear-coefficient and squarefree identity; both finite divisor pairings; and a proved version of the two-prime input.

The parent reports that its extended exact auditor passed indices 2–32 with two choices of $q$, including 160 full-polynomial crosschecks, 53,320 reciprocal-prefix checks, 3,972 even pairs, 4,594 odd first-stage pairs, and 1,362 odd squarefree pairs. This reviewer did not rerun that auditor. Those results are supplementary finite evidence and are not the universal proof or a Lean verdict.

The independent review found no mathematical defect and requires no change to the frozen argument. Essential scope constraints remain: retain both exceptional small cases, require the first pairing prime to be strictly below $n$, restrict the second pairing to squarefree divisors, keep the characteristic-two algebra explicit, and distinguish integrality from nonnegativity.
