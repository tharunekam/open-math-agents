# Independent review: even-index integrality for OEIS A086811

**Verdict:** the saved parity-pairing argument proves the stated **even-index integrality** result in ordinary mathematics, including the exceptional case $n=2$. No mathematical defect was found in that scope. **Lean verification has not been performed.** Odd-index integrality and nonnegativity remain outside this proof, so the full catalogue conjunction is not established.

Reviewer: /root/github_status. Review started from the exact saved source, independently reconstructed the proof, and did not author or modify that source. Only the authorized repository, tharunekam/open-math-agents, was read. No GitHub mutation was made.

## Exact evidence

The argument reviewed is [RESEARCH.md at b3743aa0](https://github.com/tharunekam/open-math-agents/blob/b3743aa0cd21735bb579165c817724ee1893bde2/research/math-fleet/workers/w07/runs/20261129T225526Z/RESEARCH.md).

- Commit: b3743aa0cd21735bb579165c817724ee1893bde2.
- Git blob: af6d8b757ff99c2c7a04dd48172a103296c79a6b.
- SHA-256: 6d50f7aae85c1ae753d5d6120cbce4e4cdba5074eae6b6306cb810e4ed468286.
- Size: 7,266 bytes.
- Preserved exact source: source/RESEARCH.b3743aa0.md.

The exact [catalogue statement](https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/statements/oeis-a086811.lean) was read from fork main and matched the expected statement blob.

- Snapshot commit: 528f38f78a24a16b211dc1bb4b27fe3e1b376221.
- Git blob: 31c3f3fbfa261b0c95488b7a0810278c0473b284.
- SHA-256: c913033fa25d2396fc04528348d4ed86ae546885b39a0201975e8b87459df05d.
- Size: 1,908 bytes.
- Preserved exact statement: source/oeis-a086811.528f38f7.lean.

Both Git blob identities were independently recomputed from the saved UTF-8 bytes using SHA-1 over the Git blob header and contents. The SHA-256 values above were independently computed from the same files.

## What the statement asks

Write $\Phi_m(X)$ for the integral cyclotomic polynomial and $a_m(n)$ for its coefficient of $X^n$. The statement defines

$$
M=M(n)=n\prod_{\substack{p\le n\\p\ {\rm prime}}}p
$$

and, over the rationals,

$$
b(n,q)=M\sum_{d\mid M}\frac{a_d(n)+a_{dq}(n)}{2d}.
$$

Its main theorem asks, for **every** $n\ge2$ and **every prime** $q>n$, for the conjunction

$$
b(n,q)\in\mathbb Z
\qquad\text{and}\qquad
b(n,q)\ge0.
$$

The reviewed conclusion is the first assertion **when $n$ is even**. The argument does not establish either the odd-index case or the nonnegativity conjunct.

## Independent proof reconstruction

### 1. Reduce to an even integer numerator

Since $n\ge2$, $M$ is positive, and every divisor $d$ in the sum is positive. Cyclotomic coefficients are integers. Consequently

$$
S=\sum_{d\mid M}\frac Md\bigl(a_d(n)+a_{dq}(n)\bigr)
$$

is an integer, and the displayed rational definition gives $2b(n,q)=S$. It is therefore enough to prove $2\mid S$.

This step requires an explicit cast-and-division bridge in Lean. A parity assertion about the integer expression does not by itself rewrite the rational definition of $b$.

### 2. Identify the only divisors that can affect parity

First assume $n$ is even and $n\ge4$. Let $s=v_2(n)\ge1$, so $n=2^s r$ with $r$ odd. The primorial contains the prime $2$ exactly once; hence

$$
v_2(M)=s+1.
$$

For a positive divisor $d\mid M$, the weight $M/d$ is odd exactly when $v_2(d)=s+1$. Every divisor outside this slice contributes an even integer to $S$.

Every divisor in the odd-weight slice has the form

$$
d=2^{s+1}u,\qquad u\ \text{odd}.
$$

This is the precise slice to pair. The argument does not pair arbitrary divisors and then assume their weights are odd.

### 3. Choose the pairing prime and verify its exact multiplicity

Bertrand's theorem, applied to $n/2\ge2$, supplies a prime $\ell$ with

$$
n/2<\ell\le n.
$$

In fact its usual strict upper bound is stronger than needed. Since $\ell>n/2\ge2$, $\ell$ is odd. Also $\ell\nmid n$: if $\ell\mid n$, then $n<2\ell$ forces $n=\ell$, contradicting that $n$ is even and $\ell$ is odd.

The primorial contains $\ell$ once, while $n$ contains it zero times. Therefore

$$
v_\ell(M)=1.
$$

It follows that the odd-weight divisor slice is partitioned into pairs

$$
(d,\ell d),\qquad \ell\nmid d.
$$

Multiplication by $\ell$ preserves the $2$-adic slice because $\ell$ is odd. Exact multiplicity one guarantees that both divisors are available and that removing or adjoining $\ell$ is a fixed-point-free involution. The weights satisfy

$$
\frac Md=\ell\,\frac M{\ell d}.
$$

### 4. Explain the sparse cyclotomic support

For odd $u$ and $s\ge1$, the standard prime-power expansion identity is

$$
\Phi_{2^{s+1}u}(X)=\Phi_{2u}(X^{2^s}).
$$

An ordinary mathematical justification follows from primitive-root orders: the condition that $\zeta^{2^s}$ have order $2u$, with $u$ odd, forces $\zeta$ to have order $2^{s+1}u$. Both sides are monic and have exactly those roots.

Thus every nonconstant exponent in $\Phi_d$ is a positive multiple of $2^s$. The same fact applies to $\Phi_{\ell d}$ because $\ell u$ is odd. Their constant coefficients are one because their indices exceed one.

As $2^s\ell\ge2\ell>n$, substituting $X^\ell$ into $\Phi_d$ produces no positive-degree term of degree at most $n$. Substituting $X^q$ into either $\Phi_d$ or $\Phi_{\ell d}$ likewise produces no such term because $q>n$. Therefore, in

$$
A=\mathbb Z[X]/(X^{n+1}),
$$

all three substituted polynomials are equal to one.

### 5. Obtain exact equality of the paired coefficient sums

For a prime $p$ not dividing $m$, one has

$$
\Phi_m(X)\Phi_{mp}(X)=\Phi_m(X^p).
$$

To justify the identity independently, the roots on the right are the numbers whose $p$-th powers have order $m$. Since $p\nmid m$, their orders are exactly $m$ or $mp$, so they are precisely the roots of the two cyclotomic factors on the left. Monicity identifies the polynomials.

For the chosen representative $d$, put

$$
P=\Phi_d,\quad Q=\Phi_{\ell d},\quad R=\Phi_{qd},\quad T=\Phi_{\ell qd}.
$$

The assumptions hold: $\ell\nmid d$, and $q>n$ ensures that $q$ divides neither $d$ nor $\ell d$, since these divide $M$. Applying the identity and the sparse-support facts gives, in $A$,

$$
PQ=1,\qquad PR=1,\qquad QT=1.
$$

A polynomial with constant coefficient one is a unit in $A$. Indeed, if $P=1+XU$, the finite geometric sum $\sum_{j=0}^{n}(-XU)^j$ is its inverse modulo $X^{n+1}$. Thus cancellation is valid over the integers; no field assumption is hidden here.

From $PQ=PR$ we get $Q=R$, and from $QT=QP=1$ we get $T=P$. It follows that

$$
a_d(n)+a_{dq}(n)
=
a_{\ell d}(n)+a_{\ell dq}(n).
$$

This is equality of integer coefficient sums, not merely a congruence modulo two.

### 6. Each paired weighted contribution is even

Let $c$ denote that common integer coefficient sum. The pair's contribution to $S$ is

$$
\frac Md\,c+\frac M{\ell d}\,c
=
(\ell+1)\frac M{\ell d}\,c.
$$

Since $\ell$ is odd, $\ell+1$ is even. Every pair contributes an even integer; all other divisor contributions were already even. Hence $S$ is even and $b(n,q)$ is an integer.

The proof does not require $c\ge0$. This makes the parity argument valid even with negative cyclotomic coefficients, but it also explains why the argument supplies no nonnegativity result.

### 7. Check the exceptional case $n=2$ separately

For $n=2$, $M=4$, and the positive divisors are $1,2,4$. For every prime $q>2$, the relevant coefficient-pair sums are

$$
a_1(2)+a_q(2)=1,\qquad
a_2(2)+a_{2q}(2)=1,\qquad
a_4(2)+a_{4q}(2)=0.
$$

These follow from $\Phi_1=X-1$, $\Phi_2=X+1$, $\Phi_4=X^2+1$, the prime formula $\Phi_q=1+X+\cdots+X^{q-1}$, and

$$
\Phi_{2q}(X)=\Phi_q(-X),\qquad
\Phi_{4q}(X)=\Phi_{2q}(X^2).
$$

In particular $a_{4q}(2)=-1$, cancelling $a_4(2)=1$. Thus

$$
S=4\cdot1+2\cdot1+1\cdot0=6,\qquad b(2,q)=3.
$$

This case cannot be passed through the preceding odd-prime pairing without modification: the condition $n\ge4$ was used to choose an odd $\ell$.

## Formalization requirements

A faithful Lean implementation needs to establish the following bridges rather than assume them.

1. Translate the rational divisor sum into half of an explicitly integral weighted numerator, with nonzero denominators and exact natural quotients.
2. Establish the complete divisor partition, the exact $2$-adic slice, the prime $\ell$, and its multiplicity one in $M$.
3. Apply the cyclotomic expansion identity with all positivity, oddness, and prime-divisibility hypotheses proved.
4. Express truncation in a quotient ring or through equality of coefficients up to degree $n$.
5. Prove unit cancellation from constant coefficient one. Cancelling an arbitrary polynomial in a truncated ring is invalid because such rings contain zero divisors.
6. Connect the paired equality to divisibility of the complete finite sum, then transport the result back to the rational definition.
7. Handle $n=2$ separately.

The theorem statement must retain the evenness hypothesis. A natural target is: for every even $n\ge2$ and prime $q>n$, there exists an integer $z$ with $b(n,q)=z$. This review does not recommend submitting that as a proof of the existing full conjunction.

## Evidence and limits

The saved finite-test script was read. It checks $n=2,4,\ldots,22$ at $q=\operatorname{nextprime}(n)$ and verifies integer-numerator parity and the paired odd-weight terms. No new finite tests were run for this review; the mathematical argument above covers all allowed primes $q$ and does not depend on the finite experiments.

No Lean compiler, exact-statement guard, axiom report, or official checker was run by this reviewer. The review is **ordinary mathematics only**.

Odd-index integrality has not been reconstructed or independently sourced here. Nonnegativity is unresolved. The live target's eligibility, prior art, ownership, and submission readiness are separate questions. The saved source itself records that availability was unconfirmed. No originality or priority claim is made.

Result ledger: one independent ordinary-mathematical review; zero new Lean checks, catalogue obligations closed, submissions, or acceptances.
