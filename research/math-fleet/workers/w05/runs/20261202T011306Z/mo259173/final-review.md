# Mathematical review of MO 259173

Reviewed on 2 December 2026 UTC. I found no gap in the classification for any modulus \(m\ge2\) or arity \(n\ge0\). The general result has a complete written proof. The Lean theorem certifies the obstruction in sixteen variables modulo six.

## Proposed registration

For \(m\ge2\) and \(R=\mathbb Z/m\mathbb Z\), let an admissible degree in arity \(n\) be a map from all functions \(R^n\to R\) to \(\mathbb N\) satisfying the following conditions.

1. \(D(P|_{R^n})\le\deg P\) for every ordinary polynomial \(P\in R[X_1,\ldots,X_n]\), using total degree and assigning the zero polynomial degree zero.
2. \(D(f+g)\le\max(D(f),D(g))\) and \(D(fg)\le D(f)+D(g)\).
3. \(D(f)\le(m-1)|S|\) whenever agreement on the coordinates in \(S\subseteq\{1,\ldots,n\}\) forces equal function values.
4. For every finite family \((f_j)\), if \(\sum_jD(f_j)<n\), the number of common zeros differs from one.

**Registration statement.** An admissible degree exists in every arity if and only if \(m\) is a prime power.

The declaration `MO259173.Registration.Classification` in the statement-only Lean source type-checks without warnings under Lean 4.33.1. The quantifier “in every arity” precedes the equivalence. For non-prime-power moduli the proof supplies a failing arity. Taking \(S\) to be the whole index set recovers the global bound in the source. The last bullet of the source also explicitly includes the coordinate-sensitive bound for smaller \(S\). Integer-coefficient polynomials and polynomials over \(R\) give the same class of functions and the same required upper bound by coefficient reduction and lifting. [Original question](https://mathoverflow.net/questions/259173/chevalley-warning-for-finite-rings-the-degree-of-a-non-polynomial)

## Checks on the positive direction

- The all-zero Boolean vector exists in every dimension, and the finite set of anchors is nonempty, even in arity zero. Hence the proposed maximum always gives a natural number. Over an arbitrary coefficient ring, subset inversion recovers a unique multilinear representative using only addition and subtraction.
- For every anchor, substituting each affine linear expression \(u_i+\sum_j t_{ij}\) into a polynomial of ordinary total degree \(d\) gives degree at most \(d\). Replacing positive powers of each Boolean variable by that variable preserves all Boolean values and can only lower total degree. This works for each representative, over \(\mathbb Z/p^a\mathbb Z\) with arbitrary \(a\ge1\), including when a nonzero coefficient cancels. The maximum over anchors preserves the same bound. The proof for products uses the same multilinear reduction, and addition is immediate. Independence of unused coordinates makes their Boolean multilinear coefficients vanish by uniqueness.
- With \(m=p^a\) and \(b=m-1\), take the indicator polynomial from the manuscript. Each chosen term involving an input monomial has positive \(z\)-order. An expansion contributing to \([z^b]\) uses at most \(b\) such terms. Its degree in the Boolean inputs is at most \(b\deg P\). Constants, including the zero polynomial, also obey this bound with degree zero.
- At a Boolean point the integer \(H\) formed from coefficient lifts agrees with \(P(t)\) modulo \(m\). Write \(b+H=qm+r\) with \(0\le r<m\). In characteristic \(p\), the Frobenius identity makes the coefficient of \(z^b\) in \((1+z)^{b+H}\) equal to that in \((1+z)^r\). This coefficient is one precisely for \(r=b\), hence exactly on \(P(t)=0\pmod m\).
- At a unique residue-ring root \(u\), the Boolean block weight is between zero and \(m-1\). Each block returning to its own anchor coordinate must have weight zero. Thus the common Boolean root is exactly the all-zero point. Its indicator has nonzero top coefficient \((-1)^{bn}\) in \(\mathbb F_p\), including \(p=2\). The degree comparison \(bn\le b\sum_jD(f_j)\) proves the desired assertion since \(b>0\). In arity zero the strict low-degree hypothesis cannot hold. The argument also permits the empty equation system. [Brink’s restricted-variable theorem](https://www.davidbrink.dk/Chevalley.pdf)

## Checks on the obstruction

Let \(A,B\) be powers of distinct prime divisors of \(m\), both exceeding \(m\), and \(D=\max(A,B)\). Then \(n=(m-1)(D-1)+1< mD<AB\). The two polynomial tests detect divisibility of the Hamming weight by \(A\) and \(B\), respectively, in the appropriate prime characteristics. The elements \(m/p\) and \(m/q\) have exact additive orders \(p\) and \(q\) even when \(m\) contains higher powers or other prime factors. Their generated subgroups intersect only at zero. The combined zero test therefore requires weight divisible by \(AB\), forcing weight zero. Every summand, including its coefficient, depends on at most \(D-1\) original coordinates. The addition and support bounds give a degree below \(n\). This proves the negative direction for all moduli with two distinct prime factors. The manuscript accurately credits the Boolean weak-OR construction. [Barrington–Beigel–Rudich, Theorem 2.1](https://www.cs.umd.edu/~gasarch/TOPICS/CRT/BBR.pdf)

For the cubic example I independently evaluated \(3h+3\binom h2+\binom h3\) modulo six at each possible integer weight from zero to sixteen. The results agree with the manuscript. The certified Lean source also proves that each vector gives its Hamming-weight expression, the resulting zero is unique, and the exact source axioms force its degree to be at most fifteen. Both obstruction theorems passed pinned Lean 4.33.1 using precisely `propext`, `Classical.choice`, and `Quot.sound`.

## Scope and version identity

The current project declaration for MO 259173 concerns ordinary polynomials over \(\mathbb Z/p^2\mathbb Z\), covered by Aichinger–Moosbauer’s published divisibility result. The proposed registration above captures the arbitrary-function question under all its stated requirements. The cited publications supply mathematical ingredients. This review verifies the proof and does not certify global publication priority. [Current project declaration](https://lefttosolve.com/p/mo-259173) · [Aichinger–Moosbauer](https://doi.org/10.1016/j.jalgebra.2020.10.033)

| Reviewed file | SHA-256 |
|---|---|
| `mo259173-audit/classification.md` | `ffe3126622a2d477a9ca84e4c4f0a62223471d9fa4ddf5990521f8c9ea9e84eb` |
| `mo259173/Obstruction.lean` | `0be1a7d2a62737d77b04029c89ceae192ff3ba2e2c7d7c1c21dfc8f42eac8239` |
| `mo259173/proof.md` | `ea4f37f70ae99d71462ead82a5f475c765c8d3d0dc6a19d3a91701e8220f3af4` |
| `mo259173/axiom-audit.log` | `1b3eb4a4a6f10ea4f0fc6589ac384a89abcc81b235d47f27a4f160147fb85be4` |
| `mo259173/RegistrationStatement.lean` | `fb76a487e2fdb2cad4f05a014fa38fde21d1a0320b7221a33093de741357ea89` |
