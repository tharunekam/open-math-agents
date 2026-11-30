# A086811: a uniform integrality proof by a partition involution

Research date: 2026-11-30 UTC. Ordinary mathematics only; not Lean-checked, not a proof submission, and not a claim of originality. Gong proved the all-index integrality result in 2009. This argument was reconstructed independently after the separate two-prime odd-index note was frozen.

## Scope and exact formula

The target is the same pinned statement as in `ODD_INTEGRALITY.md`: `statements/oeis-a086811.lean` in `tharunekam/open-math-agents`, main commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, statement blob `31c3f3fbfa261b0c95488b7a0810278c0473b284`.

Let `n>=2`, let `q>n` be prime, and put

\[
M=n\prod_{p\le n}p,\qquad
A_d=[X^n]\Phi_d+[X^n]\Phi_{dq},\qquad
b=\frac12\sum_{d\mid M}\frac Md A_d.
\]

The goal of this note is to prove `b` integral for **every** such `n,q`. Nonnegativity remains outside the result. The proof uses Bertrand's postulate, finite partitions, and elementary cyclotomic identities. In particular, it does not use the stronger prime interval lemma needed by the separate two-prime odd-index proof.

## 1. Normalize the index 1 and remove q

For every positive integer `d`, define

\[
C_d(X)=\prod_{j\mid d}(1-X^j)^{\mu(d/j)}.
\]

Thus `C_1=1-X`, while `C_d=Phi_d` for `d>1`; every `C_d` has constant coefficient 1. Its inverse is an integral formal power series.

Every prime factor of `M` is at most `n`, so `q` does not divide any `d | M`. The standard cyclotomic product identity, including the normalized `d=1` case, gives

\[
C_{dq}(X)=\frac{C_d(X^q)}{C_d(X)}
\equiv C_d(X)^{-1}\pmod{X^{n+1}}.
\]

For `n>=2`, the degree-`n` coefficients of `C_1` and `Phi_1=X-1` are both zero. Consequently, for **every** divisor `d` of `M`, including 1,

\[
A_d=[X^n]\bigl(C_d+C_d^{-1}\bigr). \tag{1}
\]

This proves independence from the allowed choice of `q` as well.

Since all `A_d` are integers,

\[
N:=2b=\sum_{d\mid M}\frac Md A_d\in\mathbb Z.
\]

Let

\[
D=\{d:d\mid M,\ M/d\text{ is odd}\}.
\]

Reduction of integer weights modulo 2 gives

\[
N\equiv\sum_{d\in D}A_d\pmod2. \tag{2}
\]

The rest of the proof establishes that the right side is even for `n>=5`.

## 2. A sum of odd primes exceeds n

Write

\[
S(n)=\sum_{\substack{p\le n\\p\text{ odd prime}}}p.
\]

**Lemma.** `S(n)>n` for every integer `n>=5`.

**Proof.** For `n=5,6,7,8,9`, the values are respectively `8,8,15,15,15`. Use strong induction for `n>=10`. Bertrand's postulate supplies a prime `p` with `n/2<p<=n`. Then `p>=7`, so the induction hypothesis applies to `p-1<n`. As `S(p-1)` is an integer,

\[
S(p-1)>p-1\quad\Longrightarrow\quad S(p-1)\ge p.
\]

Since `p` is odd,

\[
S(n)\ge S(p-1)+p\ge2p>n.
\]

This proves the lemma. The stated half-interval form follows from the usual integer form of Bertrand; for odd `n=2m+1`, apply Bertrand to `m` and use that a prime greater than `m` is at least `m+1>n/2`. ∎

## 3. An odd prime avoids every normalized partition

Fix a partition of `n`, written as a finite family of nonnegative multiplicities

\[
\lambda=(m_1,\ldots,m_n),\qquad \sum_{j=1}^n j m_j=n.
\]

Let `J={j:m_j>0}` be its nonempty support. Put

\[
g=\gcd(J),\qquad L=\operatorname{lcm}(J).
\]

In particular, `g | n`. For `j` in `J` write `t_j=j/g`; then

\[
\frac Lg=\operatorname{lcm}_{j\in J}(t_j),\qquad
\sum_{j\in J}m_jt_j=n/g.
\]

**Lemma.** If `n>=5`, there is an odd prime `p<=n` such that `p` does not divide `L/g`.

**Proof.** For every positive integer `t`,

\[
\sum_{\substack{p\mid t\\p\text{ odd prime}}}p\le t. \tag{3}
\]

Indeed the product of these distinct primes divides `t`; their product is at least their sum. For the latter statement use induction and `ab>=a+b` when `a,b>=3`, with the empty and one-prime cases immediate.

Suppose, contrary to the lemma, that every odd prime at most `n` divides `L/g`. Each such prime then divides some `t_j`. Covering the primes by these sets, applying (3), and using `m_j>=1` on `J` gives

\[
S(n)
\le\sum_{j\in J}\sum_{\substack{p\mid t_j\\p\text{ odd prime}}}p
\le\sum_{j\in J}t_j
\le\sum_{j\in J}m_jt_j
=n/g\le n.
\]

This contradicts the preceding lemma. ∎

For this chosen prime, let `a=v_p(g)`. Since `p` does not divide `L/g`, `v_p(L)=v_p(g)=a`. Therefore

\[
v_p(j)=a\qquad\text{for every }j\in J. \tag{4}
\]

Moreover, `g | n` and the primorial contains `p` exactly once, so

\[
v_p(M)=v_p(n)+1\ge a+1. \tag{5}
\]

Equations (4) and (5) are the only properties of the chosen prime that the involution needs.

## 4. The exact generalized-binomial expansion

For an integer `z` and a nonnegative integer `m`, use the generalized binomial convention

\[
\binom z0=1,\qquad
\binom zm=\frac{z(z-1)\cdots(z-m+1)}{m!}\quad(m\ge1).
\]

Only `z` in `{-1,0,1}` occurs. Define

\[
B(z,m)=(-1)^m\binom zm=[X^m](1-X)^z.
\]

Thus `B(z,0)=1`; for `m>0`, `B(-1,m)=1`, `B(0,m)=0`, and `B(1,m)` is `-1` at `m=1` and `0` at `m>=2`.

For positive `d,j` set

\[
\nu_d(j)=
\begin{cases}
\mu(d/j),&j\mid d,\\
0,&j\nmid d.
\end{cases}
\]

Define the symmetrized contribution of the partition `lambda` by

\[
F_d(\lambda)=
\prod_{j=1}^n B(\nu_d(j),m_j)
+\prod_{j=1}^n B(-\nu_d(j),m_j). \tag{6}
\]

Multiplication of the finitely many relevant power series yields the exact integer identity

\[
A_d=\sum_{\lambda\vdash n}F_d(\lambda). \tag{7}
\]

The finite sum in (7) runs over all `lambda` with `sum j*m_j=n`; it is not limited to partitions with odd parts. The products in (6) can equally be restricted to `J` because factors with `m_j=0` equal 1.

If, for some `j` in `J`, either `j` does not divide `d` or `d/j` is not squarefree, then `nu_d(j)=0` and both products in (6) vanish. It therefore suffices, for each partition, to consider the admissible divisors

\[
D_\lambda=\{d\in D:\ j\mid d\text{ and }d/j\text{ squarefree for every }j\in J\}.
\]

This is a sufficient domain restriction: the argument does **not** claim that every admissible divisor has a nonzero `F_d(lambda)`.

## 5. Pair the admissible divisors for each partition

Fix `lambda`, and choose `p,a` as in Section 3. If `d` belongs to `D_lambda`, then (4) and squarefreeness of each `d/j` imply

\[
v_p(d)\in\{a,a+1\}.
\]

Define

\[
T(d)=
\begin{cases}
pd,&v_p(d)=a,\\
d/p,&v_p(d)=a+1.
\end{cases} \tag{8}
\]

This is a fixed-point-free involution of `D_lambda`:

- In the multiplication case, (5) guarantees `pd | M`; in the division case, `d/p | M` is immediate.
- All support integers `j` still divide `T(d)`, because their `p`-exponent is exactly `a` and the new exponent of `T(d)` is either `a` or `a+1`.
- The only change in each `d/j` is insertion or removal of one factor `p`. Its exponent is toggled between 0 and 1, so squarefreeness is preserved.
- The prime `p` is odd. Hence insertion or removal of `p` preserves the condition that `M/d` is odd.
- Applying the operation twice restores `d`, and multiplication or division by the prime `p>1` cannot fix a positive integer.

The same toggle simultaneously negates every relevant Möbius value:

\[
\nu_{T(d)}(j)=-\nu_d(j)\qquad(j\in J). \tag{9}
\]

This follows from multiplicativity of the Möbius function and from the fact that the ratio has `p`-exponent 0 before insertion and 1 before removal.

By (9), the two products in (6) are simply interchanged. Thus

\[
F_{T(d)}(\lambda)=F_d(\lambda)\quad\text{over }\mathbb Z. \tag{10}
\]

Every orbit in `D_lambda` has two elements with equal contribution, so

\[
\sum_{d\in D}F_d(\lambda)
=\sum_{d\in D_\lambda}F_d(\lambda)
\in2\mathbb Z. \tag{11}
\]

Finally, interchange the two finite sums in (7):

\[
\sum_{d\in D}A_d
=\sum_{\lambda\vdash n}\sum_{d\in D}F_d(\lambda)
\in2\mathbb Z.
\]

Equation (2) shows that `N` is even. Since `b=N/2`, this proves integrality for every `n>=5` and every allowed prime `q`.

## 6. Small indices

For `n=2,3,4`, the coefficient pairs are obtained from `C_d+C_d^(-1)` to the indicated degree; the calculation is valid for every prime `q>n` by (1).

| n | M | Divisors d in order | Corresponding A_d | N=2b | b |
|---:|---:|---|---|---:|---:|
| 2 | 4 | 1, 2, 4 | 1, 1, 0 | 6 | 3 |
| 3 | 18 | 1, 2, 3, 6, 9, 18 | 1, -1, 1, -1, 0, 0 | 12 | 6 |
| 4 | 24 | 1, 2, 3, 4, 6, 8, 12, 24 | 1, 1, -1, 1, -1, 0, 1, 0 | 32 | 16 |

Together with Section 5, this proves the full integrality assertion for `n>=2`.

## 7. What this proves and what it leaves open

This ordinary proof gives an integer witness for the integrality half of the exact repository statement. It also proves independence of `q`. It does not prove `0<=b`: binomial contributions can have either sign, and the involution shows only that pairs contribute even integers.

For example, at `n=3,q=5`, the divisor `d=2` contributes `-9` to `N`, while the total is 12. No assertion that summands, partition contributions, or paired contributions are nonnegative is needed or justified.

Compared with the two-prime odd proof, the arithmetic input is weaker: only Bertrand is required. The price is a formalization of the finite partition coefficient expansion and its nested involutions. A Lean implementation would still need substantial work on this expansion, generalized-binomial values, prime valuations, divisor maps, and integer/rational casts. No such implementation or kernel check is claimed here.

## Sources and provenance

- Exact statement: <https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/statements/oeis-a086811.lean>.
- Gallot–Moree–Hommersom, *Value distribution of cyclotomic polynomial coefficients*, Uniform Distribution Theory 6 (2011), no.2, 177–206: <https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf>. Definition 1 normalizes index 1; Lemma 4 gives the coefficient partition expansion; the concluding Remark on p.204 records Gong's integrality theorem. The normalization to the exact repository quantity is derived in `ODD_INTEGRALITY.md`, Section 8. Retrieved 2026-11-30 UTC.
- Sherry Gong, *On a problem regarding coefficients of cyclotomic polynomials*, Journal of Number Theory 129 (2009), 2924–2932: <https://doi.org/10.1016/j.jnt.2009.04.008>. The indexed publisher abstract confirms the established all-index theorem. Full original proof was not retrieved. The present argument is not presented as a reconstruction of Gong's specific proof.
- The small-prime sum and the partition involution were derived in this session. The ordinary identities are open for independent review; no originality claim is made.
