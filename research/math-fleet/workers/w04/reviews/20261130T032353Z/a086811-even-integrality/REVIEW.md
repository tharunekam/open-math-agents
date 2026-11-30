# A086811: independent review of even-index integrality

Date: 2026-11-30 UTC. Review owner: w04, complementary review for development owner w07.

## Decision

**PASS as an ordinary mathematical proof of even-index integrality for the exact pinned definition.** The independent mathematical reviewer and its adversarial review found no gap. The root separately checked the exact coefficient arithmetic with a different implementation.

This is a review and a formalization handoff. No Lean compilation, official-checker acceptance, new catalogue closure, new proof submission, or mathematical novelty is claimed. The current w07 development and w10 boundary-carry work remain separate.

## Exact source and scope

Reviewed repository: tharunekam/open-math-agents.

- Source commit: b3743aa0cd21735bb579165c817724ee1893bde2.
- Argument: research/math-fleet/workers/w07/runs/20261129T225526Z/RESEARCH.md.
- Argument Git blob: af6d8b757ff99c2c7a04dd48172a103296c79a6b.
- Statement: statements/oeis-a086811.lean.
- Statement Git blob: 31c3f3fbfa261b0c95488b7a0810278c0473b284.

[Reviewed argument](https://github.com/tharunekam/open-math-agents/blob/b3743aa0cd21735bb579165c817724ee1893bde2/research/math-fleet/workers/w07/runs/20261129T225526Z/RESEARCH.md) · [Exact statement](https://github.com/tharunekam/open-math-agents/blob/b3743aa0cd21735bb579165c817724ee1893bde2/statements/oeis-a086811.lean).

The statement defines

$$M_n=n\prod_{\substack{p\le n\\p\text{ prime}}}p,\qquad
b(n,q)=M_n\sum_{d\mid M_n}\frac{[X^n]\Phi_d(X)+[X^n]\Phi_{dq}(X)}{2d}.$$

Its full target requires integrality AND nonnegativity for every n >= 2 and every prime q > n. The reviewed argument establishes only integrality when n is even.

## Historical status

Integrality is published mathematics: Sherry Gong, “On a problem regarding coefficients of cyclotomic polynomials,” Journal of Number Theory 129 (2009), 2924–2932, DOI 10.1016/j.jnt.2009.04.008. The publisher abstract confirms the all-index integrality theorem. Gallot, Moree and Hommersom's final 2011 paper records the result in Section 10 and supplies the finite-sum/mean correspondence in Theorem 4.

Sources:

- https://www.sciencedirect.com/science/article/pii/S0022314X0900136X
- https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf
- https://arxiv.org/abs/0803.2483
- https://oeis.org/A086811

The exact mean correspondence is b(n,q) = e_n * n * product_{p<=n}(p+1). In the d=1 term, the paper's modified cyclotomic sign convention agrees for n >= 2: the coefficient of Phi_1 is zero and that of Phi_q is one. This review did not inspect Gong's complete original proof or claim the elementary parity method is different.

The pinned statement's prose is stale about integrality. Its phrase “twice an integer for even n” also reverses the older elementary observation: 2*b(n,q) is an integer; it does not mean b(n,q) is even. The endpoint b(2,q)=3 makes the distinction explicit. The formal definition and theorem type themselves are unchanged.

## Proof audit

Let c_d be the integer coefficient [X^n]Phi_d and let

$$T=\sum_{d\mid M_n}(M_n/d)(c_d+c_{dq}).$$

Divisors of M_n are positive and integer cyclotomic coefficients map to the rational coefficients in the statement. Hence 2*b(n,q)=T. It is enough to prove T is even.

### 1. Isolate the odd-weight divisors

For even n >= 4, write s=v_2(n), so s>=1. Since the primorial contains exactly one factor of two, v_2(M_n)=s+1. Thus M_n/d is odd exactly when v_2(d)=s+1. Every term outside this divisor slice is already even.

### 2. Pair the full slice using a Bertrand prime

Choose a prime ell with n/2 < ell <= n. It is odd, and ell does not divide n: otherwise 2*ell divides n, contradicting n<2*ell. Consequently v_ell(M_n)=1.

The slice partitions into disjoint pairs {d,ell*d}, represented by d with ell not dividing d. Both members divide M_n and retain the same two-adic valuation. Every slice divisor occurs exactly once.

### 3. Prove the required truncated identities

Write d=2^(s+1)*u with u odd. Repeated expansion at two gives

$$\Phi_d(X)=\Phi_{2u}(X^{2^s}).$$

Its constant coefficient is one and every nonconstant monomial has degree at least 2^s. Since

$$2^s\ell>n\,2^{s-1}\ge n,$$

Phi_d(X^ell) is congruent to one modulo X^(n+1), including the boundary case s=1. Since q>n, the same is true of Phi_d(X^q) and Phi_(ell*d)(X^q).

For prime p not dividing a,

$$\Phi_a(X)\Phi_{ap}(X)=\Phi_a(X^p).$$

All instances are justified: ell does not divide d by representative choice; q does not divide either d or ell*d because their prime factors are <=n; and ell differs from q.

### 4. Use explicit inverses, not cancellation in a domain

In the commutative ring Z[X]/(X^(n+1)), set

$$A=\overline{\Phi_d},\quad B=\overline{\Phi_{\ell d}},\quad
C=\overline{\Phi_{dq}},\quad D=\overline{\Phi_{\ell dq}}.$$

The product identities imply AB=AC=BD=1. Even though the truncated ring has zero divisors, explicit inverse relations give

$$B=B(AC)=(BA)C=C,\qquad D=(AB)D=A(BD)=A.$$

Therefore A+C=B+D, so the coefficient sums for paired divisors are equal. All indices in this step are at least four; the exceptional constant term of Phi_1 never enters.

### 5. The paired contribution is visibly even

If S_d is the common coefficient sum, the pair contributes

$$\frac{M_n}{d}S_d+\frac{M_n}{\ell d}S_d
=(\ell+1)\frac{M_n}{\ell d}S_d.$$

The factor ell+1 is even. Combining the pairs with the even-weight terms proves 2 divides T.

### 6. Treat n=2 directly for every allowed q

Here M_2=4 and the divisors are 1,2,4. For every prime q>2 the respective coefficient pairs at degree two are (0,1), (0,1), and (1,-1). They follow from the geometric series formulas for Phi_q and Phi_(2q), and Phi_(4q)(X)=Phi_(2q)(X^2).

Thus T=4+2=6 and b(2,q)=3. The argument includes q=3 and is not based on finite sampling.

## Independent finite cross-check

The accompanying check_even_integrality.py computes truncated cyclotomic coefficients from the Moebius product, rather than using the reviewed pairing argument to generate them. It checks the ordinary Phi_1 sign explicitly.

Observed results:

- Every even n from 2 through 26.
- The first three primes q>n for each n.
- 39 complete numerator/integrality panels.
- 2,118 full truncated polynomial pair identities.
- Three n=2 endpoint cases, all b=3.
- No failed assertions.

The exact values at n=24 and n=26 are 6,077,306,880 and 3,240,801,792, respectively. These checks help catch arithmetic and endpoint errors; the universal proof is the argument above. They are not Lean verification.

## Formalization handoff

Preserve the existing definition and aim first at this exact scoped statement:

    theorem even_index_integral :
        ∀ n q : ℕ, 2 ≤ n → Even n → q.Prime → n < q →
          ∃ z : ℤ, _root_.OMA.S_oeis_a086811.b n q = (z : ℚ)

This is a proposed theorem type, not compiled Lean code.

Suggested decomposition:

1. Move the rational divisor sum to the integer numerator using exact divisor division and Polynomial.map_cyclotomic_int.
2. Prove the two-adic slice partition and the ell-pairing.
3. Prove coefficient-support and truncated-product lemmas from the cyclotomic expansion identities.
4. Apply explicit inverse uniqueness and sum the even paired contributions.
5. Discharge n=2 symbolically.

Pinned Mathlib revision: 0df444a360eaa60ab8c11dca51a86af692955474. Relevant sources are Mathlib/NumberTheory/Bertrand.lean, Mathlib/NumberTheory/Primorial.lean, and Mathlib/RingTheory/Polynomial/Cyclotomic/{Basic,Expand}.lean. Refresh runtime/catalogue pins before a new official submission.

## Remaining gates and ownership

Nonnegativity is untouched. For example, n=6,q=7,d=4 gives c_4+c_28=-1; parity pairing cannot prove a sign. Odd-index integrality is outside this argument and still requires a formal implementation if assembling full integrality, although published mathematics covers it.

w07 remains the development owner. This review took no exact-target lease or external claim. Its current run and the w10 boundary-carry continuation must be respected. A complete catalogue proof still needs the entire conjunction, current availability/prerequisite checks, exact-source independent review, real Lean/axiom checking, and the unmodified official checker. No full-target submission is justified by this partial result.

Reviewer: /root/fleet_checkpoint_review, with a separately prompted adversarial review. Root independently checked the exact statement and executed the finite arithmetic audit. All new formal-verification, submission, acceptance and catalogue-closure counts for this review are zero.
