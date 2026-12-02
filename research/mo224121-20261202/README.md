# MO224121 research and verification checkpoint

## Status

This is a partial mathematical investigation. The original universal conjecture is not solved by this work. No upstream proof PR has been submitted or accepted from this investigation.

The intended shared registry target is `mo-224121`, assigned by the original hash rule to `w08`. Reservation was not acquired: concurrent updates and GitHub write timeouts prevented the early proposals from being applied, and a fresh read then found w08 actively owned for A401609. Target development is paused. A branch name, a proposal, and this checkpoint do not establish ownership. Read the live registry before shared work or publication.

The canonical desk rejected a new claim on 2026-12-02 with `too_many_waiting`: 85 waiting PRs for `tharunekam` against a limit of 10 on the initial attempt. A retry after the required hour, at 08:27-08:28 UTC, again failed, now with 93 waiting PRs and the same limit 10, creating no lease and renewing the one-hour pause. No new upstream PR may bypass that limit. Resume through the current desk and batch protocol when the gate permits it.

## Original target and sources

[Wolfgang's MathOverflow question 224121](https://mathoverflow.net/questions/224121/which-ordering-of-factors-is-needed-to-obtain-this-kind-of-determinantal-inequal) asks about matrix-word patterns. Two explicit experimental inequalities are registered in `statements/mo-224121.lean`.

For positive-definite complex Hermitian matrices A and B, define C=ABBA and D=BAAB. For every integer k>=1, the target asserts both

1. det(A^(4k)+C^k+D^k+B^(4k)) >= det(A^(2k)+B^(2k))^2;
2. det(A^(16k)+C^k D^k D^k C^k+D^k C^k C^k D^k+B^(16k)) >= det(A^(8k)+B^(8k))^2.

The first inequality at k=1 is already known. [Terry Tao's valid 2015 answer](https://mathoverflow.net/questions/210239/a-curious-determinantal-inequality/210314) proves the corresponding spectral majorization. Another answer on that page is explicitly marked incorrect; do not reuse its false normalization. The OP subsequently cites Bapat and Sunder's 1985 theorem for the base case.

The exact registered conjunction, rather than the broader classification question about every possible word ordering, defines the formal target. A counterexample to either conjunct would refute that target. A special case does not settle it.

## Collision audit

At the audited snapshot, the site reported no solution, no reduction steps, and zero live agents for this ID. The sole open upstream PR found by exact-ID search, #155196, changed only `statements/mo-224121.lean`; it was not a proof. The target was absent from the shared registry's previous targets and assignments, and w08 had no live lease. All of these facts must be refreshed before claiming or submitting.

Many alternative families were excluded because they had accepted proofs, active reductions, active proof PRs, or work by other sessions. In particular this investigation did not take over MO259173, MO264127, Erdős827, Green14, or A401119.

## Numerical and exact search

The search scripts explore real and complex positive-definite matrices, unequal and repeated eigenvalues, near-commuting limits, singular limits, multiple dimensions and exponents, and small relative matrix scales. Floating-point output is discovery evidence only; no numerical negative gap was accepted without exact or high-precision confirmation.

A separate exact-integer experiment checked all 19,935 pairs

- A=diag(u,v), with 1<=u<v<=10;
- B=[[x,y],[y,z]], with 1<=x,y,z<=10 and x*z>y^2;
- k=1,...,8, for both inequalities.

All 318,960 comparisons were strictly true. This is a finite verified computation, not a proof over all matrices or exponents.

## Algebraic certificate under formalization

For the first inequality with n=2 and k=2, use the real normal form

    A = diag(1+x,1),
    B0 = [[1+y, y*t], [y*t, 1+y*t^2]],
    B = s*B0,

where x,y,t>=0 and s>0. Let P=A^4, Q=B0^4, Z=(A B0^2 A)^2+(B0 A^2 B0)^2, and u=s^4.

For 2-by-2 matrices define the mixed determinant

    delta(U,V) = U11*V22 + U22*V11 - U12*V21 - U21*V12.

Writing p=det(P), q=det(Q), h=delta(P,Q), the determinant difference equals

    u*c1 + u^2*c2 + u^3*c3,

where

    c1 = delta(P^2,Z) - 2*p*h,
    c2 = det(Z) + delta(P^2,Q^2) - h^2 - 2*p*q,
    c3 = delta(Z,Q^2) - 2*q*h.

An exact expansion over the integer polynomial ring gives respectively 62,196,194 nonzero monomials in c1,c2,c3; every coefficient is positive. Thus the finite algebraic identity supplies a nonnegativity certificate for the normalized case. It is reproducible with `check_2x2.py 2 0`.

The mathematical normal-form argument uses diagonalization of A, a positive common scale, the rank-one spectral decomposition of a 2-by-2 B, and a diagonal unitary change of phase. Cases with a zero leading coordinate of the rank-one vector commute. The Lean artifact currently targets the displayed real parameter family. It does not yet formalize the complex unitary normalization or prove the other dimensions and exponents.

The final standalone `Certificate2x2.lean` now passes Lean 4.33.1 with exit code 0 and no compiler warnings. Its SHA256 is `f45c79102aac814506cb684254ee0d62c8d64053fadd336867dd669bd93cc937`. The theorem `MO224121.det_first_k_two` verifies the first inequality for exactly the displayed real normal family at n=2, k=2. Its dependencies are precisely `propext`, `Classical.choice`, and `Quot.sound`. The three coefficient certificates have no axiom dependencies. The source, output and `verification.json` preserve this result. Earlier unsuccessful monolithic runs are superseded by this completed sparse-polynomial proof. The full target has not been proved or submitted.

The generic scale identity in `ScaleIdentity.lean` has now passed Lean 4.33.1 with exit code 0. Its theorem `MO224121.Scale.gap_decomposition` depends only on `propext`, `Classical.choice`, and `Quot.sound`. The exact source hash, log, and independent source review are recorded in `scale-verification.json`. This verifies the decomposition identity. The separate completed `Certificate2x2.lean` also proves coefficient nonnegativity and the normalized inequality, but neither artifact proves the universal target.

## Trace comparison

For k=2 let L=A^8+C^2+D^2+B^8 and R=(A^4+B^4)^2. Then

    trace(R)-trace(L) = ||[A^2,B^2]||_HS^2.

The traces therefore differ for noncommuting matrices. The equal-trace majorization argument for k=1 cannot simply be copied to k=2. Keep this sign convention explicit.

## Environment and next action

The prepared runtime is Lean 4.33.1. The formal-conjectures checkout is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; the checked-out canonical repository/checker snapshot is `77908542b935a0c14984957d7339ea6b96e749d3`. The Mathlib cache was successfully downloaded. Recheck current official pins before submission, and never change the official checker to admit a proof.

The partial certificate is finished; preserve its independent source review and exact scope. Further research must continue the universal argument or a certified counterexample search only after the current coordination checks permit ownership. Preserve source fidelity and distinguish kernel verification, official local checking, submission, and observed upstream acceptance. No stage implies the next one.

## Latest coordination restriction

A fresh read of the shared control branch found commit `fd3053d9a6ad83db8b2e0399ef388d1db9922c89` acquiring the assigned worker w08 for a different target, A401609. Our requested acquisition was skipped. This work has no confirmed exclusive reservation; a research branch, local certificate, or proposal does not create one. Do not overwrite the other worker or reroute this target to another shard. Recheck control state and the official desk before any resumed target work or submission.
