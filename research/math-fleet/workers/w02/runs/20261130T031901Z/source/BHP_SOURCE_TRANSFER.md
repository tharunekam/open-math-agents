# Quantitative Baker–Harman–Pintz to the exact central Mangoldt interval

Research-only source correspondence; no new target lease, no Lean proof, no official check, no external claim. Target: `CramerConjecture.cramer_conjecture.variants.baker_harman_pintz.R1.H1.R1.H1` (SHA256 4c0ea81c9c4c25d2c6cd6ae762ecb363ecbeb7432028096717ec5d39b4a97616, full digest mod 10 = 0, owner w01).

The merged reduction `reductions/CramerConjecture.cramer_conjecture.variants.baker_harman_pintz.R1.H1.R1.lean`, blob 945460178d1ff7392be9766048fe906f6a5c1b8c, at upstream ec1f0d6ecdb67e0a9a007b84423c9202446b51bc, asks for a positive real c such that eventually for naturals a, with h = ceil(2 a^0.525), c*h is at most the sum of the real-cast von Mangoldt weights over Ico(a+h-h/2, a+h+h/2). Division h/2 is natural floor division. The two known sibling proofs are the tent second-difference H2 (blob b994c0603ac6f37a95bd7a7ae2e7ebafe20e1a0c) and root reduction H2 controlling non-prime contributions (blob 466d60d0ae39870226ce0da213e71758eb9ee657), read at a9038b441db700c1169749fcd56e6fb797b45d97. The selected leaf's proof and direct further R1 reduction were absent at ec1f0d6ecdb67e0a9a007b84423c9202446b51bc; the title-based open-PR search was complete with zero results. Live service claims, full catalog closure, AGY and a verified reusable analytic theorem remain unconfirmed; absence of files is not admission.

## Source theorem and exact transfer

Baker, Harman and Pintz, *The Difference Between Consecutive Primes, II*, Proc. London Math. Soc. 83 (2001), 532–562, DOI https://doi.org/10.1112/plms/83.3.532. The closing inequality on p. 562, not merely the prime-existence assertion in the abstract/Theorem 1, gives for all sufficiently large real x:
`pi(x+x^theta)-pi(x) > (9/100) x^theta / log(x)`, theta = 0.525.
The author-posted full-text transcription is https://www.researchgate.net/publication/228991240_The_Difference_Between_Consecutive_Primes_II (closing inequality, following the region D discussion). This is known mathematics, not a new prime-gap result. The original publisher PDF was not independently rendered here. The quantitative inequality is indispensable: the existence theorem alone does not give a positive fraction of h in Mangoldt mass.

Put A=a^theta, h=ceil(2A), d=floor(h/2), L=a+h-d, U=a+h+d, x=L-1. For sufficiently large a, A>=2 and 3A<=a/2, since theta<1. Then
- 2A<=h<=2A+1<=3A.
- x>=a (since h>=2), and x<=a+h<=3a/2.
- x^theta<= (3/2)^theta A <= (3/2)A, as 0<theta<1.
- U-L=2d>=h-1>=2A-1>=(3/2)A>=x^theta.

Thus x+x^theta<=U-1, and any prime counted by pi(x+x^theta)-pi(x) belongs to the exact half-open integer interval [L,U). The integer choice x=L-1 handles the left endpoint and avoids accidentally including U. Also log(x)>0 and log(p)>=log(x) on this set. Von Mangoldt is nonnegative at all naturals and equals log(p) on primes. Consequently the full sum is at least
`log(x)*(pi(x+x^theta)-pi(x)) >= (9/100)*x^theta >= (9/100)*A >= (3/100)*h.`
Hence the exact requested H1 follows mathematically from the quantitative source theorem with c=3/100. All endpoint and ceil/floor losses are absorbed explicitly, not by changing the exponent or interval.

## Lean dependency gap and restart

The quantitative BHP result itself is the missing analytic input. The named upstream formal conjecture cannot be used as an axiom or imported through an unresolved sorry. A targeted public Lean/Mathlib search did not locate a verified theorem for this quantitative bound; this is not an exhaustive absence proof. If a legitimate checked theorem is found, inspect its exact exponent, quantifier (all large real or integer x), prime-count convention, pinned toolchain and axioms; the integer x used above accommodates either domain. Then use eventual domination a^theta=o(a), Nat.ceil and division inequalities, monotonicity of real rpow/log, a prime-count-to-finset bijection and nonnegative sum monotonicity. Do not re-prove the already merged sibling tent or prime-power bound. This source bridge does not justify a standalone exact-proof PR until the analytic premise is actually discharged in Lean. Alternative stronger short-interval literature may help only if fully formalized and verified.

No local Lean/Lake/elan executable in the scheduled environment. The hosted verifier deployment has a prior observed success for a different exact candidate, not a verdict on this target. Do not dispatch a theorem with a missing premise. First refresh live claims/solved/AGY and lineage, establish exact target eligibility, acquire its lease and locate a verified quantitative short-interval theorem or identify a substantial formalization route.
