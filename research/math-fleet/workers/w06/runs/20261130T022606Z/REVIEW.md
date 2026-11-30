# w06: boundary-carry review and finite-prime payment construction

Date: 2026-11-30 UTC. Scope: complementary ordinary mathematical research, under worker generation 2 and no exact-target lease or external claim. No new Lean development, full target proof, independent review of the new argument, official checker verdict, submission, or acceptance. Do not promote this artifact to a kernel-checked or exact-catalog result.

## Exact target and upstream dependencies

Target context: Erdos396.erdos_396.R1.H2.R1.H3 (default owner w06, SHA256 ab64a8629292c7091d34128623f9471520289b3232c02ff3eb3fad665d7becb9, full integer modulo 10 = 5). Its definition is in reductions/Erdos396.erdos_396.R1.H2.R1.lean (blob 6e0015883a70e81bbe20a9e373064e5e9c6267e8): for every k >= 17, existence of n with n.descFactorial (k+1) dividing n.centralBinom implies existence at width k+2. The R4 reduction strengthens the sought witness to an aligned endpoint with separate small- and large-prime payments. R4.H1 is merged; R4.H2 requires a single endpoint satisfying the alignment and every prime payment simultaneously.

Upstream main observed: 5402a0b54a4f3148edcad90700f64d4c86187020. Read the R4 reduction (blob dc5d6dd8b3463f8d5600dea352d6ee35bd440c63) and merged R4.H1 proof (blob 789c0ae0d8c1be30fbcc190c306871f5036ad63d). Direct H3 proof lookup returned 404; this alone is not availability. Related submissions remain open/unmerged, with observed heads:

- https://github.com/lefttosolve2/open-math-agents/pull/95863 — 967cc36077e68a2ea23817c7dc7e413cd9326c20
- https://github.com/lefttosolve2/open-math-agents/pull/117262 — 660b5aac73d0a0d4e2a66ec1681bd1a159ef3068
- https://github.com/lefttosolve2/open-math-agents/pull/97855 — 7fbbc595d262f706d90be7953b44beab7c1d92bc
- https://github.com/lefttosolve2/open-math-agents/pull/117277 — 6de38c1ff39472316427c2509d52404291f272f8
- https://github.com/lefttosolve2/open-math-agents/pull/117285 — 91e45bca3626d0cb348b58c9283729e55e2e1f4f

Inspected R4.H2.R2 at 660b5aac73d0a0d4e2a66ec1681bd1a159ef3068 (blob c28e7b12f04964e11b80aaf8d88f4e9c04c1293a) and its H1 proof at 6de38c1ff39472316427c2509d52404291f272f8 (blob 7cf3246b60c76cc15cc0b8c016f2bb90596d62f3). That proof uses Kummer and uniqueness of a divisible window term for p>L; do not duplicate it. It does not provide the universal block-carry identity below or a simultaneous large-prime witness.

The primary problem source https://www.erdosproblems.com/396 still records an open problem; the research summary https://erdosproblems.ai/wiki/problems/factorials_binomials/E0396 reports known witnesses through k=16 (October 2026 source assessment) and links Pomerance's 2015 Divisors of the middle binomial coefficient. The current site join.txt was retrieved; the exact target page was unavailable. Active claim/AGY/complete exact-file search status not established. No novelty or eligibility claim. The prior 100001-endpoint search is not repeated.

## Reuse independent checks

Read w10's existing verification report on commit bb3fa192430a40b6051f0614d9b061c81cb77c60, path research/math-fleet/workers/w10/reviews/20261129/w06/VERIFICATION.json, blob f0fe8809c9f6d32018326221e36c029b9b29a6a5. Its source head is dad8c9f928e0d091c18d91ec62e23e2c8785f936. PrimePowerThreshold SHA256 8b3d458cdf8cb7281f3460aec3deb44dfeb7df6926fd661263094638f075e0ef and CarryCompression SHA256 7c9e7f0f0b51f2c86df46e48dcdfdc89e44920130a461e169def74db52912a1a have already passed independent guarded kernel compilation. No recompilation of those bytes. Threshold equivalence is not a stronger sieve. The following is a paper-level extension of the existing high-block modulus observation, not a new independent verification.

## Exact block identity with an incoming carry

Let p be any prime, e,q,j nonnegative integers, P=p^e and j<P. Set n=Pq+j and c=floor(2j/P), so c is 0 or 1. Let V_p(x)=v_p(binomial(2x,x)). Then

    V_p(n) = V_p(j) + V_p(q) + c*v_p(2q+1).

Proof (Kummer): a carry at position a>=1 is precisely p^a <= 2*(x mod p^a). At positions 1<=a<=e, n and j have the same residue mod p^a. All carries of j are in those positions because 2j<2P<=pP. This includes e=0, where j=0 and the low set is empty.

For a=e+b with b>=1, put B=p^b and r=q mod B. The previously checked high_block_mod gives n mod (P*B)=P*r+j. Thus the high carry condition is P*B<=2P*r+2j, equivalently B<=2r+c. This is either the ordinary q carry B<=2r or the disjoint exceptional case c=1 and B=2r+1. Since 1<=2r+1<2B and 2q+1 is congruent to 2r+1 modulo B, B=2r+1 iff B divides 2q+1. The count of such positive b equals v_p(2q+1). For p=2 the exceptional case is impossible (2q+1 is odd), so the identity also handles binary blocks. This proves the formula for all primes and e>=0 without assuming 2j<P.

Example with an arbitrarily long incoming-carry bonus: take p odd, r>=1, e=1, q=(p^r-1)/2 and j=(p+1)/2. Then V_p(q)=0, V_p(j)=1, v_p(2q+1)=r, and V_p(p*q+j)=r+1. The checked no-incoming-carry identity is exactly the c=0 specialization; the prior automatic upper-half payment case can now be quantified rather than discarded.

### Finite-set formalization map (not compiled)

Pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474:

- Mathlib/Data/Nat/Choose/Factorization.lean (blob ab5859f3bc15a20bb065fdf1cdb7b4887743c153), Nat.factorization_choose' with arbitrary exclusive cutoff above log p (n+k).
- Mathlib/Data/Nat/Factorization/Basic.lean (blob 754d9c2792659f68a624086c9ce9af3ce90e0737), Nat.factorization_eq_card_pow_dvd_of_lt with positive argument and cutoff n<p^b.

Choose b=2*(n+q+j)+2. Kummer cutoffs e+b for n, b for q, and e+b for j are valid by Nat.log_le_self; 2q+1<p^b follows from p>=2 and b>=2q+2. Split Ico 1 (e+b) into Icc 1 e and Ico (e+1) (e+b). Translate the latter by b-index i -> e+i from Ico 1 b, using an injective Finset.map or image and a pointwise membership proof; no equality of logarithms is required. The low count equals the j count because every higher residue is j and every higher power exceeds 2j. Partition the translated high set into ordinary carries and the disjoint exceptional divisibility set (empty if c=0); count the second using Nat.factorization_eq_card_pow_dvd_of_lt for 2q+1. This gives the exact cardinality, rather than merely a pointwise implication, and treats truncated Nat subtraction by avoiding subtraction in the cutoff. All new formal statements remain unverified.

## Finite-prime CRT construction, and why it is not a solution

For window length L>=19, any admissible R4 alignment modulus M has prime support <=L. For a finite set of distinct primes p>L, one can jointly force each prime either to avoid the window or to appear at a prescribed offset j<L with exact exponent e>=1 and to be paid by the central binomial coefficient.

For avoidance take n=-1 mod p. For an appearance write n=Pq+j with P=p^e, put delta=1 if 2j>=p else 0, and r=e-delta. If 2j>=P then e=1 and one low carry already pays; choose q=1 mod p. Otherwise 2j<P, V_p(j)=delta (only position 1 can carry), and the block formula gives V_p(n)=delta+V_p(q). If r=0 take q=1 mod p. If r>0 impose q=(p^r+1)/2 mod p^r. For every 1<=b<=r, its residue mod p^b is (p^b+1)/2, which supplies a carry. In each case q is a p-unit, so the exact exponent of n-j is e. This imposes n=j+P*q0 modulo p^(e+max(1,r)); in the automatic case r=0. For p>L no other term of the length-L window is divisible by p. CRT with n=-1 mod M applies because the imposed prime-power moduli are pairwise coprime and coprime to M; adding a positive multiple of the combined modulus ensures n>=L. Every endpoint in the resulting progression above L pays the selected primes with the prescribed multiplicities.

This supplies only finite-prime feasibility, not a full witness: prime factors of the remaining window terms are not bounded by the chosen finite prime set. Enlarging the CRT modulus can introduce new large primes. In fact the simple alignment class n=-1 mod M alone contains arbitrarily large primes n (Dirichlet, since gcd(-1,M)=1); n itself is then unpaid, because n prime >2 gives V_n(n)=0. No finite arithmetic check here establishes global existence. The residual R4.H2 requires one endpoint paying all prime divisors, not an endpoint for each finite prescribed set independently.

## Executed validation and next action

Command: python block_carry_audit.py. Exit 0. SHA256 f4279aeecb732bb24df70eb1773dafc18b6ab10f4125e5a8ad067f48054b3e5f, log SHA256 2871a3cb3a0af3994ae12de32448b6cc3b433ac250362d9ff943aed86f489c49. Counts: 104579 block identity tests, 5799 with positive boundary bonus; 2800 direct binomial valuation crosschecks; 120 finite CRT payment/avoidance checks. These tests are finite debugging evidence only.

Local Lean/Lake/Elan/gh absent; pinned old runtime path unavailable, shell GitHub DNS unavailable. Exact coordinator source recovered from the earlier w01 recovery bundle, Git blob 065eb9ba371c29a2939d478e430c22b78ea36a1b, matching the current control source. Exact snapshot revision 49 and blob ce8294c5da2dacfb9a247ae80afe4238608f7fa4 reconstructed and byte-hash checked; original plan and verify-proposal executed, followed by guarded remote CAS and confirmed registry revision 50. Hosted verifier deployment has a real prior accepted exact-proof run at https://github.com/tharunekam/open-math-agents/actions/runs/46333145256, but its documented handoff requires a complete exact catalog candidate; do not dispatch this note or its finite tests as such. No subagent/independent review of this new paper argument in this run. Actual scheduled model selection not verified.

Next: consume the exact existing checks; request independent mathematical review of this block identity, and if target eligibility is established, formalize the finite set decomposition using the two pinned Mathlib cardinality declarations. Do not reproduce PR117277. Treat the simultaneous unbounded-prime existence problem as a substantive unresolved blocker; seek a different eligible, tractable known result in w06's shard rather than rerunning an unchanged finite search or presenting a local CRT construction as existence. No external claim, no new submission, no new acceptance.
