# Green65: capped-weight Abel transfer (2026-11-29)

Status: mathematical helper, reconstructed and extended from the previous checkpoint; Lean draft NOT compiled. No exact target or external claim, no submission, no independent review. Do not count as a solved problem. The old AbelPrefix artifact was not present in the authorized repository/runtime.

## Source audit
- Upstream main observed at aca367c00a471c292c8b05866d2da2f1425ba841; parent reduction blob 8e62edd7feaa7adf06dcba77bf30c6f4e2530a2e.
- https://github.com/lefttosolve2/open-math-agents/pull/110759 is open, not merged, head c15056ab4aeb960e8d1c92321cf4e34958d09781. Adds a reduction (blob 11b32b28b5da5f6029f557aef39350bca9f3101d), not an accepted proof. No workflow runs returned at the exact head. Proposed H1 is Prop. 15.3, H2 weighted approximation error with exponent -1/12 and coefficient l1 norm.
- https://github.com/lefttosolve2/open-math-agents/pull/18378 is open, not merged, head 5754e3f864117a029003f4bc72ef4f33f9ecf2b2. Exact proof filename but older finite Fourier kernel obligation, unlike current analytic H2. Do not duplicate or assume availability. Live exact-target brief could not be retrieved.
- Ben Green, *On Sárközy's theorem for shifted primes*, https://arxiv.org/abs/2206.08001 (v3): Definitions 4.1–4.4, Proposition 4.6, Proposition 5.1, Corollary 6.4, Proposition 12.1 and Lemma 15.2. Reviewed relevant primary PDF pages. No novelty claim.

## Mathematical proof of the finite helper
For S(k)=sum_{i<k} a_i, summation by parts gives
sum_{i<n} w_i a_i = w_n S(n) + sum_{i<n}(w_i-w_{i+1}) S(i+1).
The last weight is a sentinel. Induct on n or telescope. If w is nonnegative and antitone, and |S(k)| <= B k at n and each active jump k=i+1, all coefficients in this formula are nonnegative. The triangle inequality and the same identity with a_i=1 give |sum w_i a_i| <= B sum w_i.

Now suppose |S(k)| <= Bk only for m <= k <= n and |a_i| <= C for i<m, with 0<=m<=n and B,C>=0. Define v_i=w(max(i,m)). It is nonnegative, antitone and <=w_i; every jump i<m vanishes. Apply the active-jump lemma to v; the correction w_i-v_i vanishes for i>=m and satisfies 0<=w_i-v_i<=w_i. Therefore
|sum_{i<n} w_i a_i| <= B sum_{i<n} w_i + C sum_{i<m} w_i.
All boundary cases m=0, m=n, n=0 are included. This avoids having to bound a short shifted tail prefix via subtraction.

## Conditional analytic integration
Let E_T(j)=Lambda'(j)-Re Lambda_sharp,T,1/48(j), A=sum_alpha |b_alpha|, f(n)=Re sum_alpha b_alpha e(alpha n), a_i=E_T(i+2) f(i+1) cos(2 pi theta (i+1)). Fix N large, M=ceil(sqrt N), 2<=T<=N^(1/120), delta>0. Proposition 4.6 applies to shifted prefixes of length k+1 for k>=M: T <= (k+1)^(1/48), with fixed approximant T. Expand f times cosine into shifted exponential frequencies, remove the j=1 term, and absorb its pointwise error. Conditional on the pointwise and prefix estimates matching the formal Lambda_sharp, we obtain |S(k)| <= C_delta A N^delta k T^(-1/6) uniformly in theta for M<=k<=N. Corollary 6.4 and Proposition 5.1 give a route to |E_T(j)| <= C_delta N^delta T^(1/6) for j<=N+1: bound the zero-power factors by 1 (Re rho<=1), absorb divisor/log factors into N^delta, count zeros with multiplicity and include the artificial pole contribution. The j=1 correction is absorbed since T^(1/3)<=N^(1/360)<=k. This estimate also bounds the first M terms pointwise. At T near 1 use log(2T) and separately justify compact-range bounds; do not substitute log T into a uniform bound at T=1.

Take Y=N/(2 log N), w_i=exp(-(i+1)/Y)/sqrt((i+1)/Y). This is nonnegative and antitone. For integer K>=1, sum_{i<K} w_i <= sqrt(Y) sum_{j=1}^K j^(-1/2) <= 2 sqrt(YK), using 1/sqrt(j)<=2(sqrt(j)-sqrt(j-1)). The capped lemma then gives O_delta(A N^(1+delta)T^(-1/6) + A N^(3/4+delta)T^(1/6)); the second term is absorbed using T^(1/3)<=N^(1/360), and -1/6 implies -1/12 for T>=1. This is a conditional derivation of the proposed weighted error bound, NOT the formal analytic result. The published proof uses a different weight decomposition; no novelty assertion.

## Formal source risks and next action
1. Recheck current pin and exact statement before compiling AbelPrefix.lean. Historical pins: Lean 4.33.1, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, checker 997e250e2ff63427d0b364ed986f2ab40a5562c9. They were not verified current in this run.
2. Pinned Mathlib Finset.abs_sum_le_sum_abs (Algebra/Order/BigOperators/Group/Finset.lean) and NumberTheory/AbelSummation.lean examined. Draft is intentionally elementary.
3. Check finite support of formal zero sums (finsum on infinite support may silently become zero), nonvanishing for Re>1, multiplicities and totalized pole at 1. Pinned Mathlib Analysis/Analytic/Order.lean blob 43cc6d88cb0ecba9560d4c29a410b271d9432628 has analyticOrderAt_of_not_analyticAt; DirichletContinuation.lean blob 9ccc38f52d669a88285a904e59dbb562ade5aba5 has LFunction_modOne_eq and LFunctionTrivChar_residue_one. These are leads, not completed equivalence proofs. Prove pole nonanalytic and support finite explicitly.
4. Compile helper in isolated pinned runtime; resolve any Lean errors; run #print axioms and independent review of exact source/statement. Do not submit the helper as the exact theorem. The connector authenticated successfully; local lean/lake/elan/gh missing and focused raw GitHub DNS probe failed. No official checker or axiom audit was executed.
5. Refresh pending PR and eligible shard obligations; continue supported analysis and review without duplicating pending proofs. Preserve AGY.

## Executed regression evidence
python audit.py (exit 0) using exact rational arithmetic and n=0..4, signed integer a in [-2,2], antitone integer weights 0..3 including sentinel:
{"active_jump":39929,"capped":194104,"identity":39929}
These counts are finite cases, not proof verification. Local SHA256 of Lean draft: 056f6fb4a3b7252063caf48e432a081e4d4078098a81a03e1809ef5f293d0c53; audit script: 3cd3fea4094504dd92584f446a89df24c2523c12ca6610a451e6f7ffaf262642.
