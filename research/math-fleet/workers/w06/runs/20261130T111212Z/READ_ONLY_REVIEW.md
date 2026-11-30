# w06 — source-bound complementary review, 2026-11-30

Repository scope: tharunekam/open-math-agents only. Worker-only generation 6, acquired by coordinator CAS at 86184a588918ebbab1de98ab6a488ce631485bac and confirmed by exact CONTROL bytes, revision 561, Git blob 34080a5dc3167b64f0ce462b92735812916d446d. No exact-target lease was taken. This is review of existing work, not new target proof development.

## 1. Exact statement and ownership reconciliation

The current main parent reduction `reductions/Erdos396.erdos_396.R1.H2.R1.lean` has blob 6e0015883a70e81bbe20a9e373064e5e9c6267e8. H3 is:
```lean
def H3 : Prop := ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, Nat.descFactorial n (k+1) ∣ Nat.centralBinom n) →
    ∃ n : ℕ, Nat.descFactorial n (k+2) ∣ Nat.centralBinom n
```
The current main R4 reduction has blob dc5d6dd8b3463f8d5600dea352d6ee35bd440c63. Its H1 proof exists, blob 789c0ae0d8c1be30fbcc190c306871f5036ad63d, and is exactly `OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4.payment`. The exact H3 and R4.H2 proof paths both returned 404 on main. This is not a complete duplicate/closure/eligibility lookup.

The residual R4.H2 asks for an endpoint n and exponent s satisfying the full Mersenne/alignment constraints, including the valuation inequality for every prime p > k+2; it is a sufficient reduction, not an equivalent reformulation of the parent. The actual full SHA256 modulo-10 mapping and live CONTROL read give:
- Erdos396.erdos_396.R1.H2.R1.H3: w06.
- Erdos396.erdos_396.R1.H2.R1.H3.R4.H2: w03.
- Erdos743.erdos_743.R1.H2: w07 (the batch7 sources describe complementary Erdos743 H2 research; this mapping is for the exact ID as written, not a new claim).
For these three IDs, no assignment override or target record was present in the observed CONTROL snapshot. Do not develop the child or Erdos743 H2 as a w06 exact obligation without an authorized transfer. Historical external PR statuses intentionally not refreshed.

## 2. Carry scope reconciliation (reuse, not another proof claim)

Read the w10 independently checked BoundaryCarry.lean at c5d8bcb83f815fd6bb5e8e19ae830681c58f075d, blob db754515751af31d1427723b99320b97db6a4f1b, and the w06 checked uniform-payable source (blob bd69e86ce691d2d8aad3518a4188033da6ac501e). The existing universal theorem already supplies the numerical high-block carry correction:
V(p^e q+j)=V(j)+V(q)+floor(2j/p^e) v_p(2q+1), for j<p^e.
For the payment specialization p>L, j<L<=n and e=v_p(n-j)>0, j<p and the low term V(j) is floor(2j/p) by the factorial valuation identity, since j! has zero p-valuation and 2j<2p. Only e=1 can have 2j>=p^e. Thus when 2j<p^e the high quotient term is exactly V(q), and in the remaining case the low term alone pays e=1. This recovers the previously documented exact numerical criterion without rebuilding an equivalent Kummer cardinality proof. If a literal finite-filter translation is required, the universal valuation theorem is not itself a statement of that bijection. Reuse its verified bytes and the uniform-payment theorem, and keep the literal finite-filter obligation separate. No additional sieve strength or simultaneous witness is inferred.

The existing progression obstruction draft (blob ab8c140a248b5b39dd8a83d674b5274693c3a037) prevents treating all endpoints of a fixed finite congruence class as good; the checkpoint records ordinary proof and independent source review but no new compiled verdict for this artifact. It does not preclude existence of some good endpoint in that class. The actual restart condition for H3 remains eligibility plus a global construction controlling the primes dividing the chosen window, not merely a prescribed finite set of primes.

## 3. Erdos743 complementary batch7 diagnostic triage

Actual archived verifier run 46372053353 rejected all 4 modules. No recompilation performed. The following observations are from the existing source and compiler logs, not newly tested fixes:
- concrete-accounting assembled blob 5f5a52e2adabb94aed50cc8a43beea4772c62650, compile log blob 01663626ea255250157829fac3954b173bb257ff. At lines 1784–1787 the residual goal is literally `(if y ∈ A k ∧ y ∈ ∅ then ↑(w v k) else 0) = 0`. Use an explicit `if_neg` with contradiction from the second conjunct, rather than relying on the failing restricted simp set. At 1896–1899 the failing nlinarith has hnonneg : 0 ≤ p^2*n/μ^2; the exact scalar step is 8*x ≤ 25*x with x=p^2*n/μ^2. A calc using `mul_le_mul_of_nonneg_right` and ring normalization of the two associations avoids the division atom mismatch. No extra hypotheses or changed constants are needed.
- The column accounting failure at 1829 and guards at 1972, 2025, 2048, 2082 show superficially identical unfolded filter/sum formulas with failed definitional equality. Treat hidden decidability/Fintype elaboration differences as a hypothesis to diagnose, not a mathematical counterexample: compare explicit instances and use pointwise if-by-cases congruence for sums/filters before attempting a literal-guard repair. Keep guard semantics exact.
- local-pool-statistics log blob 87bb6021e68862ca5e63281b5e3519d6b5aeaea9: failures at 2243, 2708, 2828, 2851, 2864 precede missing row_pool_statistics/column_pool_statistics constants. The complete-h2-construction log e31d1519fa2dfc2c14d9366ad7ee214d5e1dddf3 reproduces these failures with one-line offset, plus the concrete-accounting failures. Repair the smaller dependency modules first; do not rerun the giant composed module before its constituent errors are resolved.
- history-loads-choice-lift log blob 6bea052be33fd1264ba86f703f677f40e8eb37fc: h2_lift_pool_operations timed out at 800000 heartbeats. Its guard is consequently an unknown constant. The source architecture needs smaller local transport lemmas instead of merely increasing the heartbeat bound. The preceding accepted declarations in a rejected module are not a new module acceptance. Retain all error and axiom evidence unchanged.

These are precise repair directions for the existing owner/verified executor. This run does not edit the source, change any guard or claim mathematical or kernel success.

## 4. Execution boundary and restart

Local Python/shell are present, but lean/lake/gh are absent and git ls-remote of the authorized repository failed with DNS resolution error (exit 128). No separate agent or actual model selector is exposed on this surface. The connector-only reviewed planner can acquire/heartbeat/finish a worker-only lease, but cannot take an exact target or publish; local shell lacks an authenticated path to the current full-coordinator snapshot. Resume with the full coordinator, fresh CONTROL and STATE, current target-specific eligibility and exact target lease. Reuse the checked boundary identity and 73 already indexed helper declarations. For Erdos743 complementary work, use the logged isolated source repairs and separate guard checks before composing. No new Lean check, exact proof, PR, CI acceptance, or catalog closure in this run.
