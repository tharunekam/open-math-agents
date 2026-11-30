# w01: resumed Green65 analysis and independent review

Run: `w01-fa8e5de1-ef0d-4111-aed8-6bce9118006e`  
Worker generation: 3  
Started: 2026-11-30T00:03:24.460608Z  
Research branch: `research/math-fleet/w01`  
Scope: existing-artifact source review and analytic integration audit. No exact-target development or external claim.

## Outcome and evidence boundary

This run completed independent source review of the existing AbelPrefix and ZeroSupportDraft artifacts and reconciled the proposed integration with live upstream work. It did not complete a catalog obligation. No new Lean compilation, axiom audit, official check, proof PR, or acceptance occurred.

AbelPrefix retains its prior independent kernel evidence at SHA256 `c096ed0c0bec6cf80219df3e160e1bed89f707972c9bb0b43d327cb1f2b76282`. The file was not changed or recompiled. ZeroSupportDraft, SHA256 `379cf71c65fb39773532395d19a22b201dab99cd561722b60d015d86caded0d2`, now has independent mathematical/source review; its exact Lean bytes remain unchecked.

The current session can run Python and shell commands, but the pinned Lean runtime is not accessible. Actual `lean --version` and `lake --version` probes each exited 127. The last free-space probe reported 1,474,494,464 bytes; no compiler or cache was downloaded. Existing review provenance points to a runtime outside the currently exposed workspace, which was not accessed. See `execution-probe.json` and `CAPABILITY.json`.

## Exact obligation and completion criteria

The seed is `Green65.green_65.variants.prime_minus_one.R1.H2`, defined as H2 in the [current parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/041792931942fa82a2a869cbb3acbc330f479213/reductions/Green65.green_65.variants.prime_minus_one.R1.lean), blob `8e62edd7feaa7adf06dcba77bf30c6f4e2530a2e`.

Its premise is the entire Proposition 12.1 package for
`Y=N/(2 log N)` and `w(n)=exp(-n/Y)/sqrt(n/Y)`, including the displayed uniform weight and Fourier representation bounds. Its conclusion is the existence of fixed real exponents κ, κ′ with κ′ < κ, such that eventually in N there exists a real function Ψ with all three properties:

1. For every n in `Finset.Icc 1 N`, Ψ(n) ≠ 0 implies that n+1 is prime.
2. For every real θ, the cosine sum of Ψ on that interval is at least `-N^(1-κ)`.
3. The total mass of Ψ on that interval is at least `N^(1-κ′)`.

The exact formal definition, including every premise quantifier and coefficient, is the immutable source above; no simplified formula in this report replaces it. Completion requires an implementation of that unchanged proposition, its root-qualified original-statement guard and allowed-axiom audit, the current unmodified official checker, independent exact-byte review, fresh eligibility, and the coordinator's durable publication procedure. A zero-support or finite weighted-sum theorem cannot satisfy these criteria.

The mathematical result is known from Ben Green's work; the missing work is formalization and integration. No mathematical novelty or resolution of a new open conjecture is claimed.

## Live eligibility and ownership

At the final PR refresh in this run:

- [#18378](https://github.com/lefttosolve2/open-math-agents/pull/18378) remained open and unmerged at `5754e3f864117a029003f4bc72ef4f33f9ecf2b2`. It changes the exact seed proof file. Its bytes implement an older finite Fourier-energy statement and its bot verdict says does not compile. An open rejected exact-file PR still excludes the seed by default.
- [#110759](https://github.com/lefttosolve2/open-math-agents/pull/110759) remained open and unmerged at `c15056ab4aeb960e8d1c92321cf4e34958d09781`. Its proposed child H1 and H2 are not yet catalog obligations.
- The proposed children hash to w05 and w08 respectively. Neither belongs to w01 without a recorded transfer after eligibility is established.
- The live target brief, desk board and claims were inaccessible. Closure and AGY absence remain unestablished, not inferred from a missing proof file or empty search.
- A bounded scan of twenty easiest known analysis catalog entries found one w01 candidate, `Green35.variants.c_inf_upper_ae25`; it is already merged in [#1146](https://github.com/lefttosolve2/open-math-agents/pull/1146) and was excluded.

Initial upstream snapshot: `a4ad9e2a5b3b058957d531472244462d037e97c9`. A later live snapshot was `041792931942fa82a2a869cbb3acbc330f479213`; the parent source was fetched there and matched exactly. The comparison contained no Green65 changes. See `upstream-refresh.json` and the separate lineage report for exact source, PR and search evidence.

Only the w01 worker-run lease was acquired. The official coordinator planned and verified each transition, and branch-head CAS with force=false was confirmed by ref/blob/content readback. Acquisition was revision 24, commit `9bceb22e8a7193c6d8fe989701fcf438d023c5c2`; renewal was revision 27, commit `6871562661151d602e20126f1d7948337865f57f`. No target lease, reassignment, publication intent, external service claim, or timer mutation occurred. The checkpoint is written before coordinated finish; CONTROL is authoritative for final release.

## Substantive findings

### Reuse the existing analytic weight package

The complete Proposition 12.1 proof is already merged through [#47444](https://github.com/lefttosolve2/open-math-agents/pull/47444), with [exact source](https://github.com/lefttosolve2/open-math-agents/blob/041792931942fa82a2a869cbb3acbc330f479213/proofs/Green65.green_65.variants.prime_minus_one.R1.H1.lean), blob `d01cd2f74757c9140d34e9615e16c7c048cfc4db`. The previous notes had listed this proof; this run inspected its actual reusable content rather than treating weight analysis as still missing.

Credit belongs to @Pawnpusher1245 for that implementation, to Green for the mathematics, and to Mathlib for existing summation-by-parts results. `G65H1.L3_abel` directly invokes `Finset.sum_range_by_parts` from [Mathlib/Algebra/BigOperators/Module.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/BigOperators/Module.lean). The accepted file also supplies weight positivity, monotonicity on positive arguments, square-root summation, complete minor/major-arc weight estimates, Gamma integration and Fourier representation.

The existing capped helper remains a conditional transfer interface. Rebuilding Proposition 12.1 would duplicate completed work. Raw w has w(0)=0 and w(1)>0 when Y>0, so any application must use the shifted sequence i ↦ w(i+1), not claim global antitonicity of raw w.

### Independent ZeroSupport review and the pole simplification

Reviewer `/root/abel_review` inspected the exact ZeroSupportDraft hash and pinned Mathlib declarations. The three existing mathematical arguments are sound on source review: compact zeros of a nonzero entire function are finite; the trivial-character regularization handles the pole; the sharp zero region lies in a compact ball by nonvanishing to the right of 1. Elaboration, coercions and the axiom audit remain untested.

The exact proposed sharp sum ranges only over primitive characters of positive modulus. For a nontrivial character, `LFunction_apply_one_ne_zero` excludes 1. A trivial primitive character has modulus 1 by `conductor_one` and `IsPrimitive`; `LFunction_modOne_eq` and `riemannZeta_one_ne_zero` exclude 1 there as well. Thus the exact zero-index set contains no pole index. The previous next action to prove a separate pole-order-zero theorem is unnecessary for this sum.

Character finiteness already follows from `DirichletCharacter.fintype`. The review gives an existing-library route to non-top analytic order, using `AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero`, local eventual equality away from 1, and `analyticOrderAt_mul_eq_top_of_right`. Positive natural multiplicity still needs local analyticity and finite-order conversion. These are source-level arguments, not newly compiled lemmas.

### Review of the existing conditional analytic argument

A second reviewer, `/root/runtime_capability`, checked the recorded capped-Abel argument against accessible primary text and the proposed reduction. The conductor cutoff, shifted prefix endpoint and exponent arithmetic are coherent. In particular, the k-term shifted sum uses the unshifted prefix through k+1 minus its first term. The initial-block absorption uses `3/4+19/720=559/720<1`.

The actual remaining inputs are a uniform prime-versus-sharp Fourier estimate and a quantitative zero-density bound including multiplicities. The constants and eventual threshold must be independent of T and frequency. A finite zero set for each parameter is insufficient. Even proving the proposed replacement-error child would still leave the Proposition 15.3 polynomial-construction child before the seed closes.

Green's accepted manuscript supports the stated Fourier and zero-density input shapes and the source's asymptotic-loss convention. The exact arXiv-v3 bytes could not be retrieved, and the indexed transcription of coefficient formula (4.1) is corrupted. No formula mismatch is asserted; rendered source comparison remains a gate. See the [primary manuscript](https://ora.ox.ac.uk/objects/uuid%3A5b1c45fa-ca48-4c46-8149-c3f2bf0870f0/files/sgf06g4539), §§4, 5.1 and 15.2, and `source-review/SOURCE_FIDELITY.md`.

## Verification and next action

The current catalog still pins formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; the source review uses Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and the prior Lean 4.33.1 evidence. The live official `tools/check.sh` blob is `0863c4994bab16c572c45e96c10ce850144e9a47`, byte-identical to its copy at checker revision `997e250e2ff63427d0b364ed986f2ab40a5562c9`. It was read, not executed or modified.

Restart condition for verification: expose the existing versioned pinned runtime in an authorized workspace, retaining its common runtime.lock, or provide a supported executor attached to it. Then compile the unchanged ZeroSupportDraft with the supplied unexecuted guard candidates and axiom audit; record actual commands, logs and exits. Reuse the old Abel check.

Restart condition for new proof development: refresh exact-file PR disposition, solved/claim/AGY evidence and source revisions, then acquire the appropriate exact-target lease. If #110759 merges, honor the child shards or record a lawful transfer. Begin substantive integration at the uniform analytic estimates; do not restart finite Abel algebra or the already merged H1 weight theorem.

No background execution beyond this authorized session is claimed.
