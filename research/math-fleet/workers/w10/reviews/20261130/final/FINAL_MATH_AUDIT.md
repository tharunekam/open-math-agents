# Mathematical audit handoff — 30 November 2026

**No new catalog obligation or whole parent problem was closed by this pass.**
This handoff consolidates existing evidence; it adds no remote lookup, proof
development, compilation, claim, submission, or mathematical re-review.
Its companion [FINAL_MATH_AUDIT.json](FINAL_MATH_AUDIT.json) preserves exact IDs,
source hashes, proof bindings, all 25 queue cards, and their qualifications.

## Progress that can be counted

The 25-card queue has **4 completed cards and 21 blocked cards**: 11 blocked on
inputs, 6 on dependencies, 2 on target eligibility, and 2 on recorded live-owner
conditions. Every card has `dispatch_eligible: false` in the supplied snapshot.
This is an advisory backlog, not 25 active workers or 25 solved problems.

| Completed card | Actual scope | Credit limit |
| --- | --- | --- |
| 01 — w01 ZeroSupportDraft | Three kernel-checked, reviewed helper lemmas | Does not prove Green65 H2 |
| 23 — A398769 rotation handoff | Independent review of an ordinary mathematical proof | No Lean proof or catalog closure established by that review |
| 24 — Hilbert H2 source review | Semantic review of an existing complete catalog reduction leaf | No new mathematical result |
| 25 — Hilbert H2 official check | Exact source, statement guard, axioms, and unmodified official checker accepted locally | Existing composite proof; prior merged children already supplied the obligation |

Use **complete catalog obligation** only for the exact registered statement,
which may itself be an intermediate leaf. A **helper** proves a smaller or
conditional statement. **Ordinary research** includes paper proofs, source
correspondence, numerical evidence, and plans; it is not Lean verification.
An infrastructure rerun of accepted bytes is deployment evidence, not another
mathematical completion.

## Hilbert5: preserve prior closure and authorship

Let `D = Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H1`
(dimension monotonicity), and
`K = Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2`
(finite kernel). Each already had a merged reduction and three merged child
proofs before direct PRs 121832 and 121933. The closure audit inferred their
existing closure from these implications and children; it did not recompile
an assembled certificate.

| Exact target, using D/K above | Prior author | Merged PR |
| --- | --- | --- |
| `D.R1.H1` | minimumnz | [72881](https://github.com/lefttosolve2/open-math-agents/pull/72881) |
| `D.R1.H2` | wispiANt | [59366](https://github.com/lefttosolve2/open-math-agents/pull/59366) |
| `D.R1.H3` | jleguina | [58511](https://github.com/lefttosolve2/open-math-agents/pull/58511) |
| `K.R1.H1` | minimumnz | [73070](https://github.com/lefttosolve2/open-math-agents/pull/73070) |
| `K.R1.H2` | wispiANt | [60071](https://github.com/lefttosolve2/open-math-agents/pull/60071) |
| `K.R1.H3` | jleguina | [59647](https://github.com/lefttosolve2/open-math-agents/pull/59647) |
| `Hilbert5.hilbert_fifth_problem.R1.H1.R1.H3` | minimumnz | [73504](https://github.com/lefttosolve2/open-math-agents/pull/73504) |
| `Hilbert5.hilbert_fifth_problem.R1.H3` | yhay81 | [30159](https://github.com/lefttosolve2/open-math-agents/pull/30159) |

The audit snapshot was upstream
`25fa91dfddc5401d238f5ca70e029219b13d2abc`. All eight merges and source blobs were
bound. Exact current-main membership was independently bound only for
PR #59366's leaf and PR #30159's analyticity proof; other endpoint reads were
incomplete or rate limited. **Those failures are not evidence of absence.**

Direct H2 [PR #121933](https://github.com/lefttosolve2/open-math-agents/pull/121933)
at `c79370c2407cec440352227131f0b5e03d25d96f` passed the local official check at
00:46:39 UTC with `propext`, `Classical.choice`, and `Quot.sound`. Reuse the
[published exact-byte report](https://github.com/tharunekam/open-math-agents/blob/cd735c3477186f9e0d2d985dab499663dc93c049/research/math-fleet/workers/w10/reviews/20261130/hilbert-h2/VERIFICATION.json).
Direct H1 PR #121832 also has recorded exact-head upstream kernel acceptance.
Neither establishes a new target closure here. Their recorded open/unmerged
states are historical observations, not a fresh status claim in this handoff.

**The full Hilbert5 catalog theorem is not established by this audit.** The
nearest unclosed hypothesis on the audited NSS branch is
`Hilbert5.hilbert_fifth_problem.R1.H1.R1.H1`: Gleason–Yamabe compact normal
approximations, quotient dimension bounds, and stability under intersections.
Its direct proof was absent and no reduction was registered in the complete
inventory at the audit pin. Its live eligibility, pending submissions, ownership,
and feasibility remain **unassessed**. This is substantial known-theorem
formalization, not an actionable easy target or an assignment.

Also exclude `Hilbert5.hilbert_fifth_problem.R1.H2.R1.H2` from proof attempts:
the revised R2 source contains `not_analytic_of_canonical_coordinates`, whose
negated statement matched the old H2 in the closure audit. Completion of the
revised `Hilbert5.hilbert_fifth_problem.R1.H2.R2` route remains unestablished.

## A398769: ordinary proof retained; descendant blocked

`oeis-a398769.R1.H2.R1.H1` remains blocked by unmerged prerequisite
[PR #116397](https://github.com/lefttosolve2/open-math-agents/pull/116397), head
`7f3844b03bc2cda33b6323db786e47c014289d02`. Its sole changed file is
`reductions/oeis-a398769.R1.H2.R1.lean`, blob
`91204ece0cd8806ed85ddd54711337eba9358953`. At upstream
`a193e9ad363f3c6f3f0fd2013b1fe2ad0b34ff3d`, both this prerequisite and the
descendant proof path were absent. Exact-ID PR search returned zero candidates;
external claims and differently titled PRs were not exhaustively cleared.

Default shard owner is **w01**. Control revision 43 had no override/target record,
and w01 generation 4 had no lease. This dated snapshot grants no future lease.
The prerequisite author's repository is `davidNbreslauer/open-math-agents`; the
author reports an already Lean-checked saved child, whose artifact was not
independently verified in the eligibility check. Preserve that prior-work signal.

Reuse the ordinary proof and independent review at
`281dbeb2099a3c1db8b582b20607402a065d7d05`, under
`research/math-fleet/workers/w10/reviews/20261130/continuations/w09-rotation`.
Do not repeat their unchanged mathematics or claim A398769 solved. Revisit the
descendant only after the prerequisite changes, then check exact-file occupancy,
the reported prior Lean artifact, live ownership, and formalization feasibility.

## Standing exclusions and preserved baselines

| Exact target | Queue disposition |
| --- | --- |
| `oeis-a293715` | Settled elsewhere; retain exclusion |
| `Erdos1171.erdos_1171.variants.mono_k` | Existing settled/refuted/occupied exclusion; do not resolve its ambiguity by guessing |
| `Erdos23.erdos_23.variants.n1` | Already proved/occupied |
| `OeisA158110.a_1` | Already proved; shortening work is not a fresh target |
| `Erdos142.erdos_142.variants.lower.R20.H2` | Refutation already checked; step-disproof publication policy blocks submission; do not alter checker flags |
| `oeis-a117547` | Existing full-proof PR #121408 and reported merged-child closure; reconcile evidence rather than create a duplicate root proof |

Retain the checked Abel-prefix, HallFactor, FactorCutArithmetic, w05 witness,
w06 threshold/high-block, and ZeroSupportDraft helpers at their exact hashes in
the JSON. Their parent problems remain separate obligations. The corrected
w08 collision/wedge argument is mathematical research; reconcile its exact
artifact and review before translating it into Lean. A117547's two reported
child merge commits are `60102f2d075eb6277de41061e9d23a0e9d36a194` and
`c660a4958e35e2778cb7211c79abe11ac2427626`; exact child-ID/evidence reconciliation
is still a queue task.

## Work resumes on a concrete change

| Cards / area | Required new evidence and next work |
| --- | --- |
| 01,23–25 completed work | Changed source/checker assumptions or a concrete defect; otherwise consume existing evidence |
| 02–03 Green65 | A distinct missing statement with established eligibility/ownership; account for occupied H2 PR #18378 and unmerged PR #110759 children |
| 04–05 Erdős743 | Current source pins and PR #112729 coverage; isolate a genuinely missing cross-round obligation using checked helpers |
| 06–07 Erdős1162 | Exact structural-generation statement and primary-source/Lean map; reconcile existing contribution #85229 before a bridge proof |
| 08–09 Erdős1160 | Current conditional-helper verification and pinned October 2026 enumeration source; identify the uniform-bound transfer |
| 10–13 Erdős101 | Pin missing equal/different-witness encodings; aggregate only after both are checked. The resulting O(n³) estimate still needs a Euclidean improvement |
| 14–17 Erdős396 | Pin cutoff/ranges, carry-cardinality and valuation statements; a global constructive witness remains missing. Do not rerun the exhausted endpoint scan |
| 18–19 A215041/A086811 | Current owner handoff and exact source/target pins; inspect PR #110615 coverage. A recorded lease time alone does not authorize takeover |
| 20–21 Erdős827 | Exact corrected-count/review hashes and all geometric cases; include shared-edge collisions and preserve the correction's authorship |
| 22 A117547 | A new CI/merge observation or concrete child-binding evidence; record existing closure/submission separately |
| A398769 descendant | Prerequisite merge/change, then prior-proof/claim/ownership checks; no development while blocked |
| Gleason–Yamabe | A bounded eligibility and substantial-prerequisite feasibility assessment; no current development assignment |

Read fresh owner STATE and authoritative CONTROL only when dispatch becomes
concrete; preserve the normal lease and fencing protocol. Neither this document
nor the advisory queue grants a claim. Keep every helper/research outcome scoped,
and do not reopen unchanged work merely because an hourly timer fired.
