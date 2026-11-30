# W02: exact obligation, local matching result, and remaining work

## Exact assigned catalog statement

`Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2`

The declaration is `OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1.H2`. Its source is unchanged at upstream main `cbaf9034fb0e7fbd8e79b19207cb29dce4155339`: [exact reduction](https://github.com/lefttosolve2/open-math-agents/blob/cbaf9034fb0e7fbd8e79b19207cb29dce4155339/reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean), Git blob `66668b714da69477fcc672afcba8906d04f32be6`. It imports `OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2`.

For every real `0 < μ ≤ 1`, choose `q > 0`; for every `0 < p < q`, choose `d > 0`; then for all sufficiently large `n`, arbitrary guest cores, host maps, outgoing host sets, and guest destination lists satisfying the nine displayed estimates must admit guestwise embeddings. Every destination must lie in the appropriate outgoing host set and guest list. Equal host and destination pairs must imply equal guests. The embedding type separately requires distinct destinations within each guest, including leaves attached at different host vertices.

Full completion requires that exact statement with its original quantifier order, definitions and hypotheses, pinned Lean checking, a root-qualified original-statement guard, allowed-axiom audit, independent review of identical bytes, the current unmodified official checker, and a fresh complete eligibility/publication audit. A helper theorem is not completion of this catalog obligation.

## Availability and ownership

The exact ID hashes to w02. This continuation acquired worker generation 3 and target generation 2 through the unmodified coordinator, branch-head compare-and-swap, and readback. Its purpose is complementary helper development and tracking; no competing exact-proof submission or external claim was made.

[PR #112729](https://github.com/lefttosolve2/open-math-agents/pull/112729) is still open and unmerged at `f61f3dec97c2307f0ec233eb6776d079c390b475`. Its only changed file is the exact H2 proof file. The exact-head status and workflow-run lists have zero entries; that is not a passing or failing CI verdict. See `pr112729-refresh.json`. Do not duplicate or modify that contributor's submission.

Six more w02 candidates were checked against live sources. Five already have proof files; the sixth, `Erdos697.erdos_697.variants.delta_lt`, has two open exact-file proof PRs and an inherited source-definition concern. The earlier exclusions remain in the preceding run. No newly eligible target is certified by these bounded audits; active-claim lookup failures remain unknown rather than evidence of availability. See `review/continuation-candidates.json` and `.md`.

## Completed local mathematical argument

The previous run established the complete arbitrary-subset Hall condition for an indexed-edge factor gadget and extracted a capacity-one factor. It also checked a separate real cut-arithmetic lemma. Reuse those exact artifacts from [commit c9a5bb9](https://github.com/tharunekam/open-math-agents/commit/c9a5bb9bdf502734b4fd3c946533999497e6a5da); their proof bytes were not changed.

This continuation adds the full finite regular-relation decomposition. Equal positive row and column degrees imply Hall by double counting. A perfect matching is removed using a row erasure and an inverse-equivalence column erasure. Induction yields `k` legal indexed perfect matchings with no endpoint pair reused between matching indices, and the coverage theorem accounts for every edge of the regular relation. The indexed result includes degree zero and empty sides.

For positive `k` and nonempty left side, those indexed matchings form a finite set of exactly `k` distinct equivalences. Each endpoint pair occurs in at most one member, so its frequency under uniform selection from the whole pool is at most `1/k`. Nonemptiness is necessary: on two empty sides the indexed family can contain repeated copies of the unique empty equivalence.

The new bridge combines factor extraction and matching-pool construction. For finite `X`, `Y`, `E`, endpoint maps `left` and `right`, balance, `Nonempty X`, `k > 0`, injectivity of `e ↦ (left e, right e)`, and every cut inequality

`k * |S| ≤ k * |V| + |{e : left e ∈ S ∧ right e ∉ V}|`,

it constructs a nonempty pool `P : Finset (X ≃ Y)` of cardinality `k`, with an original edge-index witness for every selected endpoint pair, pair multiplicity at most one across the pool, and frequency at most `1/k`. Endpoint-pair injectivity is used in both cardinality conversions from selected edge indices to simple relation neighborhoods. Thus parallel edge indices cannot inflate a simple relation's degree.

The complete composed artifact is `verification/FactorRelationBridgeCheck.lean`; its root-qualified audit is `verification/FactorRelationBridgeAudit.lean`. `VERIFICATION.json` and the independent review reports give exact hashes, actual commands, exits, pins, and limitations. These are research helper artifacts, including diagnostic `#print axioms` commands. No official proof-file checker or exact catalog submission is claimed.

## What remains before H2

The new bridge still assumes all cut inequalities. The earlier arithmetic lemma assumes its counting bounds; neither artifact derives those bounds from H2's nine estimates. A faithful local graph uses actual omitted-leaf tokens at each host as its left vertices, not only guest names, and the host's outgoing vertices as the right side. Token/destination pairs and original host/destination edges have different roles. A chosen local matching uses every destination at most once; different alternative matchings in its pool may use the same host/destination edge because only one alternative is chosen.

The uniform-pool estimate does not automatically hold after arbitrary reweighting, restricting to a surviving subpool, or conditioning on previous rounds. Completing H2 requires a sequential construction whose surviving local graphs retain the necessary degree/codegree/cut control, positive integral factor degree, and suitable conditional marginal bounds. It must then prove guestwise destination injectivity across hosts, all membership conditions, and host/destination uniqueness, with valid choices of constants in the original quantifier order. `INTEGRATION_MAP.md` records the concrete source-to-graph mapping and unresolved statements.

Primary mathematical source: Allen, Böttcher, Clemens and Taraz, [Perfectly packing graphs with bounded degeneracy and many leaves, arXiv:1906.11558v1](https://arxiv.org/html/1906.11558v1), Lemma 20, Algorithm 3, Claims 22–24 and the final algorithmic discussion. This is formalization of known local matching mathematics, not a new tree-packing theorem.

## Restart and publication conditions

Refresh PR112729 before further work. If it merges, record exact-target closure and avoid duplicate publication. If it is rejected or withdrawn while H2 remains open, repeat exact-file, solved/reduction-closure, active-claim and AGY checks before new exact-proof development. Otherwise continue only complementary useful work or a different substantive w02 catalog obligation that passes a complete fresh eligibility audit. Preserve excluded targets and failed approaches instead of rescanning them as new work.

The next local mathematical task is to derive the necessary all-cut bounds for the correctly indexed leaf-token graph, including its history-dependent surviving edges, from explicit H2 estimates. The integration map separates deterministic counting identities from the missing probabilistic scheduling argument. Do not start a competing complete H2 proof while its exact-file PR remains live.

## Hourly continuation and runtime

The user explicitly requested hourly continuation. The existing `Math 02 Graphs` automation was updated and read back as enabled at hourly minute 47 in `America/Chicago`; no duplicate task was created. The prompt requires resuming the live checkpoint, honoring overlapping-run leases, completing useful work, committing evidence, distinguishing submitted/verified/accepted, and notifying each accepted result once before selecting the next eligible target. See `HOURLY_TASK.json` and `HOURLY_PROMPT.txt`. No requested model selection was verified.

The existing pinned Lean 4.33.1 / Mathlib runtime was reused with the common lock. The only new cache preparation was for the official `DoubleCounting` module. The complete Mathlib aggregate and formal-conjectures checkout remain absent; these successful narrow-import checks do not imply a complete official-checker environment. The previous disk-capacity precautions and static-linking limitation remain documented in the prior run.
