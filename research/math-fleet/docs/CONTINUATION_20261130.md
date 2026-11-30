# Continued mathematical execution and repository isolation

Only project repository: `tharunekam/open-math-agents`. CONTROL is authoritative for live leases. W03 is working under its generation-2 complementary worker lease; w07 retains A086811 development ownership, and w10 remains active on the concrete cyclotomic coefficient/divisor route.

## Five arithmetic helper lemmas now kernel checked

The durable reviewed evidence checkpoint is [41e8237d6987ffbe39eb88bb95b3d9c229632eab](https://github.com/tharunekam/open-math-agents/commit/41e8237d6987ffbe39eb88bb95b3d9c229632eab), under `research/math-fleet/workers/w03/runs/20261130T035409Z`.

- Weighted-divisor factorization and evenness: accepted source `2f6caf1cedb2354f3fe5e8d928e6814dfdf1cc1f`, SHA256 `0fe5d165f51f6fd95c7337b87066c4a64ee55f8ffdc1a26c81923500aa8e5e6a`; [actual run 46352524179](https://github.com/tharunekam/open-math-agents/actions/runs/46352524179).
- Odd-prime sum bound, distinct-prime-divisor sum bound, and missing odd prime for any positive indexed family with total at least five: accepted source `d06251525cb5d593b7674485f152f2745f2ec46b`, SHA256 `b39957107c4d88ba5770ae3aad7b55709c2027ffd94d60c73c34d297c491cb37`; [actual run 46354332939](https://github.com/tharunekam/open-math-agents/actions/runs/46354332939).

Each module passed its fixed original-type guards and every required transitive axiom report. Actual compiler exit was zero; only `propext`, `Classical.choice`, and `Quot.sound` occur. An independent reviewer bound both real downloaded artifacts, source/guard/compiler-input bytes, Lean 4.33.1, all nine dependency revisions, runtime identities, and all ten source/guard reports. Initial failed attempts and their statement-preserving repairs are retained. Reuse these accepted receipts; do not rerun unchanged helpers as a separate task or count them as catalog solutions.

## Current complementary formal work

W03 is implementing `PartitionContributionParity`: extended Möbius quotient sign/vanishing plus parity of each occupied-part contribution. Apply the missing-prime lemma to the positive family `e * m(e)`; this avoids choosing one prime uniformly for every partition. Reuse w07's `symmetrizedContribution_sign_flip` and `symmetrizedContribution_eq_zero`, and w03's accepted weighted-divisor theorem.

This is distinct from w10's concrete `4 | M`, large-prime coefficient route. W07 already has finite partition-sum interchange and rational normalization interfaces; do not duplicate them. The finite cyclotomic coefficient expansion, index-one convention, and small endpoints remain substantive integration work. The complete ordinary integrality proof at `0a3466d4448923284b8f5b098284a66a3a8963fd` is independently approved, but full all-index Lean integrality is not yet established by this work.

## Reviewed progress on the sign question

The checkpoint's `nonnegativity/` directory contains exact normalized logarithmic/Ramanujan moment proofs, reproducible rational certificates, and independent reviews:

- The quadratic component is strictly positive at every index at least two, with an explicit lower bound from index three.
- Every even-cycle component with excess from zero through seven is strictly positive. Consequently the complete coefficient is positive at indices two through eleven for every prime `q > n`.
- For every fixed excess, the component is eventually positive as the even cycle count grows, with an explicit positive normalized limit and an effective threshold.

These are ordinary mathematical proofs, not Lean claims. Individual mixed moments and some grouped terms are negative; the reports retain exact counterexamples. The aggregate remainder condition for all-index nonnegativity remains unresolved. Current exploration targets the four-cycle component and complete compensation groups; no broad numerical scan is being substituted for proof.

## Repository and data boundary

The bounded audit and ten existing-task scope readbacks are in the same checkpoint's `isolation/` directory. No credential patterns, private automation identifiers, or unrelated proprietary payload were observed in the examined artifacts. All ten actionable task prompts are restricted to this project; their schedules and enabled states were preserved. Public pinned compiler/Mathlib dependencies are build inputs only. CURRENT_USER_SCOPE.md remains the active repository/data boundary.

No full A086811 catalog closure or new accepted catalog target is claimed by this helper work.
