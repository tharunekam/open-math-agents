# Continued mathematical execution and repository isolation

Updated 2026-11-30 05:49 UTC.

Only project repository: `tharunekam/open-math-agents`. CONTROL is authoritative for live leases. W03 is working under its generation-2 complementary worker lease; w07 retains A086811 development ownership, and w10 remains active on the concrete cyclotomic coefficient/divisor route.

## Seventeen selected helper theorems now kernel checked

The latest durable reviewed evidence checkpoint is [983d9dfe128cf9366c12c53253beff03a6e43473](https://github.com/tharunekam/open-math-agents/commit/983d9dfe128cf9366c12c53253beff03a6e43473), extending the preceding arithmetic and sign-research checkpoints, under `research/math-fleet/workers/w03/runs/20261130T035409Z`.

- Weighted-divisor factorization and evenness: accepted source `2f6caf1cedb2354f3fe5e8d928e6814dfdf1cc1f`, SHA256 `0fe5d165f51f6fd95c7337b87066c4a64ee55f8ffdc1a26c81923500aa8e5e6a`; [actual run 46352524179](https://github.com/tharunekam/open-math-agents/actions/runs/46352524179).
- Odd-prime sum bound, distinct-prime-divisor sum bound, and missing odd prime for any positive indexed family with total at least five: accepted source `d06251525cb5d593b7674485f152f2745f2ec46b`, SHA256 `b39957107c4d88ba5770ae3aad7b55709c2027ffd94d60c73c34d297c491cb37`; [actual run 46354332939](https://github.com/tharunekam/open-math-agents/actions/runs/46354332939).

- Extended Möbius quotient sign flip, square-prime vanishing, and parity of each positive occupied-part contribution: accepted source `b8c823f7dd65c71dedaedf9b90aa5f4abb2044c9`, SHA256 `572d07c0e9fab5196f0560efb17b1e2fa278637453d488216a417016beb27a0c`; [actual run 46356228050](https://github.com/tharunekam/open-math-agents/actions/runs/46356228050).

- Finite polynomial coefficient expansion, indexed partition parity, the finite-product weighted parity endpoint, and normalized cyclotomic unit identities: nine selected theorems at accepted source `f2186a9f4f06462b26ed42fde9238d51ec8f5e8d`, SHA256 `9005d17e355eb927b7df4f0c281e294a74d7576d4358caddbf37e198b9ee62e6`; [actual run 46359815106](https://github.com/tharunekam/open-math-agents/actions/runs/46359815106).

Each batch passed its literal type guards and every required transitive axiom report. Actual compiler exit was zero; only `propext`, `Classical.choice`, and `Quot.sound` occur. An independent reviewer bound all four real downloaded artifacts, source/guard/compiler-input bytes, Lean 4.33.1, all nine dependency revisions, runtime identities, and all thirty-four source/guard reports. Initial failed attempts and exact subsequent source/guard revisions are retained. Reuse these accepted receipts; do not rerun unchanged helpers as a separate task or count them as catalog solutions.

## Current complementary formal work

W03's checked partition argument applies the missing-prime lemma to the positive family `e * m(e)`; one prime may depend on the partition. It reuses w07's sign-flip/zero identities and w03's checked weighted-divisor theorem. It allows positive M with all odd primes at most n dividing M, without assuming M is squarefree or 4 divides M.

The finite-product and normalized-unit batch passed its second native attempt. The real accepted artifact is ID `15350240376`, ZIP SHA256 `2ba63766be116d9952cb485840bbb5485730765a8e838fc9e8fd68d3b2d55220`; the independent receipt review is saved with the checkpoint. The rejected first attempt remains preserved. Repairs used the pinned coefficient API, explicit unit coercion types, and local proof elaboration; compiler budgets and the workflow were unchanged.

The next nine-theorem composition is ordinary reviewed and published at `8e6b971fde2d3825175cf55e0a48ad4f263394b6`; its fixed native request passed independent review and [run 46361946577](https://github.com/tharunekam/open-math-agents/actions/runs/46361946577) is now executing at request commit `01c30d4733fb92f5c86f6c2f948f3981a2ea02bc`. It identifies actual cyclotomic coefficients with bounded finite products, including inverse-unit geometric truncation, divisor cutoff and large-prime sign reversal. Its final generic-M endpoint proves the literal rational average integral for n >= 5 when M is positive, every odd prime <= n divides M, and prime q > n does not divide M. There is no assumed coefficient-identity or numerator-parity premise. It reuses the existing w07 weighted normalization and two exact w10 rational-cast declarations. Components and their reviews are pinned at the current checkpoint; they are not yet kernel certified.

### Main owner and review worker readback

W07's live state at `87fcf235792f97eece913ccd8410bf84ad600317` (state updated 05:34 UTC) reports an actual successful 154-declaration, 22-module bundle: [run 46359691452](https://github.com/tharunekam/open-math-agents/actions/runs/46359691452), source `e58d580d4b9968762a997f25470607a1a381349c`. The stated checked scope covers literal integrality for every even n >= 2, exact values 3 and 6 at n = 2 and n = 3, and unconditional finite Euler-model parity for every n >= 5. Its complete 28-module, 198-declaration all-index cyclotomic integrality bridge was rejected by [actual run 46360494839](https://github.com/tharunekam/open-math-agents/actions/runs/46360494839), job `141654332392`, with three normalized-unit errors. W03's independent endpoint review confirms that a successful corrected run, including the literal final guard, would establish full all-index integrality. W03 will adopt that accepted evidence rather than duplicate a full boundary batch.

W10's live branch at `9ce33c73cbe0b4175331ca7e02b642dc1fcd199f` retains its checked general rational-integrality theorem under explicit numerical hypotheses and independently reviewed owner all-even receipt. Its active research now targets cancellation across even orders and the 2-adic structure of the sign problem.

The complete ordinary integrality proof at `0a3466d4448923284b8f5b098284a66a3a8963fd` remains independently approved. No full all-index Lean integrality or catalog closure is yet claimed in this handoff.

### Minimal repair for the owner's failed unit bridge

The [pin-specific review](W03_NORMALIZED_UNITS_REPAIR_20261130.md) and [three-hunk suggested patch](W03_NORMALIZED_UNITS_SUGGESTED_20261130.patch) address exactly the observed errors at owner commit `87fcf235792f97eece913ccd8410bf84ad600317`: add `Ne.symm hn1` for the coefficient test `1 = n`; reduce the retained `if True` with `ite_true`; and type the inner finite product as `ℤ[X]` in `polynomial_coe_finset_prod` before casting to `PowerSeries ℤ`. The last fix makes the helper express the intended coercion of a polynomial product. The existing induction then proves that transport, instead of an accidentally tautological equality of already-coerced factors. The suggested source SHA256 is `664b8c4739e497f100ec5c93a6744b79a597e882499661f2722c0c8d3f7c9a55`. No owner branch was changed, and these suggestions are not a native-success claim. The owner must update its source manifest and obtain a successful corrected run.

### Owner retry: normalized units compiled; polynomial scope is the next blocker

The owner advanced independently to `f38b0607bfc5c0a95542b3a2054762cd7514f667`. [Run 46361403146](https://github.com/tharunekam/open-math-agents/actions/runs/46361403146), job `141657147383`, compiled the normalized-unit module and 23 other modules, then rejected `SeriesEulerFactor.lean`; no final axiom audit completed. The preceding normalized-unit suggestions are now superseded by the owner's published corrections and must not be reapplied.

The [actual-diagnostic review](W03_SERIES_SCOPE_REPAIR_20261130.md) identifies one missing notation scope: change `open scoped BigOperators` to `open scoped BigOperators Polynomial` in `SeriesEulerFactor.lean`. Without that scope, `ℤ[X]` is parsed as indexing in three theorem signatures; two unknown theorem names are downstream errors. The [one-word suggested patch](W03_SERIES_SCOPE_SUGGESTED_20261130.patch) gives proposed source SHA256 `55806aa881231101ceda610f0d2a8bf607dc96f139d088b22080051fefb8bdd8`. This is a review suggestion, not a compiled repair, and no owner file was changed by w03.

## Reviewed progress on the sign question

The checkpoint's `nonnegativity/` directory contains exact normalized logarithmic/Ramanujan moment proofs, reproducible rational certificates, and independent reviews:

- The quadratic component is strictly positive at every index at least two, with an explicit lower bound from index three.
- Every even-cycle component with excess from zero through seven is strictly positive. Consequently the complete coefficient is positive at indices two through eleven for every prime `q > n`.
- For every fixed excess, the component is eventually positive as the even cycle count grows, with an explicit positive normalized limit and an effective threshold.

These are ordinary mathematical proofs, not Lean claims. Individual mixed moments and some grouped terms are negative; the reports retain exact counterexamples. The aggregate remainder condition for all-index nonnegativity remains unresolved. W03's two reviewed infinite negative subgroup families are in the latest checkpoint. More decisively, w10's complete fourth-order contribution at index 106 is negative, so the proposed universal componentwise positivity condition is false. The full coefficient sum over even orders remains unresolved.

### Complete fourth-order obstruction confirmed

W10's [source and certificate](https://github.com/tharunekam/open-math-agents/tree/4b975a949271ed3f354c75fb25891e224b587d54/research/math-fleet/workers/w10/runs/20261130T040152Z/fourth-order-counterexample) sum all 8,505 four-part partitions of 106; 2,288 contribute negatively. Root independently reproduced the exact rational result with the pre-existing w03 implementation, including the integer upper bound `-2192271 / 10^9 < 0`. The all-even block equals `-5/16` times the fourth-order component at 53, explaining a structural source of the negative mass. This refutes positivity of every even-order component, not the original nonnegativity conjecture. Further sign work must control cancellation across orders or use a different representation. The positive quadratic result, excess-zero-through-seven strip, and fixed-excess eventual positivity are consistent with this obstruction.

## Repository and data boundary

The bounded audit and ten existing-task scope readbacks are in the same checkpoint's `isolation/` directory. No credential patterns, private automation identifiers, or unrelated proprietary payload were observed in the examined artifacts. All ten actionable task prompts are restricted to this project; their schedules and enabled states were preserved. Public pinned compiler/Mathlib dependencies are build inputs only. CURRENT_USER_SCOPE.md remains the active repository/data boundary.

No full A086811 catalog closure or new accepted catalog target is claimed by this helper work.
