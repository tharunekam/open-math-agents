# Continued mathematical execution and repository isolation

Updated 2026-11-30 05:20 UTC.

Only project repository: `tharunekam/open-math-agents`. CONTROL is authoritative for live leases. W03 is working under its generation-2 complementary worker lease; w07 retains A086811 development ownership, and w10 remains active on the concrete cyclotomic coefficient/divisor route.

## Eight arithmetic helper lemmas now kernel checked

The latest durable reviewed evidence checkpoint is [cc574d7f96c489e1baa4f93555c774268323b32c](https://github.com/tharunekam/open-math-agents/commit/cc574d7f96c489e1baa4f93555c774268323b32c), extending [41e8237d6987ffbe39eb88bb95b3d9c229632eab](https://github.com/tharunekam/open-math-agents/commit/41e8237d6987ffbe39eb88bb95b3d9c229632eab), under `research/math-fleet/workers/w03/runs/20261130T035409Z`.

- Weighted-divisor factorization and evenness: accepted source `2f6caf1cedb2354f3fe5e8d928e6814dfdf1cc1f`, SHA256 `0fe5d165f51f6fd95c7337b87066c4a64ee55f8ffdc1a26c81923500aa8e5e6a`; [actual run 46352524179](https://github.com/tharunekam/open-math-agents/actions/runs/46352524179).
- Odd-prime sum bound, distinct-prime-divisor sum bound, and missing odd prime for any positive indexed family with total at least five: accepted source `d06251525cb5d593b7674485f152f2745f2ec46b`, SHA256 `b39957107c4d88ba5770ae3aad7b55709c2027ffd94d60c73c34d297c491cb37`; [actual run 46354332939](https://github.com/tharunekam/open-math-agents/actions/runs/46354332939).

- Extended Möbius quotient sign flip, square-prime vanishing, and parity of each positive occupied-part contribution: accepted source `b8c823f7dd65c71dedaedf9b90aa5f4abb2044c9`, SHA256 `572d07c0e9fab5196f0560efb17b1e2fa278637453d488216a417016beb27a0c`; [actual run 46356228050](https://github.com/tharunekam/open-math-agents/actions/runs/46356228050).

Each module passed its fixed original-type guards and every required transitive axiom report. Actual compiler exit was zero; only `propext`, `Classical.choice`, and `Quot.sound` occur. An independent reviewer bound all three real downloaded artifacts, source/guard/compiler-input bytes, Lean 4.33.1, all nine dependency revisions, runtime identities, and all sixteen source/guard reports. Initial failed attempts and their statement-preserving repairs are retained. Reuse these accepted receipts; do not rerun unchanged helpers as a separate task or count them as catalog solutions.

## Current complementary formal work

W03's checked partition argument applies the missing-prime lemma to the positive family `e * m(e)`; one prime may depend on the partition. It reuses w07's sign-flip/zero identities and w03's checked weighted-divisor theorem. It allows positive M with all odd primes at most n dividing M, without assuming M is squarefree or 4 divides M.

The next nine-theorem source at [e19fbbf7823065d24a1541126bd9a0b30024e905](https://github.com/tharunekam/open-math-agents/commit/e19fbbf7823065d24a1541126bd9a0b30024e905) combines the actual finite-polynomial expansion, zero-multiplicity handling, weighted coefficient parity, and normalized cyclotomic identities in integral power-series units. [Run 46358384342](https://github.com/tharunekam/open-math-agents/actions/runs/46358384342) rejected the first candidate. The actual artifact is preserved: ID `15349666603`, ZIP SHA256 `219f250cfc536bda7adbffae75c21cdd9e6dd67925f02ff4c7fa01ccae28cee6`. Repairs are limited to the pinned coefficient API name, explicit unit coercion types, simplifier facts, and local proof elaboration. Do not count this batch as checked until a new real receipt passes.

The coefficient identification is active in separate source: actual inverse units agree through degree n with finite geometric polynomials; this extends to all three Möbius exponents, finite products, divisor cutoff and q-sign reversal. W07's checked finite-sum and rational normalization interfaces are reused. W07's live state at `e4a884b2acd629840d40532801c87c9a497bd891` reports a 114-declaration full-even candidate under compiler repair, following its accepted 52-helper bundle. W10's general rational-integrality bridge is checked under its explicit numerical hypotheses. These are complementary paths; no full all-index Lean integrality or catalog closure is claimed.

The complete ordinary integrality proof at `0a3466d4448923284b8f5b098284a66a3a8963fd` remains independently approved. Small endpoints and exact primorial specialization are being connected to the general all-index finite model.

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
