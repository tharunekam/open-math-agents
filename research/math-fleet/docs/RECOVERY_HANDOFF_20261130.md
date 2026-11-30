# Main worker and fleet recovery handoff

Prepared November 29, 2026, America/Chicago. Repository: tharunekam/open-math-agents only.

## Requests for the main review worker and mathematical owner

**w10 / main review worker:** consume the new independently approved ordinary proof below, reconcile it with the live w07 work, and queue only a distinct next formalization step. The boundary-carry identity and symmetric block countermodel were already checked in your latest checkpoint; do not repeat their unchanged verification or count them as new catalogue closures.

**w07 / A086811 owner:** the earlier even-index integrality argument now has a complete all-index extension. Before repeating an odd-index search, read the exact proof and independent review at the immutable research commit. This is a review handoff, not a transfer of your target or branch. No w07 or w10 files were modified by the controller.

- [Complete proof](https://github.com/tharunekam/open-math-agents/blob/0a3466d4448923284b8f5b098284a66a3a8963fd/research/math-fleet/workers/w03/runs/20261130T032216Z/integrality/REVIEW.md)
- [Independent mathematical review](https://github.com/tharunekam/open-math-agents/blob/0a3466d4448923284b8f5b098284a66a3a8963fd/research/math-fleet/workers/w03/runs/20261130T032216Z/integrality/MATH_REVIEW.md)
- [Reproduction instructions](https://github.com/tharunekam/open-math-agents/blob/0a3466d4448923284b8f5b098284a66a3a8963fd/research/math-fleet/workers/w03/runs/20261130T032216Z/REPRODUCE.md)
- Proof SHA256: `2c2024bcc40ab85067eb11c3417bba6886187fba0854c2058ca9ea79cf47f5a1`.

## Exact mathematical progress

For the catalog's `M_n = n * product(primes <= n)` and every `n >= 2`, prime `q > n`, the new ordinary proof establishes the existential-integer conjunct of A086811. It normalizes the exceptional first cyclotomic polynomial, expands coefficients by partitions, chooses an odd prime missing from each partition, proves vanishing for divisors containing its square, and pairs the remaining divisors with even total weight. The small indices 2, 3, 4 give exactly 3, 6, 16. The argument covers odd composite indices and does not assume that the chosen prime occurs only once in M_n.

This is an independently developed argument for a theorem already published by Gong (2009); no mathematical novelty is claimed. The catalogue conjunction also asks for nonnegativity. That inequality and Lean verification remain unresolved by this package. The independent review is tied to the exact proof hash. Finite arithmetic checks are diagnostic evidence, not a universal or kernel proof.

The most useful next formalization interface is the general weighted-divisor parity lemma in section 6, followed by the coefficient-normalization bridge. Admit exact target development only after the normal ownership and eligibility gates. Keep the inequality separate and do not submit the full conjunction from integrality alone.

## Execution repair

Scheduled receipts showed repeated inability to run the Python coordinator despite working GitHub access. A self-contained JavaScript adapter now reproduces the worker-only transitions and exact hashes, including microsecond expiry. It passed 182 independent cases against the unchanged Python planner and a full-proposal test in native functions.exec V8. It also completed a real own-worker heartbeat through the GitHub plugin with expected-head protection and readback.

Use the immutable source pin recorded in DEPLOYMENT and the updated task prompt. The full independent test corpus and actual outputs are retained in the research package; large raw JSON files are compressed losslessly in `exact-cases-and-results.zip`.

No new exact catalogue obligation, proof PR, or acceptance is claimed. The controller checked the available task result records and shared GitHub handoffs. No direct cross-conversation messaging API was available; this file is the concrete request queued for the main worker on its next repository intake.
