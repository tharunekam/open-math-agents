# Independent review: concrete H2 accounting

**PASS for ordinary mathematics, expanded guard semantics and exact source binding. Kernel status: UNCOMPILED.** The reviewer is independent of the author. No author files were changed, no compiler or test suite was invoked, and no remote action was performed.

The four source declarations bind to append `d97afabfdc71093e4f0d2e9ce3ce14c9545d00480923fda0b847b4862799a79a`, standalone `ae7bfc45247e097c480ac73293e7e05c93282a929805ef0f0163f3ee26ebfeaf`, guard `f67c177c73c8297f8cef88945f2b4652db15586f660bb464bf0fd4e6ac63e099`, and declaration map `22b010e5cfb0bbac0bdcfbf9eb270130c488e6503ed5382090e8ea4c86c381dc`.

## Mathematical and interface findings

- **Initial accounting:** every used set of the empty optional history is empty. Row and column loads and stage-zero credits are zero, so every potential summand is exactly one. This remains valid for zero scale and empty test space; no positive-scale or finite-token premise is silently needed.
- **Load recurrence:** the actual ValidHistory domain forces current-host tokens to be unassigned. The freshness premise separates old and chosen destinations within each guest. The concrete frozen row and column identities yield exactly the stated load increments, retaining the chronology and destination masks. No completed assignment or available pool is assumed.
- **Credit recurrence:** the finite prefix adds exactly the host of value t under the explicit condition t<n.
- **Uniform bounds:** natural weights are nonnegative. The row and column allowances are transported to the previously reviewed prefix bundles with explicit intersection and sum-membership reasoning. The row constant 8 is safely enlarged to 25; the column constant is 25. Eligibility and both destination conditions remain in the column allowance, and the result covers every stage, including stages beyond n.

The guards were compared formula by formula. Their let-bound U, Ch, L, a, C and increment values are explicit formulas rather than extra hypotheses. They expand the actual sum test type, all four ValidHistory conjuncts, the update function and initial exponential sum. Source and guard headers are intentionally different presentations; this review records semantic expansion, not a false claim of byte-identical headers.

## Source and verification boundary

All seven dependency identities and their order were checked independently. The standalone is their exact concatenation with the new append; only two specified leading duplicate imports are removed. The four source/guard name pairs and all verifier inputs are exact. The unchanged adapter's pure policy and assembly checks pass, yielding assembled SHA256 `4495dd97d679412f2c1d9c7afe91001e31e3eb9a5df6c50b9d5bd8608cbccc66` and eight expected reports.

The row-cardinality transports use finite-set extensionality; column transports split membership conditions explicitly. The load and literal-guard comparisons use the concrete Fin types, and assignment is rewritten through pointwise equality. No definite elaboration defect was found by inspection. Actual Lean is still required to validate the tactic scripts and the dependencies that have not yet passed as complete hosted modules.

Pool availability, finite mean and bounded increment statistics, the adaptive schedule and final H2 reconstruction remain separate obligations. This packet provides concrete accounting for those compositions and makes no full H2 or kernel acceptance claim.
