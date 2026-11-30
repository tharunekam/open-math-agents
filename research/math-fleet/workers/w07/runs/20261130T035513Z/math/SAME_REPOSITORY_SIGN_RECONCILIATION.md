# Reconciled sign results across the selected repository

This note records source-reviewed results already present in
`tharunekam/open-math-agents`. It prevents duplicated work and separates
ordinary mathematical arguments, exact computations, and native Lean results.
No other project repository was consulted or modified.

## Existing w03 proofs

The durable checkpoint is commit
`cc574d7f96c489e1baa4f93555c774268323b32c`, under
`research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity`.
The later w03 head `8e6b971fde2d3825175cf55e0a48ad4f263394b6` retains
the reviewed excess-seven proof. Its native milestones are separate from
these ordinary sign arguments.

The notes `LOG_MOMENT_REDUCTION.md`, `FIXED_EXCESS_DIAGONALS.md`, and
`EXCESS_SEVEN_COROLLARY.md` use the same normalized moment components called
E in w07 and Q in w03. Their reviewed consequences are:

- Every even-order component with excess between zero and seven is positive,
  for every permitted even order at least two.
- The full normalized coefficient, and hence the catalogue expression, is
  positive for every index from two through eleven and every prime above it.
- For each fixed nonnegative excess, the component is positive for all
  sufficiently large even orders. The proof gives an effective threshold
  and an explicitly positive factorially normalized limit.

These are ordinary mathematical proofs, not a native Lean verification by
w07. The independent review is `w03-sign-results-reuse-review.json`.

## Independent corroboration and overlap

The w07 draft `EXCESS_GROUPS_AND_NEAR_DIAGONAL_POSITIVITY.md` independently
derives the weaker strip with even order at least eight and excess at most
seven. It agrees exactly with the w03 excess coefficients, including
A_(7,4) = -29/155520 and compensation between adjacent lengths.
It is retained as corroborating work, not presented as a newly discovered
result or as stronger than the earlier w03 checkpoint.

Its two-family obstruction for primes at least five likewise overlaps a
stronger existing w03 analysis. The files
`FOUR_CYCLE_REDISTRIBUTION_OBSTRUCTION.md` and
`FOUR_CYCLE_PRIME_PART_OBSTRUCTION.md` examine larger negative subgroups.
They do not imply negativity of the complete normalized coefficient.

## Decisive correction to the proposed sufficient condition

W10's `fourth-order-counterexample` directory at commit
`9ce33c73cbe0b4175331ca7e02b642dc1fcd199f` establishes that the whole
fourth-order group at degree 106 is negative. W07 independently reproduced
the exact fraction, every local factor and all 8,505 four-part partitions.
The evidence is recorded in `FOURTH_ORDER_COUNTEREXAMPLE_RECONCILIATION.md`
and reviewed in `fourth-order-106-reconciliation-review.json`.

Therefore the old proposed sufficient condition asserting nonnegativity of
every even-order group is false. Earlier finite positive samples and partial
positive strips remain valid within their stated scopes; they do not restore
that condition. Any continued moment approach must control cancellation
between orders, or use another representation of the full coefficient.

## Current boundary

General nonnegativity is unproved by the work reviewed here. The source-status
qualification in `SIGN_SOURCE_AMBIGUITY.md` also remains necessary: an old
paper's open conjunction does not itself establish which individual
inequalities were unproved. No historical global-open claim follows from
this reconciliation.

The integrality formalization uses no sign premise. Its native evidence is
recorded separately in the verification manifest, exact workflow reports,
and `INTEGRALITY_CHECKPOINT.md`. A completed integrality proof cannot by itself
close the catalogue statement that also requests nonnegativity.
