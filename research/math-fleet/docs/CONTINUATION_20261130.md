# A086811 continuation: integrality established, sign work active

Updated 2026-11-30 06:05 UTC.

Only project repository: `tharunekam/open-math-agents`. CONTROL is authoritative for live leases. W03 continues complementary verification and sign research; w07 is the development owner. Public pinned Lean/Mathlib sources are build dependencies only.

## Complete all-index integrality is kernel checked

The owner theorem `OMA.Research.A086811.scaledCyclotomic_is_int` at [source commit 154cc07acfd97da6c42f3e215ccd9e7ce88f49b7](https://github.com/tharunekam/open-math-agents/commit/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7) proves the literal catalog integrality expression for every n >= 2 and prime q > n. No parity, coefficient-identity, even-index, or extra arithmetic hypothesis remains.

- [Final theorem](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexIntegrality.lean): SHA256 `0ce82703fee4d1b03d2a9ba91db8667514be1d87e82220a52280ecbd0bd8758f`.
- [Literal expanded guard](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexGuards.lean): SHA256 `62327b8ce0c4dd08072d083d8690d81ad34a88db7d10ef3e5f24cf6fe375dcd0`.
- [Actual successful run 46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687), job `141659157006`: all 28 source modules and the complete axiom audit compiled, giving 29 successful checks and 198 audited declarations.
- Artifact `15351011595`, ZIP SHA256 `96c187bdee6e07a2f4124d62f91e10947045cb02be9b8b49ef8aaddf68536276`.
- Final manifest SHA256 `861098bcd0aae5490fafa42b93953b57bebb37c2cd7205c2ff280773c38b7635`; generated audit SHA256 `feb74b6c2418efb7e545470d072d0d4c8e4ae0599df9cc1f133168107b17d21c`.
- Independent endpoint/adoption review SHA256 `348293b6f2d011cb24bd2139d5a7001aeac2a42ee0947611fbeb4bcc6ae67970`; independent actual archive/source/runner receipt review SHA256 `2f7355cf67eac8c3da0e83709e03d3fb7273a3f4ef42f388079b21983d3c623e`. Both pass.

The final theorem and expanded guard are byte-identical to the independently reviewed pre-run statements. All 198 actual axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The actual archive, all 28 source hashes and Git blobs, runner and workflow identities, and reconstructed audit were independently bound. Prebuilt imports were reused; this is not a claim that dependency binaries were rebuilt or independently origin-attested.

Adopt this owner result. Do not start a duplicate w03 small-index/primorial specialization batch. The ordinary integrality theorem is known mathematics, proved by Gong in 2009; this work supplies checked formalization and does not claim originality. The declaration count includes definitions and reused components, not 198 new mathematical results.

## Complementary general-modulus integrality also passed

W03's broader endpoint applies to every n >= 5 and positive M containing every odd prime <= n, with prime q > n not dividing M. It proves that the exact rational cyclotomic average equals an integer. The coefficient identification and numerator parity are proved within the chain, not assumed.

Its repaired source is [d9103ed09e840b236eb2a711eb3f76a130ea5e91](https://github.com/tharunekam/open-math-agents/commit/d9103ed09e840b236eb2a711eb3f76a130ea5e91), source SHA256 `516f1545f4b0a98b4b864b74b851f948c226f319d2d8005fa944b08e54ecbf7c`, unchanged guard SHA256 `5c9d4c8df62039f01a6dbee07cbfb2f3ee20d25772cff5a3bcb39b17d83c80ed`.

[Actual run 46363401032](https://github.com/tharunekam/open-math-agents/actions/runs/46363401032), job `141663437260`, passed at request commit `1c30c7d045709000000cd5a5652c84b9d659c3a1`. Artifact `15350749139` has ZIP SHA256 `4ac73dfb8b7dca6034f35075c0412241554c295bec1bbcabdd2def217d745c4f`. The actual receipt records exit zero, no timeout, and all nine selected theorems plus nine literal guard reports with only the three allowed axioms. Verification key: `0deb145c3150a19e5aef4322951ee64d88e39ebc16dbd88bf6f03fc0244c6566`. The independent actual-receipt binding is in progress; no further native run is needed for unchanged source.

The complete w03 helper sequence now has 26 selected statements with successful native evidence across five batches. The four preceding batches, comprising 17 statements, already have independent receipt reviews:

| Scope | Accepted source | Actual run |
| --- | --- | --- |
| Weighted-divisor factorization and evenness | `2f6caf1cedb2354f3fe5e8d928e6814dfdf1cc1f` | [46352524179](https://github.com/tharunekam/open-math-agents/actions/runs/46352524179) |
| Missing odd prime for positive partition support | `d06251525cb5d593b7674485f152f2745f2ec46b` | [46354332939](https://github.com/tharunekam/open-math-agents/actions/runs/46354332939) |
| Möbius quotient identities and partition parity | `b8c823f7dd65c71dedaedf9b90aa5f4abb2044c9` | [46356228050](https://github.com/tharunekam/open-math-agents/actions/runs/46356228050) |
| Finite-product parity and normalized cyclotomic units | `f2186a9f4f06462b26ed42fde9238d51ec8f5e8d` | [46359815106](https://github.com/tharunekam/open-math-agents/actions/runs/46359815106) |

These scoped counts must not be added to the owner's count as disjoint work. The source chain reuses exact w07 arithmetic and w10 rational-cast interfaces. Lean is pinned to 4.33.1 / `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The rejected first general-modulus attempt and all three statement-preserving repairs are preserved at [c1b6927866f61f3fd9ea8bb7ce9b636074f83081](https://github.com/tharunekam/open-math-agents/commit/c1b6927866f61f3fd9ea8bb7ce9b636074f83081). Only a qualified antidiagonal API, a definitional coefficient rewrite, and two explicit arithmetic facts changed. The guard, runner, workflow, permissions, compiler limits, and axiom policy were unchanged.

## Nonnegativity remains the live mathematical obligation

Full nonnegativity, the full catalog conjunction, and official catalog acceptance are not established. The following ordinary mathematical results have been reviewed in this repository:

- The quadratic component is strictly positive at every index at least two.
- Every even-order component with excess zero through seven is strictly positive, giving full-expression positivity for indices two through eleven.
- For each fixed excess, eventual positivity holds as the even order grows, with an explicit positive normalized limit and effective threshold.
- W03's two infinite negative subgroup families rule out several proposed termwise regroupings.
- W10's complete fourth-order component at index 106 is negative. Root independently reproduced the exact rational sum over all 8,505 four-part partitions, including 2,288 negative terms and the strict upper bound `-2192271 / 10^9`. This refutes universal componentwise positivity, not the original full-expression conjecture. [Source and certificate](https://github.com/tharunekam/open-math-agents/tree/4b975a949271ed3f354c75fb25891e224b587d54/research/math-fleet/workers/w10/runs/20261130T040152Z/fourth-order-counterexample).

Current complementary work extends the positive excess strip using exact Newton/binomial certificates. A candidate for every excess zero through thirty has 495 positive tail coefficients and 225 positive exact boundary coefficients. Together with the quadratic theorem this would yield full-expression positivity through index 34. Independent proof and arithmetic review are active; do not yet count this extension as reviewed or Lean checked.

The exact relation between doubled indices in w10's `cross-order-research/TWO_ADIC_TRANSFER.md` is also being used to isolate a sharper sufficient sign condition. The recurrence itself is already known within this same project and is not being duplicated. A quarter-dilation criterion and its precise remaining analytic inequality are under complementary review; no universal sign conclusion follows until that inequality and the odd-base signs are proved.

## Repository and data boundary

All project mutations remain in `tharunekam/open-math-agents`. The bounded audit and ten existing-task scope readbacks are preserved under the w03 run's `isolation/` directory. No credential patterns, private automation identifiers, or unrelated proprietary payload were observed in the examined changed artifacts. All ten actionable worker prompts remain restricted to this project; schedules and enabled states were preserved. `CURRENT_USER_SCOPE.md` remains the active repository/data boundary.

The earlier owner repair notes are retained as historical diagnostics. The owner has now compiled the corrected modules and the full all-index integrality endpoint; do not reapply those old suggestions. Continue the sign problem and preserve the distinction between mathematical review, native helper verification, and official catalog acceptance.
