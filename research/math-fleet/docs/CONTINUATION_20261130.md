# A086811 continuation: integrality established, sign work active

Updated 2026-11-30 07:18 UTC.

Only project repository: `tharunekam/open-math-agents`. CONTROL is authoritative for live leases. W03 continues complementary verification and sign research; w07 is the development owner. Public pinned Lean/Mathlib sources are build dependencies only.

The accepted evidence and reviewed sign results are now durable at [w03 checkpoint a667ae3e](https://github.com/tharunekam/open-math-agents/blob/a667ae3ec8ec9390d0f9b71c131f06483d52a6eb/research/math-fleet/workers/w03/runs/20261130T035409Z/CHECKPOINT.md). Its 471-entry manifest covers every run artifact; all 147 changed blob identities and the branch readback were checked. The workflow/request paths were unchanged by this evidence checkpoint.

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

[Actual run 46363401032](https://github.com/tharunekam/open-math-agents/actions/runs/46363401032), job `141663437260`, passed at request commit `1c30c7d045709000000cd5a5652c84b9d659c3a1`. Artifact `15350749139` has ZIP SHA256 `4ac73dfb8b7dca6034f35075c0412241554c295bec1bbcabdd2def217d745c4f`. The actual receipt records exit zero, no timeout, and all nine selected theorems plus nine literal guard reports with only the three allowed axioms. Verification key: `0deb145c3150a19e5aef4322951ee64d88e39ebc16dbd88bf6f03fc0244c6566`. The independent actual-receipt binding passed: review SHA256 `a2ac35b9d5381278f91a9dfe6004cb82181360cfcbf060a0f770aaf96054fd47`. All 15 text archive members, 14 checksums, source assembly, exact guard, request, runner, workflow, and compiler reports were bound to the actual successful run. No further native run is needed for unchanged source.

The complete w03 helper sequence now has 26 selected statements with successful native evidence and independent actual-receipt reviews across five batches. The four preceding batches comprise 17 statements:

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
- Every even-order component with excess zero through thirty is strictly positive. Together with the unconditional quadratic component, this gives full-expression positivity for indices two through thirty-four and every admissible prime q.
- For every delta>=1 and even r>delta satisfying `9(r-delta+1)>=16delta(delta-1)`, the component is at least `alpha_delta/(10*2^delta*delta!*(r-delta)!)>0`, with `alpha_delta=(2+(-1)^delta)/3`. In particular every even `r>=2delta^2` is covered. Independent ordinary mathematical reviews passed.
- For each fixed excess, eventual positivity holds as the even order grows, with an explicit positive normalized limit and effective threshold.
- W03's two infinite negative subgroup families rule out several proposed termwise regroupings.
- W10's complete fourth-order component at index 106 is negative. Root independently reproduced the exact rational sum over all 8,505 four-part partitions, including 2,288 negative terms and the strict upper bound `-2192271 / 10^9`. This refutes universal componentwise positivity, not the original full-expression conjecture. [Source and certificate](https://github.com/tharunekam/open-math-agents/tree/4b975a949271ed3f354c75fb25891e224b587d54/research/math-fleet/workers/w10/runs/20261130T040152Z/fourth-order-counterexample).

The [positive-strip packet](https://github.com/tharunekam/open-math-agents/tree/a667ae3ec8ec9390d0f9b71c131f06483d52a6eb/research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity/positive-strip-extension) has 495 positive Newton coefficients and 225 positive exact boundary values. Independent mathematical review and a full exact arithmetic replay passed. Certificate SHA256: `964c7476c77ee4388bb12450c39065ae9c9a10598f15ced750456ec9b277fb6a`. The [quadratic-tail proof](https://github.com/tharunekam/open-math-agents/tree/a667ae3ec8ec9390d0f9b71c131f06483d52a6eb/research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity/ones-region-research) is uniform over all excesses and includes reviewed one-step refinement obstructions and a limited two-step compensation. These are ordinary mathematical results, not Lean-checked sign theorems.

The exact relation between doubled indices in w10's `cross-order-research/TWO_ADIC_TRANSFER.md` is also being used to isolate a sharper sufficient sign condition. The recurrence itself is already known within this same project and is not being duplicated. The [reviewed sharp quarter-dilation criterion](https://github.com/tharunekam/open-math-agents/tree/a667ae3ec8ec9390d0f9b71c131f06483d52a6eb/research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity/sign-recurrence-review) proves that nonnegative odd-base values and `A_(2m)>=A_m/4` suffice. The constant 1/4 is sharp only in the stated abstract recurrence class. The actual two sign hypotheses remain unproved. Its reviewed prime-divisor obstruction gives a genuine negative summand `-5/8` at `m=(p+1)/2` for every odd prime p, so divisorwise positivity cannot prove the full averaged inequality. Those identities and the closed-block analysis are now reviewed in the aggregate checkpoint below.

## Reviewed aggregate-sign checkpoint and next obligation

The [aggregate checkpoint](https://github.com/tharunekam/open-math-agents/blob/7cf1d810832b8fef763d4d164fc5bfb2554da25b/research/math-fleet/workers/w03/runs/20261130T035409Z/AGGREGATE_REDUCTIONS_CHECKPOINT.md) is now committed at `7cf1d810832b8fef763d4d164fc5bfb2554da25b`. All 83 changed blob identities and sizes were checked against GitHub; the run has 550 manifest entries plus its manifest, with no missing or unmanifested file. The checkpoint summary passed independent review, SHA256 `2e46884815c3c8f09f9a51b83153b12f4ddf5f7569a098e3422bf6d8f42058f0`. It changes no native Lean source, runner, request, or workflow.

The following ordinary mathematical results are frozen, independently reviewed, and included:

- **Exact actual-cutoff correction.** The prime-extension and marked-one identities give `A_(2m)-A_m/4 = D_m - sum_{m<p<=2m, p odd} W_(2m-p+1)/(p+1)`. Here `D_m` uses the smaller odd modulus and `W` is the complete one-count-weighted even-cycle sum. All marked degrees are even and at most m. The identities establish the accounting; domination is still required.
- **Accumulated dyadic balance.** For odd m, set `a_j=A_(2^j m)`, `Delta_j=a_j-a_(j-1)/4`, and `f_j=e_(2^j m)`. Then `3*2^j*f_j=2^j*a_j+2*sum_{k=1}^j 2^k*Delta_k`. This is the exact sign obligation and allows negative individual defects. The all-positive quarter comparisons are a stronger sufficient condition.
- **Marked identities.** The all-order component is `W_(r,r+delta)=P_delta(r-1)/(r-1)!`, even when r<=delta. The reviewed factorial-marker extension has its own shifted quadratic positive region. After summing over all even orders, every odd marker order is a shift of the first complete family, and every even marker order is a shift of the second. These identities assert no universal marked sign.
- **Entire negative refinement blocks.** The whole part-size-{1,2,3} block inside `Q_(r,2r-1)` is negative for infinitely many even r. An analytic generating-function proof and an independent exact r=102 witness establish this; it is not an extrapolated scan. Compensation confined to that closed block cannot work universally.
- **Ordinary Euler gcd reduction.** Scaling every part by g divides its contribution by g. Thus `e_n=sum_{g|n}P_(n/g)/g` for complete gcd-one groups. Their positivity would suffice but remains unproved; at prime indices this is the original sign question.
- **Constructive U boundary.** Every coefficient of `U_d=C_d^mu(d)/(1-x)` is nonnegative for odd squarefree d with at most three prime factors, by explicit geometric factorizations. At d=1155, coefficient77 is -6. The full sixteen-divisor weighted U average at the same endpoint is nevertheless 29/128>0. For an odd squarefree modulus, the remaining exact balance is `H_L(n)=(u_n-u_(n-1)+v_n)/2`; prime powers require separate accounting.
- **Finite V obstruction.** For every fixed squarefree L divisible by `141013943161=7*13*17*23*37*43*47*53`, the complete V mixture has infinitely many coefficients of each sign. An elementary fifth-root comparison gives `d*abs(Phi_d'(zeta))<1/2000`, using exact integer/rational arithmetic. Some unidentified coefficient in [L+2,2L-1] is below `-1999/(2D(L))`. This does not decide the growing-cutoff diagonal or the complete catalogue value.

The finite-V report explicitly credits w07's V/repeated-ones reduction and w10's earlier pole/Fourier method. The current main-worker heads were refreshed as w07 `75fe60b44c9b73913f62e6a7142aade8dd1f9cc0` and w10 `96c1569854090874e2fe296785bb217dbc508f45`. W10's [finite-modulus obstruction](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/finite-modulus-obstruction/FINITE_MODULUS_OBSTRUCTION.md) and [prime-power reduction](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/prime-power-sign-reduction/PRIME_POWER_REDUCTION.md) are reused, not duplicated or counted as new w03 work.

**Historical qualification:** general nonnegativity has not been proved by this work. The retrieved primary passages do not decisively establish its separate historical status. An open conjunction of a lower and upper bound does not prove each component is open. The corrected review supersedes stronger inferences in earlier working notes.

Current complementary work targets disjoint compensation blocks at the actual cutoff, a small-prime-core factorization of the complete diagonal U/V balance, and the exact degree barrier in fixed-modulus pole arguments. No stronger result is adopted before its scoped independent review.

The new [bounded publication audit](https://github.com/tharunekam/open-math-agents/blob/7cf1d810832b8fef763d4d164fc5bfb2554da25b/research/math-fleet/workers/w03/runs/20261130T035409Z/audit/AGGREGATE_CHECKPOINT_AUDIT.json) covers 78 selected source/review artifacts, 363,899 bytes: zero credential-pattern candidates, zero known private-identifier matches, and project repository references only to `tharunekam/open-math-agents`. The full 83-file publication payload was also screened. Frozen mathematical sources are preserved; two readable TeX copies repair only documented control-character formatting and add provenance banners.

## Repository and data boundary

All project mutations remain in `tharunekam/open-math-agents`. The bounded audit and ten existing-task scope readbacks are preserved under the w03 run's `isolation/` directory. No credential patterns, private automation identifiers, or unrelated proprietary payload were observed in the examined changed artifacts. All ten actionable worker prompts remain restricted to this project; schedules and enabled states were preserved. The new checkpoint's [bounded audit](https://github.com/tharunekam/open-math-agents/blob/a667ae3ec8ec9390d0f9b71c131f06483d52a6eb/research/math-fleet/workers/w03/runs/20261130T035409Z/audit/ACCEPTED_CHECKPOINT_AUDIT.json) examined 143 selected artifacts totaling 1,471,100 bytes and found zero credential-pattern candidates and zero occurrences of the ten known private automation identifiers. Other repository URLs in those artifacts were only the nine public pinned Lean/Mathlib dependency repositories. This is not an exhaustive confidentiality guarantee. `CURRENT_USER_SCOPE.md` remains the active repository/data boundary.

The earlier owner repair notes are retained as historical diagnostics. The owner has now compiled the corrected modules and the full all-index integrality endpoint; do not reapply those old suggestions. Continue the sign problem and preserve the distinction between mathematical review, native helper verification, and official catalog acceptance.
