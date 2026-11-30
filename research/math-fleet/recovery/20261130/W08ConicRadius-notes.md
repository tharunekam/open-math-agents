# Normalized rectangular-hyperbola radius algebra

## Status and exact scope

`W08ConicRadius.lean` is **kernel checked in actual hosted pass 17, with all twenty required reports accepted**. This includes the fifteen mathematical declarations and five expanded statement guards. The exact acceptance evidence is recorded below. Independent symbolic expansion also confirmed the six rational identities used below; those calculations are separate from the actual Lean evidence.

The module concerns the explicit Euclidean points

\[
P_\kappa(t)=(t,\kappa/t),\qquad \kappa\ne0.
\]

It does not prove that the original configuration lies on a common conic, normalize an arbitrary conic, derive a same-sign subset, prove the nineteen-point counting saturation argument, or close the original catalogue problem. Every use of division carries the required nonzero hypotheses. The uniqueness and original-predicate identification statements additionally require all three parameters to be distinct.

Only these two new recovery files are owned by this increment. Existing PairAggregation, HyperbolaSupport, geometry sources, worker branches, claims, and control state remain unchanged.

## Provenance and dependencies

The sole local import is `W08HyperbolaSupport`, at source SHA256

`922561bfbc9008bf20fbdc7ead0b1591ddefe3ac8419338335d5a567f22fda50`.

Its `OMA.FanHyperbola.dist_sq` is an exact reuse of the same-fork geometric proof credited to `@bnb9001`:

- Project: `tharunekam/open-math-agents`.
- Pinned project commit: `9022c04362ddea54f83818720ab39cf3251986c7`.
- Source: `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean`.
- Git blob: `038270f2f0f784441c5e29905911ccc56f85c6d0`.
- [Exact project source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean).

The transitive geometry dependency remains the original `R1.H3.R1` reduction, blob `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`, and its original `R1` import, blob `b148a6f5eda651dda96e6687c9f37e4ff36b2f66`, at that project commit. The original `Erdos827.OnCircleOfRadius` predicate is used without replacement. Its defining formal-conjectures source is `FormalConjectures/ErdosProblems/827.lean`, blob `d584be1ac4aba727d5bca08c2136e30c3f60a3ef`, at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

Pinned runtime context:

- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- formal-conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Lean 4.33.1 source: `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

The exact Euclidean vector constructor `WithLp.toLp 2 ![...]` was checked in pinned `Mathlib/Analysis/InnerProductSpace/PiL2.lean`, blob `a938a909f274d3e80ab0fdb44aa490022fd40d2d`. The square-root API was checked in pinned `Mathlib/Analysis/Real/Sqrt.lean`, blob `e111a1394cab20b87caedeef62f5bd0f7f072141`.

The algebraic formulas and center-uniqueness proof in this module are new recovery work. No claim is made that the new source was present in the original credited proof.

## Exact formulas and geometric identification

The module defines the center

\[
O_\kappa(a,b,c)=\frac12\left(
a+b+c+\frac{\kappa^2}{abc},\quad
\frac\kappa a+\frac\kappa b+\frac\kappa c+\frac{abc}\kappa
\right)
\]

and the positive squared radius

\[
S_\kappa(a,b,c)=
\frac{(a^2b^2+\kappa^2)(a^2c^2+\kappa^2)(b^2c^2+\kappa^2)}
{4\kappa^2a^2b^2c^2}.
\]

`radius` is the nonnegative real square root of this displayed expression. `center_dist_sq` directly expands the original Euclidean distance and proves that each of the three displayed points has squared distance `radiusSq` to that exact center. `center_dist` takes the nonnegative square root. `onCircle` then supplies the actual center witness to `Erdos827.OnCircleOfRadius`.

`chord_dist_sq` independently records

\[
\operatorname{dist}(P_\kappa(a),P_\kappa(b))^2
=\frac{(a-b)^2(a^2b^2+\kappa^2)}{a^2b^2}.
\]

The circle identification is stronger than existence of a candidate circle. `center_unique` proves that every center `o` at one common radius from the three distinct nonzero points equals the displayed center. The proof compares it with a second center `q`. Writing

\[
D(t)=\operatorname{dist}(P_\kappa(t),o)^2-
\operatorname{dist}(P_\kappa(t),q)^2,
\]

direct expansion yields

\[
ab(D(a)-D(b))=
2(b-a)\bigl(ab(o_0-q_0)-\kappa(o_1-q_1)\bigr).
\]

Equal distances at the three points give the `ab` and `ac` coordinate relations. Their difference is

\[
a(b-c)(o_0-q_0)=0.
\]

The nonzero and distinctness premises force the first coordinates to agree, and `κ ≠ 0` then forces the second coordinates to agree. This proof avoids an unproved noncollinearity or circumradius API bridge.

Consequently `onCircle_iff` states exactly

\[
\operatorname{OnCircleOfRadius}
\{P_\kappa(a),P_\kappa(b),P_\kappa(c)\}\;r
\quad\Longleftrightarrow\quad
r=\sqrt{S_\kappa(a,b,c)}.
\]

Both the geometric predicate and the radius formula are fully expanded in its independent guard.

## Equal-radius alternatives and the same-circle branch

The cleared-denominator difference identity is

\[
\begin{aligned}
&4\kappa^2a^2b^2c^2d^2
\bigl(S_\kappa(a,b,c)-S_\kappa(a,b,d)\bigr)\\
&\qquad=(a^2b^2+\kappa^2)(c-d)(c+d)
(abcd-\kappa^2)(abcd+\kappa^2).
\end{aligned}
\]

All denominator factors are nonzero, and `a²b² + κ²` is positive. `radius_eq_iff` therefore gives the complete alternatives

\[
R_\kappa(a,b,c)=R_\kappa(a,b,d)
\quad\Longleftrightarrow\quad
c=d\;\lor\;c=-d\;\lor\;abcd=\kappa^2\;\lor\;abcd=-\kappa^2.
\]

The first case is retained because this scalar theorem does not assume `c ≠ d`. It also retains the antipodal and negative-product cases; silently discarding either would make the statement false.

The fourth-point residual is independently expanded:

\[
abc\,d^2\bigl(
\operatorname{dist}(P_\kappa(d),O_\kappa(a,b,c))^2-S_\kappa(a,b,c)
\bigr)
=(d-a)(d-b)(d-c)(abcd-\kappa^2).
\]

Thus the exact product condition `abcd = κ²` supplies a common center for all four points. **Positive product alone does not imply concyclicity.** The theorem `four_onCircle_of_product` uses the equality, and its guard displays that equality explicitly.

Finally, `same_branch_four_onCircle` starts with two actual equal-radius `OnCircleOfRadius` premises, all six distinctness hypotheses, and the sign conditions `0 < c*d` and `0 < a*b*c*d`. Those sign conditions are satisfied when the four nonzero parameters are all on one branch. They eliminate the antipodal and negative-product alternatives, forcing `abcd = κ²`, and hence put all four points on the same original-radius circle. The statement requires no general-position assumption; a later caller can contradict its four-point circle using the original no-four-concyclic condition.

## Validation performed and remaining work

Independent symbolic arithmetic reduced all six core rational expressions to zero: the three center-distance identities, the fully factored radius difference, the fourth-point residual, and the two-center coordinate-difference identity. A separate reviewer also derived the coordinate-difference and uniqueness argument directly. These checks verify the intended algebra and hypotheses; they do not certify Lean elaboration, tactic termination, or kernel acceptance.

The source requests twenty actual dependency reports, including fifteen public mathematical results and five independently expanded guards. It introduces no new premise about a common conic, no axiom declaration, no catalogue solution, and no numerical assumption about the original configuration.

The next implementation step after a successful compile is to combine the same-branch circle consequence with the original general-position predicate, build the exact finite coloring on a selected branch, and connect its radius rows to `W08ConicRows`. Those finite and geometric bridges remain separate obligations.

## Checked dependency and documentary pin update

The exact HyperbolaSupport dependency at SHA256
`922561bfbc9008bf20fbdc7ead0b1591ddefe3ac8419338335d5a567f22fda50`
passed all five reports in hosted run
[46367722865](https://github.com/tharunekam/open-math-agents/actions/runs/46367722865).
Its compiled output has SHA256
`b62a67725386422d18a47e2f2cf67e7ae54782da94930a7ad82c871c9f17470a`.
The radius source's dependency comment was updated to that checked source pin.
Only the 64-character documentary hash changed; every radius definition,
statement, proof, guard, and report command was unchanged by that documentary
update. The first actual ConicRadius compiler run subsequently failed as
recorded below. Its dedicated request checks HyperbolaSupport first and uses
its fresh same-run output.

## Actual pass 15 diagnostics and narrow repair

[Run 46372529528](https://github.com/tharunekam/open-math-agents/actions/runs/46372529528),
project commit `ed9ac32c89aacfea82496e79fef6c7b0be78b604`, checked the exact
17,426-byte source at SHA256
`f4fc99c74b3cb1d3a866438682e34ac508d02ccd6aa82c9187ebd30a8ed42280`.
The full compiler log has SHA256
`6d168a3108c9e85927bc676616320c4675e58b50ce6a5e15c492edab6e93ebd0`.
The source and full log were read and independently hashed before repair.
The compiler exited with code 1 after 5.482 seconds, without a timeout.
The module was not accepted.

The complete artifact identified two causes. In `center_dist_sq`, splitting
membership with `rcases ht with rfl | rfl | rfl` substituted away a different
original parameter in each branch. The following displayed center expression
still named all of `a`, `b`, and `c`, producing the twelve unknown-identifier
diagnostics at original lines 80–81. Dependent declarations consequently
reported an unapproved elaboration-recovery dependency. The repair keeps
each equality as a named witness and rewrites the goal with that equality,
so the three original parameters remain available to the exact same distance
and denominator calculation.

Separately, four expanded guards failed to parse their `ℝ²` type notation
because the first namespace's EuclideanGeometry opening had ended. The
repair adds `EuclideanGeometry` to the existing scoped opening in the guard
namespace. Their formulas and hypotheses are unchanged. The four missing
guard reports in that failed run are consequences of those parser errors,
not independent successful checks.

The repaired source is **17,445 bytes**, SHA256
`84253eba8ad0137e46b4701a82ad91554ced63d677e35d581fa35884e1d5cd82`.
Reversing the two localized edits reproduces the actual pass 15 source
exactly. Every definition, mathematical statement, expanded guard statement,
other proof body, and all twenty report commands are unchanged. No hypothesis
was added or removed, and no compiler limit or verifier rule changed.

The repaired candidate subsequently passed a fresh compiler run with all
twenty accepted reports, as recorded next. Partial clean reports from the
failed run did not establish acceptance of this module or its repaired
dependent statements.

## Actual pass 17 acceptance

[Run 46376227309](https://github.com/tharunekam/open-math-agents/actions/runs/46376227309)
checked project commit `9634482c61469a5362afb4281e44de7ecf6d71a0`.
The independently reconciled artifact is `15355974529`, 5,056,112 bytes,
with ZIP SHA256
`52bbb3a9623380735cf0643ee2cfed219fb00e1ef8b986543a20f5b0f4c05094`.
The exact Radius source, full compiler log, compiled output, and check record
were read and independently hashed before this success update.

| Evidence | Recorded value |
| --- | --- |
| Source SHA256 | `84253eba8ad0137e46b4701a82ad91554ced63d677e35d581fa35884e1d5cd82` |
| Source size | 17,445 bytes |
| Status | `kernel_checked`, geometry stage |
| Compiler exit | `0`; no timeout |
| Compilation time | 4.781 seconds |
| Requested and accepted reports | 20 |
| Produced `.olean` SHA256 | `f87c9ddd98baf86015b8e7c657397a27b76b962c525d842b93486f6a2c0b25d8` |
| Compiler log SHA256 | `cf1a178bc84e08966c32bc812ee65e74a2edc4d4840503562f9f3e309c9c2d7e` |
| Prepared manifest SHA256 | `0900041b4ad1101aca8b413c5f8e7c138a7808e9f30136fc1e40c5363661e02b` |
| Runtime environment SHA256 | `4c8a20dde08aeea2f735a4d93dd238aa970b9f269e608c62160d04b0e3fb1531` |
| Geometry environment SHA256 | `3924dfdd325b3468a5e4077d2c96c65512afbba15c5cd50a74555672ce13ba74` |

Every mathematical declaration and expanded guard reports exactly
`propext`, `Classical.choice`, and `Quot.sound`. The record confirms
unchanged source bytes. The full log contains only style warnings about
unnecessary sequential tactic focus, with no proof or parser errors.

The same run accepted HyperbolaSupport and ConicNormalization, for thirty-four
module reports in total, and accepted the two pinned original-geometry probes.
This note records Radius's own exact evidence; its successful Lean bytes are
unchanged by this notes update. Any later consuming run must still validate
its own fresh dependency outputs under the existing verifier.

This is acceptance of the displayed helper theorems, including their original
circle predicates and explicit hypotheses. It is not a catalogue submission,
closure of the global conjecture, or an independent new kernel invocation
performed during artifact reconciliation.
