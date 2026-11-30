# Finite incidence second moment for H2

## Status and boundary

**Compiler-directed repair prepared; independent repair review and a new
compiler run are pending.** The original mathematical/source/guard review
passed, but the first actual compiler attempt found three elaboration errors.
The source contains complete attempted proofs and no proof placeholders. No
compiler invocation, kernel verdict, catalog claim, or remote mutation was
performed by the author. The exact Erdos743 H2 target remains open in this
work; this is one complementary finite combinatorial bridge.

The parent authorized this work under the w06 complementary helper run
`w06-complementary-lean-7cf1dcf2-f795-4b3e-bd68-1c5966f2a8e2`, generation 4,
with no exact target claim. The previously prepared potential family was
left unchanged while this separate family was written.

Reviewer `/root/fleet_w06_w10` inspected the original source, all four guards,
and the declaration map. That review found no definite source/API defect and
requested no change before the first compiler run. It binds the original
source SHA256 `03636edb331d0edacd79aa536ab81455b1b3a383e2207e156eb64ba2d2d937dd`,
not the repaired bytes. Its JSON report is at
`fleet_w06_w10/continuation/incidence_review/INDEPENDENT_REVIEW.json`, SHA256
`718b8620b6f06782025db621bc293562846b872befabb839c75a08403141ff82`.
The companion Markdown review has SHA256
`f1f2f15701d53aa96dfb00861cecb90432afc244aa1b127bb1664a493bd2aac7`.
This independent review is not an elaboration or kernel result.

## Repair from actual compiler run 46356373035

The first owner-controlled compiler attempt reported three errors and a failed
family result. Its immutable local log is
`continuation/ci/46356373035/incidence-second-moment/compile.log`, SHA256
`b758fa12e94f8ad1a8aa8db3cae45b1be9add24a49e005391c68b19a4ea99fd7`.
The compiler's recovery output included `sorryAx`; it is not an acceptance or
an authored proof placeholder.

Exactly three source edits address those diagnostics:

1. The product sum first rewrites `Finset.product_eq_sprod`, then applies
   `Finset.sum_product`. The explicit `.product` and notation-based product
   need this conversion in the pinned API.
2. The additive monotonicity step uses `add_le_add le_rfl` to keep the baseline
   term on the same side of the addition as the target expression.
3. The private indicator-count lemma now takes `[DecidablePred predicate]`,
   preserving the caller's actual decision instance. This addresses the
   conjunction's `instDecidableAnd` versus `Classical.propDecidable` mismatch.

The repaired source SHA256 is
`e3ec2bbdb9b5622c84c2c527c79fb4845d63248cab2bec21703a5e3546e78bd8`.
Every public theorem statement, the complete guard file, and the declaration
map are unchanged. No compiler artifact was edited. The repair has not yet
been rerun; a successful result must not be inferred from these source edits.

The product conversion was checked against owned-repository source at commit
`db230c690cf156e619ea19c172a35d978480b80e`, including
`proofs/oeis-a246600.lean` (blob `ea79a587f8de935eaa06e5e8278d85d25ccc6bbc`)
and `proofs/erdos-970.R1.H2.lean`
(blob `425b37202805993a4921b1be49ec48a1e12d49ee`).

## Exact mathematical statement

Let `S` and `T` be finite sets, let `label : X → K`, and let
`R : X → Y → Prop` be an incidence relation. Write

\[
s=|S|,\quad d_S(y)=|\{x\in S:R(x,y)\}|,
\]

\[
r(x)=|\{y\in T:R(x,y)\}|,\quad
c(x,x')=|\{y\in T:R(x,y)\land R(x',y)\}|.
\]

The public theorem `FleetIncidence.incidence_second_moment_bound` assumes:

| Premise | Exact requirement |
| --- | --- |
| Parameter signs | `0 ≤ μ`, `0 ≤ p`, `0 ≤ m`. |
| Label-fiber cap | For every label `k`, `|{x∈S : label x = k}| ≤ W`. |
| Right-side size | `|T| ≤ (1+p)m`. |
| Row degrees | For every `x∈S`, `(1-p)μm ≤ r(x)`. |
| Different-label codegrees | For `x,x'∈S` with different labels, `c(x,x') ≤ (1+p)μ²m`. |
| All codegrees | For every `x,x'∈S`, `c(x,x') ≤ (1+p)μm`. |

All cardinalities in these inequalities are coerced to real numbers. The
conclusion is exactly

\[
\boxed{
\sum_{y\in T}(d_S(y)-\mu s)^2
\le 4p\mu^2ms^2+(1+p)\mu mWs.
}
\]

Every pair is ordered. The diagonal and all same-label pairs are included;
there is no distinct-vertex filter. The row and codegree conditions are
required only at actual vertices of `S`.

Neither `μ ≤ 1` nor `p ≤ 1` is needed. A separate sign assumption on `W` is
also unnecessary: the finite-fiber bound itself supports the counting
inequality, including the empty-set case. The H2 application has a positive
`W`, so it satisfies this weaker interface.

## Proof and declarations

The file supplies four public declarations with named original-statement
guards and paired axiom-print commands:

| Declaration | Meaning |
| --- | --- |
| `FleetIncidence.same_label_ordered_pairs_le` | The real cardinality of the same-label subset of `S.product S` is at most `W*|S|`. |
| `FleetIncidence.sum_column_sq_eq_sum_codegrees` | For any real finite matrix, the sum of squared column sums equals the sum of all ordered row inner products. |
| `FleetIncidence.matrix_second_moment_bound` | The variance inequality for a real matrix under the corresponding row-sum and inner-product hypotheses. |
| `FleetIncidence.incidence_second_moment_bound` | The explicit relation/filter-cardinality statement above, obtained by the 0/1 incidence matrix. |

Two private finite-sum facts express predicate counts as sums of indicators
and bound the same-label double indicator sum. They are implementation
components of the guarded public theorems.

To see the coefficient `4p`, set

\[
\alpha=(1+p)\mu^2m,\qquad \gamma=(1+p)\mu m.
\]

Both numbers are nonnegative under the displayed signs. Every ordered pair
satisfies

\[
c(x,x')\le\alpha+\gamma\,1[\operatorname{label}(x')=
\operatorname{label}(x)].
\]

For different labels this is the good-codegree assumption. For equal labels
it follows from the all-codegree bound and `α ≥ 0`; deliberately retaining
the extra `α` avoids needing any comparison between `μ` and 1. Summing gives

\[
\sum_y d_S(y)^2
=\sum_{x,x'\in S}c(x,x')
\le\alpha s^2+\gamma Ws.
\]

Double counting the incidences gives

\[
\sum_y d_S(y)=\sum_x r(x)\ge s(1-p)\mu m.
\]

After expanding the square, multiplication of this lower bound by
`2μs ≥ 0` supplies the upper bound on the negative cross term. The right-side
cardinality bound controls the constant term. The total coefficient of
`μ²ms²` becomes

\[
(1+p)-2(1-p)+(1+p)=4p.
\]

The matrix intermediate is a true strengthening: its finite-sum identity and
inequality do not need signs on individual entries, provided the stated row
and inner-product bounds hold. The final relation theorem proves all required
0/1-to-cardinality identities explicitly; it does not leave them as premises.

## Applying the helper to the exact H2 source

At host `u`, let `S` be any chosen subset of the actual left-token type and
let `T = D_u`. A token's label is its guest `k`. Initial incidence means
`y∈A_k`; membership in `D_u` is already imposed by `T`. This is the initial
graph estimate, before the later deletion analysis.

| Helper premise | H2 source justification still to instantiate |
| --- | --- |
| Fiber cap in `S` | The label fiber in `S` is a subset of the guest's full token fiber, whose cardinality is `w(u,k) ≤ W`. |
| `|T| ≤ (1+p)m` | The upper half of the source near-size hypothesis for `D_u`. |
| Row lower bound | An actual token of guest `k` gives `w(u,k)>0`, so the source conditional near-degree hypothesis applies. |
| Different-label codegree bound | Each of the two actual tokens gives a positive guest weight; their distinct labels allow the source conditional codegree hypothesis. |
| All-codegree bound | Every common-neighbor set is contained in the first row's neighbor set. Its source upper degree bound gives `(1+p)μm`, including on the diagonal. |

Zero-weight labels must not be passed to the source conditional degree or
codegree hypotheses without a token witness. The generic theorem's membership
premises make this obligation explicit at the application boundary.

The resulting variance estimate is the quantity used by the ordinary proof's
Cauchy-Schwarz large-cut argument. This file does not supply that later cut
bound, the deletion estimate, a regular matching pool, or an adaptive schedule.
It does not duplicate the already checked all-cut scalar arithmetic helper.

## Source provenance and overlap check

The mathematical argument comes from section 3 of the
[reviewed H2 ordinary proof](https://github.com/tharunekam/open-math-agents/blob/1b3d03c391b7b7231d7669f2396f86eb45263115/research/math-fleet/workers/w05/reviews/20261130T0331Z/erdos743/H2_MATH_PROOF_AUDIT.md):

* Commit: `1b3d03c391b7b7231d7669f2396f86eb45263115`.
* Git blob: `91b166d50ae35565e3d1092d8209152d33d0e555`.
* SHA256: `49d3edfeadbe28f804ccd61bafd694c6335ed9d816bfc56ebdf0c5ad73c13a17`.

The [exact H2 source](https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean)
is pinned at commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, Git blob
`66668b714da69477fcc672afcba8906d04f32be6`, and SHA256
`c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`.

Before writing this family, the author inspected the current w02 helper
inventory at `research/math-fleet/workers/w02/STATE.json`, Git blob
`262d5822575ea39ace08cd8d0adf077bc031cc0a`, updated `2026-11-30T04:06:07Z`.
It records the existing checked Hall/factor/matching-pool bridge; its active
work had moved to Erdos1013. The inspected graph helper source and local
research files contain no implementation of this incidence moment bridge.
Repository-scoped searches returned no additional candidate. These are
bounded overlap checks, not an exhaustive claim of novelty over all branches
or simultaneous conversations.

No external repository, external paper, or private conversation was accessed
for this candidate. The current conversation's workspace and selected owned
repository were the only inputs.

## Verification still required

The repaired source has not yet been rerun. A new owner-controlled check
must verify the exact bytes, all four named statement guards, and all eight
axiom outputs. In particular, the finite-sum proof scripts still need compiler
confirmation for `Finset.sum_filter`, `Finset.sum_product`, `Finset.sum_comm`,
the sum/multiplication rewrites, natural-cardinality cast normalization, and
the local rewrite identities used in the final 0/1 wrapper.

The guards repeat every cardinality, filter predicate, coefficient, and
quantifier explicitly and use root-qualified declaration references. No
abstract variance definition can be changed to weaken their conclusions.
Expected standard axiom closure is not a reported kernel result. Any actual
failure must be repaired and rebound to new hashes before a verification
claim is made.
