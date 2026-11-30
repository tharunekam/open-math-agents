# Actual H2 local-pool statistics

## Status and exact scope

Two complete Lean theorem attempts, with literal statement guards, are frozen
for independent review and actual compilation. **UNCOMPILED** applies to this
new packet. Pure adapter policy and assembly pass; they invoke no compiler.
The intended check requests exactly two source declarations and two guards.

The statements use H2's actual guest subtype `Set.Icc 2 n`, the omitted-leaf
types `{x : Fin k // x ∉ C k}`, and the original `Nat.card` weights. No token
copying, abstract replacement weights, completed history, or successful
schedule is assumed.

Write

\[
X_u=\{(k,x):\operatorname{host}_k(x)=u\},\qquad
Y_u=\{y\in D(u)\},\qquad
w(u,k)=\#\{x:\operatorname{host}_k(x)=u\}.
\]

The local pool is a finite set `P` of bijections `X_u ≃ Y_u`. Its size is
`ceil(μ*(pn/2)/2)`, and at most one pool member sends any fixed token to any
fixed right-side destination. All host/guest fibers have real cardinality at
most `W`. The column theorem additionally assumes pool legality in the
original `A(k)` and the already available nonnegativity of `W`.

## Exact public interfaces

`FleetH2LocalStatistics.row_pool_statistics` uses the literal damage

\[
R_{v,k}(f)=\#\{t\in X_u:\operatorname{guest}(t)=k,
                   f(t)\in D(v)\cap A(k)\}.
\]

It proves `0 ≤ R ≤ W` for every pool member and the unnormalized finite mean

\[
\sum_{f\in P}R_{v,k}(f)
\le |P|\,\beta\,w(u,k)\,|D(u)\cap D(v)|,
\qquad \beta=\frac{4}{\mu p n}.
\]

`FleetH2LocalStatistics.column_pool_statistics` uses the literal token sum

\[
C_{v,y}(f)=\sum_{t\in X_u}
           \mathbf1_{f(t)=y}\,w(v,\operatorname{guest}(t)).
\]

It proves `0 ≤ C ≤ W` for every pool member and

\[
\sum_{f\in P}C_{v,y}(f)
\le |P|\begin{cases}
\displaystyle\beta\sum_k\mathbf1_{y\in A(k)}w(v,k)w(u,k),
 &y\in D(u),\\
0,&y\notin D(u).
\end{cases}
\]

These are exactly the coefficient and multiplication order used by the
checked `FleetH2Credits` row and eligible-column estimates. The chronology
condition `u < v` and the prospective-column mask `y ∈ D(v)` are deliberately
left to the outer increment definitions, where they set inactive tests to
zero. The statistics hold also when `u = v` or either mask is inactive.

## Proof structure

The private cardinality bridge reuses the checked natural-ceiling bound.
The existing scale premise `16 ≤ μ*(pn/2)` gives a positive pool cardinality
and a positive denominator `μpn`. The lower bound
`μpn/4 ≤ |P|` yields `1/|P| ≤ β`. No separate sign or upper-bound hypotheses
on `μ` and `p` are needed by this isolated reciprocal calculation.

For rows, the damage set is contained in its original guest fiber, giving
the pointwise cap. The right-side subtype elements whose values lie in
`D(v)` are in bijection with `D(u) ∩ D(v)`. Dropping the `A(k)` condition
only increases the row count. The accepted finite-pool row-credit theorem,
the exact actual guest-fiber count, and the reciprocal bound then give the
displayed mean.

For columns, an ambient `y` outside `D(u)` receives no token, so both the
damage and credit vanish. For `y ∈ D(u)`, a bijection has exactly one
preimage. The accepted preimage-weight identity gives the pointwise bound
from the original fiber cap at prospective host `v`. The accepted eligible
column-credit theorem groups tokens by their actual guest label. Pool
legality supplies `y ∈ A(k)` whenever a token of guest `k` is sent to `y`.
The resulting group cardinality is exactly `w(u,k)`, retaining the eligible
product `w(v,k)*w(u,k)` needed for H2's conditional incoming-weight bound.
No independence or probability-space assertion is used.

## Source and guard binding

| Artifact | SHA256 |
| --- | --- |
| New append | `96275d50048dd10177ca479a6cff7f873b4c5dce9b2e62e408cdbb7a6f9cc03c` |
| Standalone source | `dfad1963f5e555e132ec532c35e518c1c5bfc7c1ebdf39483ab3767ae33c4359` |
| Raw literal guard | `a5a693eafa66c3b90431e80624e371aeedf15fe351842d3b7e278a2bf68e985d` |
| Declaration map | `cfc40eb9f206352b3b6b923adab819dc6563da131ffff5de1deba7e21c380d40` |
| Print-free intake guard | `9f013e2d2698bace3f81f52ded8072c945922ab59a1f33813c2a9071f5e24940` |
| Assembled verifier input | `9e365ef6b2a57fc01598fed3b83b8f410aaadd7c8471358eba2dbcdfd1e2bf1c` |

Both guard heads are byte-identical to their full public source statements,
apart from declaration names. They retain the literal original domains,
weight definitions, filters, finite sums, pool conditions and conclusions.
No custom alias conceals a premise or a final assignment. Each guard invokes
its exact root-qualified source theorem.

The standalone source preserves the complete checked matching-damage source
from run `46363804420` (`383c3ba9...`), the complete checked parameter/credit
source from run `46360777107` (`be912898...`), and repaired token source
`262118ffcdb4414e9eb4628738221decd052f0785e527339176e687642dba3c1`.
Only the two duplicate leading imports are removed. The token source and
guard reports were clean in run `46365944251`; that combined helper remained
rejected because a separate concrete-schedule guard failed. This packet
does not upgrade that earlier status.

The generic-to-concrete interfaces explicitly account for different
decision instances. The same-repository `Finset.filter_congr_decidable`
uses are pinned in `API_EVIDENCE.json`; the column proof additionally
transports each conditional by cases, because filter equality alone does
not identify arbitrary real-valued conditional expressions. All exact
dependency bytes and assembly rules are recorded in `DEPENDENCIES.json`
and `SOURCE_FREEZE.json`.

## Remaining work

Actual Lean elaboration and the four paired axiom reports remain required.
The local bijection pool must be lifted to optional choices, preserving
finite sums and the row/column count identities. Outer history accounting
must supply the masks, exact increments and finite credit prefixes. These
two statistics do not alone establish the original H2 proposition.

During preparation the author used only this session's project artifacts
and exact files in `tharunekam/open-math-agents`. No compiler, numerical test,
remote mutation, or other-repository source read was performed.

## Actual run 46369328699 repair

The combined local-pool/statistics module was rejected. Both statistics declarations exhausted the default 200000 heartbeat budget inside the same hfiber `simpa` normalization. Revision 2 replaces only those two proofs with direct `exact actual_label_fiber_card n C host u k` applications; all public headers, private lemmas, guards, declaration maps and dependency bytes are unchanged. No heartbeat option or verifier change is made. Exact old bytes are archived in `before-run-46369328699/`; the diagnostic binding and two-hunk diff are in `REPAIR_FROM_46369328699.json` and `.diff`. The revised source is uncompiled and requires independent review and actual hosted execution.
