# Labelled residual relation to a matching pool

## Status

This is one complete attempted public Lean theorem with a literal named guard and two requested axiom reports. **The new composition is uncompiled.** It is not a proof of the complete H2 target. Independent review has been requested from the controller. There were no compiler runs, numerical tests, or remote mutations by the author.

The new proof is `ResidualLabelledMatchingPool.append.lean`. The flat source `ResidualLabelledMatchingPool.lean` includes exact dependency bodies, each with only its initial `import Mathlib` line removed, under one common import. `DEPENDENCIES.json` records each source path, hash, and status. Incidence and variance-cut dependencies passed actual compiler run `46357744652`; the parameter and factor-pool dependencies have independent source reviews and are awaiting compiler acceptance at this freeze. No status is transferred from a dependency to this composition.

The one public declaration is `FleetResidualPool.exists_matching_pool_of_labelled_residual_bounds`; its guard is `FleetResidualPoolGuard.exists_matching_pool_of_labelled_residual_bounds_guard`. The append has four private identities for indicators, exact retained/lost cardinality, restricted loss, and column-sum/rectangle equality. Those identities are proof implementation, not additional claimed results.

## Concrete theorem boundary

The input consists of finite balanced types X,Y, a label function X to an arbitrary label type, a fixed initial relation R, and a residual subrelation R'. The input specifies the near side size, two-sided initial row degrees, initial column-degree lower bounds, a global label-fiber cap W, different-label codegree bounds, and literal full row/column lost-edge counts at most B=mu^2*m/128. Numerical hypotheses are positive mu,m, mu<=1, nonnegative p,W, p<=mu/4096, W<=mu^3*m/16384, and mu*m>=16.

The conclusion supplies a finite pool of exactly K=ceil(mu*m/2) bijections X to Y, a proof that the pool is nonempty, legality in R', endpoint multiplicity at most one, and the literal frequency bound card(P filtered by f(x)=y)/card(P)<=1/K. K is a natural ceiling throughout. Nonemptiness of X is derived from the side-size assumptions rather than added as an input.

## Proof structure

The initial relation stays fixed throughout the second-moment calculation. All same-label and diagonal codegrees are bounded by the first row's upper degree. Every restricted label fiber is bounded by its full fiber. The checked incidence theorem therefore gives the variance bound for each arbitrary left cut S, without any independence assumption or history-dependent variance premise.

The exact finite identity card(initial)=card(retained)+card(lost) follows from R' being a subrelation. Restricted losses are at most full-column losses, so each restricted degree decreases by at most B. The checked variance/deletion theorem supplies residual density at least 13*mu/16 on large rectangles. A separate exact private identity identifies the sum of restricted column degrees with the literal filtered product cardinality; no averaged edge count is assumed.

The numerical bounds are part of this substantive proof, not a separate scalar helper family. From p<=1/8 and mu<=1, residual minimum degree is at least 111*mu*m/128. The natural ceiling bounds give K+mu*m/8<=111*mu*m/128. Also N>=7*m/8 and K<=9*mu*m/16 imply K<=(13*mu/16)*N. Thus the residual degree and density bounds are exactly the hypotheses of the newly composed finite factor/pool theorem.

## Exact H2 source map

The target is the H2 declaration in `reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean`, selected repository commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, Git blob `66668b714da69477fcc672afcba8906d04f32be6`, SHA256 `c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`. The ordinary proof is the frozen H2 audit SHA256 `49d3edfeadbe28f804ccd61bafd694c6335ed9d816bfc56ebdf0c5ad73c13a17`, sections 2 through 4.

For a host u, X must be the actual original omitted-leaf tokens at u, retaining the guest and original leaf. Y is the subtype of destinations in D(u). The previously authored token-fiber equivalences provide these domains and exact fiber counts; an unrelated Fin(w) replacement is unnecessary. The label is the original guest. The fixed relation is R(x,y) iff y.val belongs to A(label(x)); the residual relation also requires that this guest has not previously used y.val.

H1 supplies balance and H2 supplies the side-size interval. H3 and the token-fiber correspondence supply the label cap. H4 supplies both row-degree bounds for each actual token: the required positive weight follows from that token's existence. H5 supplies the column bound only at destinations already in D(u), which the right subtype ensures. H6 supplies different-label codegrees; both positivity premises again come from the two actual tokens. No estimate is asserted for an empty or zero-weight label.

The two literal loss-count bounds must come from the frozen row/column loads of the legal history. A row's lost allowed destinations lie among the destinations previously used by its guest. A column's lost tokens retain the eligibility condition y in A(k), with multiplicity equal to the actual label fiber. The global credit and potential helpers bound those loads; this packet does not assume that those history identities have already been proved.

The new source-specific counting task will discharge row/cardinality, codegree/cardinality, weighted column/fiber, and retained/lost count identities for these actual definitions. The remaining global task is the legal schedule induction and its instantiation, followed by the existing token reconstruction. This packet therefore closes a local relation-to-pool interface while leaving the exact H2 quantifiers and history proof explicit.

## Compiler boundary

The private indicator identity has an explicit `DecidablePred` argument; the rectangle helper has `DecidableRel`. Product sums use the known `Finset.product_eq_sprod` conversion before `Finset.sum_product`. The principal remaining elaboration checks concern finite filters, exact casts, the combined source namespace environment, and application of the four dependency interfaces. Both public statement and guard must remain unchanged during any compiler repairs; neither source review nor flat assembly is a kernel verdict.

## Actual compiler repair: run 46363804420

The first run of this composition rejected a private finite-sum expression: without parentheses, its second addend was outside the summation binder, leaving `x` unbound. Exactly two parentheses now group the full pointwise addition. The public theorem, literal guard, dependency inputs, and every other proof token are unchanged. The append and flat source were refreshed deterministically; `REPAIR_FROM_46363804420.{diff,json}` records the actual diagnostics. The repaired candidate is not yet kernel-checked.
