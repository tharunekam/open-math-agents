# Actual fan support has at most fourteen external apexes

## Status and scope

`W08ConicFanCap.lean` is **kernel checked in integrated pass23**, with 200 lines, 9,449 bytes, SHA-256 `475201f55cd5f74ff0a92cf7fae79b4f07c65df125e38dd796f9ffbda2dbbd1c`. All nine requested reports were accepted and a fresh compiled module was emitted. Its sole direct import is the now-accepted `W08ConicCap`; the actual normalization and geometric counting identity are transitive inputs of that module. The exact success evidence is appended below, and all accepted Lean source bytes remain unchanged.

The new statements assume the original general position of an arbitrary finite `X` and the explicit absence of a rainbow five-subset of `X`. They do **not** assume `X.card = 37`. They do not assume that all of `X` lies on one conic or is covered by one fan.

The key conclusions are:

\[
\#\bigl(Q\cup A_X(Q)\bigr)\le18
\quad\text{for a supported four-subset }Q,
\]

\[
\#A_X(Q)\le14
\quad\text{for every four-subset }Q\subseteq X,
\]

and

\[
I(X)\le14P(X).
\]

The counts use the actual original geometric fan predicate throughout. No triangle-color realization or replacement geometric predicate is supplied as an assumption.

## Exact finite sets and counts

Here the notation in this document abbreviates the literal source expressions:

\[
A_X(Q)=\{a\in X:a\notin Q\land\operatorname{cycP}(a,Q)\},
\]

\[
P(X)=\#\{Q\in\tbinom X4:\exists a\in X,
 a\notin Q\land\operatorname{cycP}(a,Q)\},
\]

\[
I(X)=\sum_{a\in X}
\#\{Q\in\tbinom{X\setminus\{a\}}4:\operatorname{cycP}(a,Q)\}.
\]

`cycP` is exactly `OMA.FanHyperbola.cycP`: there exist a common real radius and four labels representing `Q`, with the four consecutive apex triangles lying on circles of that radius. Membership in `X.powersetCard 4`, or in the erased-apex powerset in `I`, supplies the actual cardinality, membership, distinctness, and external-apex conditions.

Each supporting four-set contributes once to `P`; each actual `(apex, four-set)` incidence contributes once to `I`. Existence of several labelings or radius witnesses does not create additional incidences.

## 1. Normalize exactly the supported union

For `Q ∈ X.powersetCard 4` with an actual external supporting apex, the accepted theorem `W08ConicNormalization.normalize_fan_support` supplies one affine isometry and one nonzero product constant for all points satisfying

~~~lean
x ∈ Q ∨ (x ∈ X ∧ x ∉ Q ∧ OMA.FanHyperbola.cycP x Q)
~~~

That is exactly the finite union `S = Q ∪ A_X(Q)`. The source proves `S ⊆ X` directly from powerset membership and filter membership. The no-rainbow hypothesis on `X` restricts to `S` by subset transitivity.

Applying `W08ConicCap.normalized_card_le_eighteen` to this same `S` gives the eighteen-point bound. The support premise supplies at least the four vertices and one external point, so the existing normalization theorem already handles exclusion of the reducible zero-product case. No new degeneracy assumption is added.

Each supported `Q` may have its own isometry and product constant. The argument never requires different supported four-sets, or the whole ambient set, to share a conic. It uses the actual normalization on precisely the set for which that theorem provides it.

## 2. Subtract the four disjoint vertices

By definition every element of `A_X(Q)` lies outside `Q`. The source proves the finite-set disjointness and applies the exact union-cardinality identity:

\[
\#(Q\cup A_X(Q))=\#Q+\#A_X(Q)=4+\#A_X(Q).
\]

The supported-union bound therefore implies `#A_X(Q) ≤ 14`.

The public external-apex theorem does not assume support. It splits according to whether the actual apex filter is nonempty. In the nonempty case a filter member supplies the support witness needed above. In the empty case its cardinality is zero. Thus the bound is valid for every actual four-subset of `X`, including unsupported ones.

## 3. Sum the same incidences over their support

The exact imported identity `OMA.FanHyperbola.swap_sum X` states

\[
I(X)=\sum_{Q\text{ counted by }P(X)}\#A_X(Q).
\]

Its source was read directly: the lemma takes only `X` and has no `X.card = 37`, general-position, or no-rainbow premise. The latter geometric hypotheses enter this new proof only through the per-support cardinality cap.

Apply the bound fourteen to each summand and evaluate the finite sum of the constant fourteen. This proves the literal `I(X) ≤ 14 * P(X)` statement. There is no rounding, discarded exceptional support, or changed incidence convention.

## Interfaces and independent guards

The public mathematical declarations are:

- `supported_union_card_le_eighteen X Q gp hQ supported noRainbow`.
- `external_apices_le_fourteen X Q gp hQ noRainbow`.
- `fan_incidence_le_fourteen_support X gp noRainbow`.

The three guards expand the original four-circle fan predicate in the supported union, external-apex filter, and both global counts. They retain the actual original general-position and no-rainbow predicates. The guards preserve explicit four-cardinality and subset conditions where applicable, and preserve the erased-apex domain in the incidence sum.

To avoid the actual filter-decision mismatches encountered in earlier modules, all guard transports use the already accepted explicit `DecidablePred` pattern: capture both exact filter instances, prove pointwise predicate equivalence, and apply `Finset.filter_congr`. No local classical-instance override is introduced.

The nine expected reports are:

~~~text
W08ConicNormalization.normalize_fan_support
W08ConicCap.normalized_card_le_eighteen
OMA.FanHyperbola.swap_sum
W08ConicFanCap.supported_union_card_le_eighteen
W08ConicFanCap.external_apices_le_fourteen
W08ConicFanCap.fan_incidence_le_fourteen_support
W08ConicFanCapGuards.supported_union_explicit
W08ConicFanCapGuards.external_apices_explicit
W08ConicFanCapGuards.incidence_explicit
~~~

## Provenance and actual checks

The retained `cycP` and `swap_sum` are from the same-fork H3 source at commit `9022c04362ddea54f83818720ab39cf3251986c7`, [exact source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean), Git blob `038270f2f0f784441c5e29905911ccc56f85c6d0`, credited to `@bnb9001` with its retained geometry credits. They are imported through HyperbolaSupport, source SHA-256 `922561bfbc9008bf20fbdc7ead0b1591ddefe3ac8419338335d5a567f22fda50`. The normalization source is the accepted `fe763fa7bfdc3b705ad315cc05e3d09c8d132e2bc77389fed885017adb53e9e6`.

The direct ConicCap source `57caf3133008088a7cd16e7b44cafae9f565c7b046503d66cd08f72c3abc5111` and this wrapper both passed their complete checks in integrated pass23. Transfer's repaired source `33dbdc6ed8099e646182a38dced9b7ae3ae4d883db999e3f3ab2c24e2ec7cdda` had already passed its sixteen-report check in [run `46384107500`](https://github.com/tharunekam/open-math-agents/actions/runs/46384107500) and was checked again in the same pass23 dependency graph. Each module's acceptance rests on its own actual invocation and reports.

The source passed the conservative declaration-pattern preflight with nine unique report commands, followed by a complete successful invocation against fresh accepted dependencies, an emitted compiled module, exact source binding and all allowed reports. No frozen upstream source, checker, runtime, worker, control, or catalogue file was changed for this wrapper. Its mathematical conclusion is a geometric incidence bound under explicit no-rainbow hypotheses; it does not declare the catalogue problem complete.

## Bounded independent source review

An independent full read of exact source SHA-256 `475201f55cd5f74ff0a92cf7fae79b4f07c65df125e38dd796f9ffbda2dbbd1c` found no concrete counting, predicate, interface, or expanded-guard blocker. The reviewer compared the exact accepted support-normalization conclusion to the finite union used here, checked the subset and no-rainbow restriction, verified disjointness and the four-plus-fourteen arithmetic including the unsupported case, and read the original generic `swap_sum` signature directly. The review also checked all three explicit-decision filter transports, erased-apex membership, externality, the sole-import graph, and the nine report names.

The review made no edits and did not claim compilation. The exact reviewed source subsequently passed its own hosted check after ConicCap was accepted in the same integrated run.

## Actual pass23 success

The exact source passed [run 46388512675](https://github.com/tharunekam/open-math-agents/actions/runs/46388512675), job `141746339671`, at review commit `1d60f0180082d4f2be63d159f106a06c888b8073`. The complete integrated result is `kernel_checked`: thirteen modules, 122 requested reports, and both original geometric dependency probes passed, with no recorded faults.

The preserved artifact is `15362746349`; its archive is 6,574,136 bytes with SHA-256 `b380b1f2ed8617e5e95aa264fb3a0e450d7a62a54d0506f43904a55e7156caaa`. The coordinator verified the archive and run bindings. This module's source, complete log and fresh compiled output were independently read and rehashed from the extracted artifact; the artifact source is byte-for-byte identical to the frozen repository source.

| Record | Exact value |
|---|---|
| Source SHA-256 | `475201f55cd5f74ff0a92cf7fae79b4f07c65df125e38dd796f9ffbda2dbbd1c` |
| Complete log SHA-256 | `1ed7d894d0ae33896bf91d0aae740fa7bd953ce796748760f7888c87ca172303` |
| Compiled `.olean` SHA-256 | `ccafdbab1180c7efa8b824d9a31bef9e190d8eb34ee286849c997b5f85a2df0f` |
| Compiled output size | 140,032 bytes |
| Compiler result | Exit `0`, no timeout, 5.630 seconds |
| Accepted reports | 9 |
| Prepared graph SHA-256 | `c43e54b606ffbd05803902f5d1b8d9eda1da407ebbc56c9c9a5d21a52a8ca4bf` |
| Runtime environment SHA-256 | `b803ceca2153eec7ca759180080c44ad7f1416560bcd3a1b308028159a98ccf3` |
| Geometry setup SHA-256 | `2794de2a99a15d3d3fb16c6caf20094d6aea3fb0a8887582658fc043ec3363aa` |

Every requested declaration reports only `propext`, `Classical.choice`, and `Quot.sound`; no recovery or additional axiom appears. The actual runtime was Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The frozen Lean source was not edited for this evidence update; its historical pre-check comment remains part of the accepted byte sequence.

Acceptance is for the stated helper theorems and their expanded guards. The final result explicitly retains `official_checked: false`, `catalog_obligation_closed: false`, and `new_submission: false`; this run neither invokes the catalogue checker nor claims closure of the full problem.
