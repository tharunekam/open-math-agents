# From the actual normalized conic to the original circumradii

## Status and scope

`W08ConicTransfer.lean` is **kernel checked at its exact current bytes in hosted run twenty-one**. The accepted source is 299 lines, 14,869 bytes, SHA-256 `33dbdc6ed8099e646182a38dced9b7ae3ae4d883db999e3f3ab2c24e2ec7cdda`. Its whole-file invocation exited successfully, emitted a fresh compiled module, and returned all 16 requested reports with only `propext`, `Classical.choice`, and `Quot.sound`. The accepted source remains unchanged. The preceding failed invocation and exact bounded repair are retained below as history.

The two direct imports, `W08ConicRadius` and `W08ConicNormalization`, were first accepted at their exact current bytes in [hosted pass seventeen](https://github.com/tharunekam/open-math-agents/actions/runs/46376227309). Run twenty-one recompiled them and their HyperbolaSupport dependency successfully before invoking this adapter. Acceptance of this four-module profile does not establish later ConicCap or fan-incidence integrations, which require their own complete checks.

The adapter retains the original `Erdos827.OnCircleOfRadius` and `Erdos827.HasDistinctCircumradii` predicates. It supplies the missing connection between an actual affine isometry taking original points to `xy = κ` and the explicit circumradius formula already proved for `(t, κ/t)`. It uses no similarity or radius rescaling. The same supplied radius coloring is preserved.

Only this new source and these notes were authored for the transfer. Accepted normalization, radius, aggregate, incidence, finite-saturation, and worker/catalogue/control sources are unchanged. This is a conditional geometry helper, not a catalogue proof or a submission.

## Exact imported inputs

| Direct input | Accepted source SHA-256 | Use |
|---|---|---|
| `W08ConicRadius` | `84253eba8ad0137e46b4701a82ad91554ced63d677e35d581fa35884e1d5cd82` | Canonical point, radius, and exact original circle predicate equivalence |
| `W08ConicNormalization` | `fe763fa7bfdc3b705ad315cc05e3d09c8d132e2bc77389fed885017adb53e9e6` | Actual affine isometry under the original geometric fan-cover hypothesis |

Their common transitive local input is `W08HyperbolaSupport`, source SHA-256 `922561bfbc9008bf20fbdc7ead0b1591ddefe3ac8419338335d5a567f22fda50`. Its original source block is from this same fork at commit `9022c04362ddea54f83818720ab39cf3251986c7`, [H3 source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean), Git blob `038270f2f0f784441c5e29905911ccc56f85c6d0`, credited to `@bnb9001` with its retained geometry credits. No whole `OMA.solution` module is imported.

The two generated original reduction dependencies remain exactly the root `R1` blob `b148a6f5eda651dda96e6687c9f37e4ff36b2f66` and `R1.H3.R1` blob `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`. No additional project source checkout or original reduction is required.

Pinned public runtime: Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`; Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

## 1. Preserve actual circles through the isometry

For an affine isometry equivalence `e` and an arbitrary finite set `T`, the first theorem states

\[
\operatorname{OnCircleOfRadius}(e(T),r)
\iff \operatorname{OnCircleOfRadius}(T,r).
\]

The proof transports a circle center by `e` in one direction and by `e.symm` in the other. Its only metric fact is

\[
\operatorname{dist}(e(p),e(o))=\operatorname{dist}(p,o).
\]

No positivity assumption on `r`, cardinality restriction, general-position premise, or selected center is inserted. This handles the actual predicate even for empty or smaller finite sets. For a nonempty set, any required nonnegativity is already entailed by the original distance equality.

`hasDistinct_of_image` then pulls the genuine distinct-circumradius conclusion back from `S.image e` to `S`. Images preserve triple cardinalities and inequality of distinct finite triples because `e` is injective. A collision at the same radius among original triples would therefore give exactly the forbidden collision in the image. This is a transport theorem; it does not supply a rainbow subset by itself.

## 2. Canonical parameters with no lost points

Fix a finite original set `S`, an affine isometry equivalence `e`, and a nonzero real `κ`. Assume explicitly

\[
\forall p\in S,\qquad (e(p))_0(e(p))_1=\kappa.
\]

Define the parameter only by the literal expression

\[
t_p=(e(p))_0.
\]

It is nonzero, since a zero first coordinate would force `κ = 0`. Dividing the displayed product equation by this nonzero coordinate gives

\[
e(p)=\left(t_p,\frac{\kappa}{t_p}\right).
\]

If two points have equal parameters, the full displayed image points are equal, and injectivity of `e` makes the original points equal. Thus the parameter map is injective on `S` and

\[
\left|\{t_p:p\in S\}\right|=|S|.
\]

The finite parameter image contains no zero and, under `t ↦ (t, κ/t)`, reproduces exactly `S.image e`. This is an equality of finite sets, not merely a cardinality comparison. The source uses the literal first-coordinate map in every statement rather than introducing a new geometric predicate or a second parametrization choice.

## 3. Exact original radius formula

For three distinct original points `a`, `b`, `c` in `S`, the parameter facts give three distinct nonzero real numbers `α`, `β`, `γ`. The direct radius helper supplies

\[
R(\kappa;\alpha,\beta,\gamma)
=\sqrt{\frac{
(\alpha^2\beta^2+\kappa^2)
(\alpha^2\gamma^2+\kappa^2)
(\beta^2\gamma^2+\kappa^2)}{
4\kappa^2\alpha^2\beta^2\gamma^2}}.
\]

Combining the point-image identity, exact circle transfer, and the accepted `W08ConicRadius.onCircle_iff` gives

\[
\operatorname{OnCircleOfRadius}(\{a,b,c\},r)
\iff r=R(\kappa;t_a,t_b,t_c).
\]

This is an equivalence for the actual radius, not only for its square. Consequently it does not introduce a spurious negative-radius branch. Every nonzero and distinctness hypothesis required by the direct radius theorem is derived from the original membership/distinctness assumptions and the normalized product equation.

The transfer theorem does not need a separate general-position hypothesis: those explicit normalized-point conditions are already sufficient for this particular radius theorem. General position remains present where it is actually needed, in the earlier normalization theorem and its fan-cover wrapper.

## 4. Retain a previously chosen coloring

Suppose `S ⊆ X` and the supplied function `color : Finset ℝ² → ℝ` realizes the original circle predicate on every three-subset of `X`:

\[
\operatorname{color}(T)=r\iff\operatorname{OnCircleOfRadius}(T,r).
\]

`color_triple_eq_radius` proves

\[
\operatorname{color}(\{a,b,c\})=R(\kappa;t_a,t_b,t_c).
\]

It verifies the original triple's subset and cardinality conditions before using that realization premise. The proof supplies `color {a,b,c}` to the exact radius equivalence. It neither chooses another coloring nor assumes that an arbitrary independently defined coloring matches the original one. This is the intended interface for later count identities using one fixed radius witness.

## 5. Instantiate actual whole-set normalization only with its cover

`parameters_of_fan_cover` calls the accepted `normalize_of_fan_cover` with the original general-position predicate, an actual four-subset `Q ⊆ X`, an external supporting apex, and the explicit condition

\[
\forall x\in X,\qquad x\in Q\ \lor\ \operatorname{cycP}(x,Q).
\]

The conclusion keeps one `e` and one nonzero `κ` for all points, the product equation, all parameter nonzero conditions, parameter injectivity, parameter-image cardinality, and the original triple-radius equivalence. The same `e` is used everywhere.

This wrapper does not infer the full cover from one supported four-set, a large aggregate incidence count, general position alone, or the presence of two dense fibers. A later argument must establish that cover or supply normalization of the particular finite subset it uses. The core transfer lemmas can already be applied to the supported set supplied by `normalize_fan_support`, without claiming that it contains every point of `X`.

## Independent specifications and report requests

The five guards expose, respectively:

1. The actual circle centers and distance equalities on both sides of the isometry.
2. The literal nonzero first coordinates, division formula, injectivity, finite-image cardinality, and explicit `WithLp.toLp 2 ![t, κ/t]` image.
3. The actual center/distance predicate and fully expanded square-root radius expression for three distinct original points.
4. That same expanded expression for the same supplied coloring under its fully expanded geometric realization premise.
5. The fully expanded original four-circle support and cover predicates, together with the coordinate conclusions and full original-radius formula.

No counted filters are introduced at these specification boundaries. The source uses scoped classical instances without local overrides.

The expected root-qualified reports are:

~~~text
W08ConicRadius.onCircle_iff
W08ConicNormalization.normalize_of_fan_cover
W08ConicTransfer.onCircle_image_iff
W08ConicTransfer.hasDistinct_of_image
W08ConicTransfer.parameter_ne_zero
W08ConicTransfer.point_eq
W08ConicTransfer.parameter_injOn
W08ConicTransfer.parameter_image
W08ConicTransfer.onCircle_triple_iff
W08ConicTransfer.color_triple_eq_radius
W08ConicTransfer.parameters_of_fan_cover
W08ConicTransferGuards.isometry_circle_explicit
W08ConicTransferGuards.parameters_explicit
W08ConicTransferGuards.original_radius_explicit
W08ConicTransferGuards.same_color_explicit
W08ConicTransferGuards.fan_cover_explicit
~~~

The original public predicate definitions were read directly from pinned Formal Conjectures [827.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/827.lean), Git blob `d584be1ac4aba727d5bca08c2136e30c3f60a3ef`. Its unrelated catalogue placeholders are not used as proof dependencies. The actual report gate must reject any recovery or other unapproved dependency in this new module.

The exact pinned API checks also covered affine-isometry injectivity, its inverse, and metric preservation in [Affine/Isometry.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Affine/Isometry.lean), and finite-image congruence, injectivity, subset preservation, and composition in [Finset/Image.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Image.lean), together with the image-cardinality API in [Finset/Card.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Card.lean).

These source/API checks and the mathematical derivation prepared the actual compilation. They are not themselves kernel evidence or a resolution of the remaining common-conic/global-compatibility hypotheses; the distinct actual acceptance evidence is recorded below.

## Bounded independent source review

An independent read-only review of exact source SHA-256 `74af0b8d29d9e91fcf96d1a337e3c1036a5de6a44f099d4394bcbbfe33f01094` found no concrete mathematical, interface, or expanded-guard blocker. It checked both directions of actual circle transport at the same radius, the original distinct-circumradius pullback, the finite image/cardinality arguments, nonzero and distinct canonical parameters, all hypotheses at the imported exact-radius theorem, retention of the supplied coloring, and the explicit whole-set fan-cover premise. It also checked `image_congr`, `image_subset_image`, and `image_injective` directly in pinned Mathlib `Image.lean`, Git blob `1d13014ff477693433a581557008801edd1787f3`.

The review made no source edit. The later actual failure, targeted repair, and full acceptance below supersede that source-only status. The review itself was never treated as a substitute for successful compilation and all requested reports.

## Actual run-nineteen diagnostic and exact bounded repair

[Hosted run `46380077252`](https://github.com/tharunekam/open-math-agents/actions/runs/46380077252), review commit `23cf290d075900b707267a3a2ca66c255e0cb8af`, job `141716811880`, invoked exact source SHA-256 `74af0b8d29d9e91fcf96d1a337e3c1036a5de6a44f099d4394bcbbfe33f01094`. Its complete Transfer log was independently read. It contains exactly two errors, at lines 128 and 129: the namespaced constant `Finset.insert` does not exist in the pinned runtime. Both sites are the insertion function passed to `congrArg₂` in the finite triple-image identity.

The repair replaces each occurrence with the explicitly typed actual insertion function:

~~~lean
fun (p : ℝ²) (T : Finset ℝ²) => insert p T
~~~

These are exactly two textual replacements. The mathematical congruence argument, all theorem statements, all guard bodies, and all sixteen report commands are unchanged. An exact comparison against the artifact source verified that applying only those replacements reproduces the current candidate and that the entire guard/report suffix is byte-identical.

| Evidence | Exact value |
|---|---|
| Failed source SHA-256 | `74af0b8d29d9e91fcf96d1a337e3c1036a5de6a44f099d4394bcbbfe33f01094` |
| Complete log SHA-256 | `2ec4040ebc2c18d9007dd7d89b86d119e996007181a03018ddc544851fa6b635` |
| Repaired source SHA-256 | `33dbdc6ed8099e646182a38dced9b7ae3ae4d883db999e3f3ab2c24e2ec7cdda` |
| Hosted artifact | `15358024166` |
| Artifact ZIP SHA-256 | `7fc9ccd33f7c58c5bde5e18bcfd19c412188400d58e0800619a38d5ae450a4f6` |
| Artifact ZIP size | 5,061,254 bytes |

Ten of this failed invocation's requested reports contained only the allowed standard axioms. Six reports depending on the failed triple-image proof included the elaboration recovery axiom `sorryAx`, so the module was correctly rejected. None of the partial reports establishes whole-module acceptance. The three earlier dependency modules passed their 34 reports, and the two original geometry probes passed; the coordinator independently reconciled their actual evidence and all artifact bindings.

The complete log and failed-source hashes were independently recomputed, and the artifact source was matched to the pre-repair repository file before editing. The repaired candidate passed the same declaration-pattern preflight; its subsequent whole-file acceptance is recorded next.

## Actual run-twenty-one acceptance

[Hosted run `46384107500`](https://github.com/tharunekam/open-math-agents/actions/runs/46384107500), review commit `67c3100541795525094ce286b7a824619a1e532a`, job `141731716406`, accepted the exact repaired source. The Transfer invocation exited with code 0 in 4.329 seconds. Its full log contains exactly the sixteen requested allowed-dependency reports, with no compiler error or recovery axiom.

| Evidence | Exact value |
|---|---|
| Accepted source SHA-256 | `33dbdc6ed8099e646182a38dced9b7ae3ae4d883db999e3f3ab2c24e2ec7cdda` |
| Complete log SHA-256 | `4a64839c0b2f66565e8a98511deca01e29287bdbfc0e5c98df8d81346566bc47` |
| Compiled module SHA-256 | `2e799677e44a2443babaf4c37e02323e21d1f98d313af3f203840ad66489fb2e` |
| Compiled module size | 168,536 bytes |
| Hosted artifact | `15359254607` |
| Artifact ZIP SHA-256 | `821d622d0855f1c7a15b8cb4aeb4f9955ab74bcc6efb031c9639c65c81f5d440` |
| Artifact ZIP size | 5,117,960 bytes |

The complete log, source, and compiled-module hashes were independently recomputed from the extracted artifact; its accepted source bytes match the current repository file exactly. The actual checks record has `status: kernel_checked`, `exit_code: 0`, and precisely the expected sixteen declaration reports. The coordinator also reconciled the run/request/environment bindings, all four module source/log/output records, two original dependency source blobs, and two original probes. The full profile accepted four modules and fifty helper reports.

This is acceptance of the recorded conditional geometry helpers. The receipt retains `official_checked: false`, `catalog_obligation_closed: false`, and `new_submission: false`. Independent reconciliation of the actual hosted evidence is not a claim that a second compiler invocation was performed locally.
