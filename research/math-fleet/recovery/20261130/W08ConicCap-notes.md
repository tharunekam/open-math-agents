# An actual nineteen-point rectangular-conic theorem

## Status and primitive statement

`W08ConicCap.lean` is **kernel checked in integrated pass23**. Its accepted bytes remain 334 lines, 16,904 bytes, SHA-256 `57caf3133008088a7cd16e7b44cafae9f565c7b046503d66cd08f72c3abc5111`. All twelve requested reports were accepted and a fresh compiled module was emitted. Two earlier independent read-only reviews, covering disjoint finite/scalar and geometric/integration portions, found no concrete blocker. The actual source, log and compiled-output evidence is appended below; no Lean source bytes were changed after acceptance.

The main theorem, `nineteen_on_normalized`, has only these primitive inputs:

- Finite original point sets `S ⊆ X`.
- The original `EuclideanGeometry.InGeneralPosition (X : Set ℝ²)` predicate.
- `S.card = 19`.
- A supplied affine isometry equivalence `e : ℝ² ≃ᵃⁱ[ℝ] ℝ²`.
- A real `κ ≠ 0` and the actual pointwise equation `(e p) 0 * (e p) 1 = κ` for every `p ∈ S`.

It concludes

~~~lean
∃ Y ⊆ S, Y.card = 5 ∧ Erdos827.HasDistinctCircumradii Y
~~~

The main statement does not assume scalar realization, coordinate injectivity, a forbidden four-product, any selected seven-label family, or a rainbow conclusion. Those intermediate facts are derived from the primitive inputs and the imported proved interfaces.

The second main result, `normalized_card_le_eighteen`, keeps the same actual normalization and general-position inputs, explicitly assumes there is no rainbow five-subset of `S`, and concludes `S.card ≤ 18`. Neither theorem asserts that all of an arbitrary configuration lies on one conic. No full-fan cover is inferred, and no catalogue target is declared complete.

## Exact dependency graph and scope

The direct imports are:

~~~text
W08ConicTransfer
W08ConicScale
W08ConicSeven
W08ConicNineteenSelection
W08OrderedParameters
~~~

Their transitive local graph includes the actual Radius and Normalization helpers, HyperbolaSupport, ConicOrder, SevenOrder, and ConicSelection. The existing original geometry setup needs only the same pinned root `R1` and `R1.H3.R1` reductions. This integration does not add an original proof-module import or an `OMA.solution` dependency.

All local dependencies were checked together in the successful thirteen-module pass23 graph. Transfer's earlier run nineteen diagnosed two nonexistent names in its image-congruence proof; its narrow replacement, source SHA-256 `33dbdc6ed8099e646182a38dced9b7ae3ae4d883db999e3f3ab2c24e2ec7cdda`, preserved its entire public interface and passed run21 before being checked again here. OrderedParameters' separate finite-image repair also passed in this integrated run. The actual fresh dependency checks, rather than the favorable source reviews, establish this integration's acceptance.

The scalar conic strategy is credited to this same fork's [SEVEN_ON_A_HYPERBOLA.md](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md), checkpoint `4a70269a65ca7e854b93d099f917d0bc956a30c7`, Git blob `cb0f83081cbb4777e828a545c96b1a740669f117`. The finite seven-label certificate and its original credits remain in SevenOrder; this file imports its checked interface through ConicSeven. The new work here is the complete derivation of its scalar inputs from the actual geometry and the return from its finite distinct-value output to the original five-point predicate.

## 1. Derive the positive four-product exclusion from actual general position

For an original point `p ∈ S`, the accepted parameter facts give

\[
t_p=(e(p))_0\ne0,
\qquad e(p)=\left(t_p,\frac{\kappa}{t_p}\right).
\]

Suppose four distinct original points `a,b,c,d ∈ S` had

\[
t_a t_b t_c t_d=\kappa^2.
\]

`W08ConicRadius.four_onCircle_of_product` then supplies an actual common circle for their four canonical normalized points. The point identities identify those canonical points with `e(a),e(b),e(c),e(d)`. Transfer carries that same circle radius back under the same affine isometry to the four original points.

The proof then applies the original no-four-concyclic component of `gp`, using the actual four-point subset of `X`, all six pairwise disequalities, and the actual center/distance witness. This is a contradiction. The public lemma `coordinate_four_product_ne` records exactly this implication.

Only the positive product `κ²` is excluded. No step incorrectly excludes the negative product `-κ²`; the signed nineteen-parameter selector explicitly handles that alternative by its antipodal-replacement argument.

## 2. Order every actual parameter and recover the original points

The finite image

\[
R=\{(e(p))_0:p\in S\}
\]

has cardinality 19 by Transfer's coordinate injectivity and finite-image theorem. OrderedParameters supplies an injective enumeration `t : Fin 19 → ℝ` whose image is exactly `R` and whose squared values are weakly increasing. Equal squares remain allowed; distinct antipodal values are not merged.

All enumerated values are nonzero because they belong to the actual parameter image. Define the corresponding original-point enumeration by

\[
p_i=e^{-1}\left(t_i,\frac{\kappa}{t_i}\right).
\]

For each `t_i ∈ R`, the image-membership witness gives an original point `q ∈ S` with that first coordinate. The normalized-point identity proves `p_i=q`, so every reconstructed point is an actual member of `S`. The point map is injective as a composition of the parameter injection, canonical curve injection, and inverse isometry. Its normalized first coordinate is exactly `t_i`.

Applying the geometric four-product exclusion to these reconstructed points yields the precise `noProduct` premise needed by `W08ConicNineteenSelection.seven_selection`. It is derived inside the main proof, not inserted into its statement.

## 3. Select seven scalar values and retain reciprocal equivalence

The signed selector supplies an injective map `f : Fin 7 → Fin 19` and one of two complete seven-value hypotheses:

\[
v_i=\frac{t_{f(i)}^2}{|\kappa|}
\quad\text{or}\quad v_i^{-1}.
\]

The selected family is positive, strictly increasing, and every product at four distinct labels is strictly greater than one. This is exactly the input of ConicSeven. Its conclusion selects five increasing labels with ten pairwise distinct `Phi` values.

The reciprocal branch is transported back to the direct values using the explicitly proved identity

\[
\Phi(A^{-1},B^{-1},C^{-1})=\Phi(A,B,C),
\]

where

\[
\Phi(A,B,C)=ABC+\frac1{ABC}+A+\frac1A+B+\frac1B+C+\frac1C.
\]

The identity follows by expanding inverse products and rearranging terms. It even holds with zero scalar inputs under the field's inverse convention, although the selected inputs here are positive. The proof does not assume reciprocal invariance of an independently chosen coloring or of the original geometry.

The five selected labels are packaged as an injective `Fin 5 → Fin 7` map. Composing all label maps with the actual parameter enumeration produces five distinct original points.

## 4. Convert the ten-value list to every actual geometric triple

The private finite adapter explicitly lists all ten three-subsets of `Fin 5`:

~~~text
012, 013, 014, 023, 024, 034, 123, 124, 134, 234.
~~~

A closed ordinary `decide` proof verifies that a finite subset of `Fin 5` belongs to this list if and only if its cardinality is three. The certificate quantifies over all 32 finite subsets; it is independent of the real parameters and geometry. No native computation shortcut is used.

For a finite label set `T`, define the symmetric scalar expression

\[
V(T)=\prod_{i\in T}v_i+\frac1{\prod_{i\in T}v_i}
  +\sum_{i\in T}\left(v_i+\frac1{v_i}\right).
\]

On a three-element label set this is exactly the corresponding `Phi` expression. Thus the ten-value conclusion is `Nodup` of the list mapped by `V`. Pinned Mathlib's `List.inj_on_of_nodup_map` makes `V` injective on all ten three-subsets.

For each actual circle witness on the image of any three-subset `T`, the proof moves that witness forward through `e`, invokes the exact original circle/radius equivalence on the normalized points, squares the resulting actual radius, and uses ConicScale. It derives

\[
r^2=\frac{|\kappa|}{4}\,V(T).
\]

The displayed scale is nonzero. Consequently two actual triangles lying on circles of the same radius must have equal `V` values. No sign assumption on an arbitrary radius witness is omitted: the original exact circle theorem already identifies it with the actual nonnegative radius, and the collision argument only needs equality of the same squared value and nonzero scale.

To cover arbitrary triples of the five-point geometric image, the proof pulls each back to a finite subset of `Fin 5` using membership in the actual point map. Injectivity of that map proves both exact image equality and preservation of cardinality three. These pullbacks therefore belong to the enumerated ten-list. Injectivity of `V` makes two equal-radius pullbacks identical, hence makes their original image triangles identical. That contradicts the distinct-triple premise in the original `HasDistinctCircumradii` definition.

This step proves the original geometric predicate for every triple, rather than asserting that an ordered list of ten numbers is automatically a geometric rainbow.

## 5. The explicit cardinality corollary

If a normalized subset `S` had more than 18 points, `Finset.exists_subset_card_eq` would select an actual nineteen-subset `T ⊆ S`. The same supplied isometry and product equation restrict to `T`; the original general position remains on the same ambient `X`. The main theorem produces a five-subset of `T`, and hence of `S`, with the original distinct-circumradius property.

This contradicts the corollary's explicit no-rainbow hypothesis on `S`. It proves the cap only for the subset covered by the supplied normalization. Applying it to a fan-support set or an entire configuration requires the respective original normalization/support/cover hypotheses to be proved separately.

## Statements, guards, and reports

The three public mathematical declarations are `coordinate_four_product_ne`, `nineteen_on_normalized`, and `normalized_card_le_eighteen`. Their three guards preserve the primitive normalization and original general position. The nineteen-point and cap guards fully expand the original distinct-triple condition and both actual center/distance circle predicates.

The twelve expected reports are:

~~~text
W08ConicRadius.four_onCircle_of_product
W08ConicTransfer.onCircle_image_iff
W08ConicScale.squared_radius_eq_scaled_phi
W08ConicSeven.exists_five_phi_nodup
W08ConicNineteenSelection.seven_selection
W08OrderedParameters.exists_nineteen
W08ConicCap.coordinate_four_product_ne
W08ConicCap.nineteen_on_normalized
W08ConicCap.normalized_card_le_eighteen
W08ConicCapGuards.positive_four_product_excluded_explicit
W08ConicCapGuards.nineteen_explicit
W08ConicCapGuards.card_cap_explicit
~~~

The finite and predicate APIs were checked against Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, notably [List/Nodup.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/List/Nodup.lean) and [Finset/Card.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Card.lean), and the original predicates in Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, [827.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/827.lean). No unrelated catalogue placeholder is used as a proof premise.

## Bounded independent review

One reviewer checked the entire private finite/scalar bridge, including the ten-list completeness, reciprocal identity, exact radius scale, original circle transport direction, nonzero cancellation, and the precise pinned Nodup-map and card-three APIs. A separate reviewer checked the geometric four-product exclusion, actual point reconstruction, finite ordering interface, exact nineteen-selector binder order, composite injections, subset/cardinality conclusion, cap restriction, and all expanded guards. Both reviewed exact source `57caf3133008088a7cd16e7b44cafae9f565c7b046503d66cd08f72c3abc5111`, found no concrete blocker, and made no edits.

The source passed the conservative declaration-pattern check with twelve unique report requests. The subsequent complete hosted success supplied fresh dependency outputs, an emitted compiled module, exact source binding and all allowed reports. The accepted theorem is the stated conditional conic result; it does not declare the full catalogue problem complete.

## Actual pass23 success

The exact source passed [run 46388512675](https://github.com/tharunekam/open-math-agents/actions/runs/46388512675), job `141746339671`, at review commit `1d60f0180082d4f2be63d159f106a06c888b8073`. The complete integrated result is `kernel_checked`: thirteen modules, 122 requested reports, and both original geometric dependency probes passed, with no recorded faults.

The preserved artifact is `15362746349`; its archive is 6,574,136 bytes with SHA-256 `b380b1f2ed8617e5e95aa264fb3a0e450d7a62a54d0506f43904a55e7156caaa`. The coordinator verified the archive and run bindings. This module's source, complete log and fresh compiled output were independently read and rehashed from the extracted artifact; the artifact source is byte-for-byte identical to the frozen repository source.

| Record | Exact value |
|---|---|
| Source SHA-256 | `57caf3133008088a7cd16e7b44cafae9f565c7b046503d66cd08f72c3abc5111` |
| Complete log SHA-256 | `641604fbb0d8bb019fedf759083d88b8d18ad0b05c740590fb25dea707333243` |
| Compiled `.olean` SHA-256 | `24adfcf7750b19a2bd5deb52b6633642d36f70fb81a797b86d522a01fbeb8351` |
| Compiled output size | 830,552 bytes |
| Compiler result | Exit `0`, no timeout, 6.281 seconds |
| Accepted reports | 12 |
| Prepared graph SHA-256 | `c43e54b606ffbd05803902f5d1b8d9eda1da407ebbc56c9c9a5d21a52a8ca4bf` |
| Runtime environment SHA-256 | `b803ceca2153eec7ca759180080c44ad7f1416560bcd3a1b308028159a98ccf3` |
| Geometry setup SHA-256 | `2794de2a99a15d3d3fb16c6caf20094d6aea3fb0a8887582658fc043ec3363aa` |

Every requested declaration reports only `propext`, `Classical.choice`, and `Quot.sound`; no recovery or additional axiom appears. The actual runtime was Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with pinned Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The frozen Lean source was not edited for this evidence update; its historical pre-check comment remains part of the accepted byte sequence.

Acceptance is for the stated helper theorems and their expanded guards. The final result explicitly retains `official_checked: false`, `catalog_obligation_closed: false`, and `new_submission: false`; this run neither invokes the catalogue checker nor claims closure of the full problem.
