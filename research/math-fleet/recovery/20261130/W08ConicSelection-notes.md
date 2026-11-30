# Direct and reciprocal selection from ten or eleven parameters

## Status and exact source

**Update: the exact source below passed the hosted kernel check in pass 20, with all eight reports accepted.** The complete success evidence is appended at the end of this note. Earlier source checks, review, and next-gate wording record the initial precompile state.

- Source SHA-256: `58a86df071c51cd9a6288447d1bbdcc8b1596cbd20bc233d89432265f40131b0`.
- Source size: 13,180 bytes, 303 lines.
- Imports: `Mathlib` only. There are no local helper imports.
- Public reports: four mathematical declarations and four independently expanded guards.
- Mathematical scope: selection of positive real parameters. This file states no conic normalization, radius realization, rainbow-five conclusion, or geometric cardinality bound.

The file is isolated under the existing recovery directory in `tharunekam/open-math-agents`. It changes no active worker claim, lease, control state, canonical catalogue target, or existing accepted proof source.

## Source and dependency provenance

The surrounding conic strategy comes from the same-fork continuation:

- [SEVEN_ON_A_HYPERBOLA.md at project commit 4a70269a65ca7e854b93d099f917d0bc956a30c7](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md).
- Exact document Git blob: `cb0f83081cbb4777e828a545c96b1a740669f117`.

The present implementation is new scalar selection work following that strategy. It does not copy an existing complete Lean theorem. Its finite sorting adapter, explicit eleven-parameter alternatives, ten-parameter boundary, and expanded guards were written for this isolated recovery lane.

The intended runtime is the already pinned dependency stack:

| Dependency | Exact revision |
|---|---|
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Formal-conjectures environment | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |

Only Mathlib is imported by this module. The geometry environment and original Erdos predicates are not needed to check its statements.

Relevant primary APIs were read at the Mathlib pin:

- [List products and permutations](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/BigOperators/Group/List/Basic.lean), blob `525adfce9ad64922cf64efad06d518341695f3e0`. `List.Perm.prod_eq` transports the product after the finite sorting certificate is mapped through the real parameter function.
- [Ordered group-with-zero inverse inequalities](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Order/GroupWithZero/Basic.lean), blob `1003ca665170b581f1d63bb09a6245aea0d445d1`. The source uses the positive-input forms `inv_pos`, `inv_lt_inv₀`, `one_lt_inv₀`, and `inv_le_one₀`.

## Exact mathematical interface

For a seven-label family `σ : Fin 7 → ℝ`, the predicate `FourAbove σ` means

\[
\forall a,b,c,d\in\operatorname{Fin}(7),\quad
a,b,c,d\text{ pairwise distinct}
\Longrightarrow 1<\sigma_a\sigma_b\sigma_c\sigma_d.
\]

The six pairwise inequalities are explicit in the Lean definition. The labels need not be presented in increasing order.

`GoodSeven σ` is the conjunction of positivity of all seven parameters, strict increase with the label, and `FourAbove σ`.

### 1. `four_threshold_iff`

For any positive weakly increasing `σ`,

\[
\operatorname{FourAbove}(\sigma)
\quad\Longleftrightarrow\quad
1<\sigma_0\sigma_1\sigma_2\sigma_3.
\]

The reverse implication is not assumed for an arbitrary unordered quadruple. It is proved using an explicit finite sorting network and a product monotonicity argument. Weak monotonicity suffices here; later selection theorems supply strict monotonicity.

### 2. `eleven_selection`

Let `ρ : Fin 11 → ℝ` be strictly increasing and positive. The theorem supplies one of the following two explicitly indexed families:

\[
\sigma_i=\rho_{i+4},\qquad 0\le i<7,
\]

or

\[
\tau_i=\frac{1}{\rho_{6-i}},\qquad 0\le i<7.
\]

The conclusion is `GoodSeven σ ∨ GoodSeven τ`. Thus positivity, the direction of strict ordering, and all unordered four-distinct product thresholds are part of the result.

Write

\[
L=\rho_3\rho_4\rho_5\rho_6,
\qquad U=\rho_4\rho_5\rho_6\rho_7.
\]

The common factor `ρ₄ρ₅ρ₆` is positive and `ρ₃ < ρ₇`, so `L < U`. If `1 < U`, the largest seven parameters work. Otherwise `U ≤ 1`, whence `L < 1`. The first four values of the reciprocal family have product `L⁻¹ > 1`, so that family works.

The reciprocal family is strictly increasing because the indices `6-i` are strictly decreasing and inversion is strictly decreasing on positive reals. Both reversals are explicit in the proof.

### 3. `ten_middle_product`

Let `ρ : Fin 10 → ℝ` be strictly increasing and positive. Define

\[
\sigma_i=\rho_{i+3},\qquad
\tau_i=\frac1{\rho_{6-i}}.
\]

If both `FourAbove σ` and `FourAbove τ` fail, then

\[
\rho_3\rho_4\rho_5\rho_6=1.
\]

Here the two minimum-four products are `M` and `M⁻¹`, with

\[
M=\rho_3\rho_4\rho_5\rho_6>0.
\]

The direct failure yields `M ≤ 1`; the reciprocal failure yields `M⁻¹ ≤ 1`, hence `1 ≤ M`. The equality follows by antisymmetry.

Both failures are necessary premises. Absence of a qualifying direct selection alone cannot force the boundary: a strictly increasing family of sufficiently small positive values provides a counterexample to that stronger assertion.

### 4. `ten_middle_of_no_seven`

This wrapper assumes two separate universal exclusions:

1. For every injective map `ι : Fin 7 → Fin 10`, the raw values `ρ ∘ ι` fail `FourAbove`.
2. For every injective map `ι : Fin 7 → Fin 10`, the reciprocal values `i ↦ (ρ (ι i))⁻¹` fail `FourAbove`.

It instantiates those hypotheses with `i ↦ i+3` and `i ↦ 6-i`, respectively, then invokes `ten_middle_product`. The first map is strictly increasing; the second is strictly decreasing; both are injective.

This wrapper does not infer the reciprocal exclusion from the raw exclusion. Such an inference in the intended scalar-color application needs a separate reciprocal-invariance argument.

## Arbitrary-label sorting adapter

The private four-input network starts with the sorted pairs

\[
x=\min(a,b),\quad y=\max(a,b),\quad
z=\min(c,d),\quad w=\max(c,d).
\]

It returns

\[
\min(x,z),\quad
\min(\max(x,z),\min(y,w)),\quad
\max(\max(x,z),\min(y,w)),\quad
\max(y,w).
\]

A closed, ordinary Lean `decide` expression is intended to certify, for every pairwise-distinct four-tuple of `Fin 7`, that this output is a permutation of the input and that its four entries are at least `0,1,2,3`, respectively.

That finite certificate contains no real-number comparison. The subsequent proof maps its list permutation through `σ`, uses `List.Perm.prod_eq`, and multiplies four real inequalities with explicitly nonnegative factors. This separates finite label ordering from ordered-field reasoning.

An independent Python enumeration checked the exact network on every one of the 840 ordered, pairwise-distinct four-tuples from seven labels. For each case, the network output equaled Python's sorted input and its entries satisfied the four lower bounds. This validates the finite claim independently at the specification level; it is **not** a substitute for the pending Lean computation and kernel check.

## Expanded guards and required reports

The four guards independently expose the arbitrary-four predicate. The eleven-parameter guard spells out both Fin index maps; the ten-boundary guard spells out both selected families before stating their exclusions; the universal wrapper guard spells out both raw and reciprocal products under each injective selection.

There are no counted finite-set filters or hidden color choices in these guard boundaries. All positivity, ordering, distinctness, and reciprocal exclusions are retained.

The exact report list is:

```text
W08ConicSelection.four_threshold_iff
W08ConicSelection.eleven_selection
W08ConicSelection.ten_middle_product
W08ConicSelection.ten_middle_of_no_seven
W08ConicSelectionGuards.four_threshold_explicit
W08ConicSelectionGuards.eleven_selection_explicit
W08ConicSelectionGuards.ten_boundary_explicit
W08ConicSelectionGuards.ten_no_selection_explicit
```

Each command is root-qualified in the source. The source-level preflight found only the `Mathlib` import, exactly these eight report commands, and no prohibited proof or evaluation token. No local Lean executable was available, so neither elaboration nor dependency reports have been established yet.

An independent agent performed a bounded read-only review of the exact source hash above. That review found no concrete mathematical, Fin-index, product-orientation, or expanded-guard blocker. It specifically checked the list-permutation direction, the nonnegative factors in the product bound, the two reversed inequalities in the reciprocal selection, and preservation of both exclusions in the ten-parameter statements. This review did not evaluate the closed Lean certificate or establish compiler acceptance.

## Integration boundary and next action

This file fits the existing three-module Mathlib foundation profile together with the accepted `W08ConicOrder` dependency and the new `W08ConicScale` module. It does not require any change to the geometric dependency preparation graph.

The next action is to compile the exact source above in a fresh hosted run and inspect all eight reports. Any actual elaboration failure should be repaired at its reported site while preserving the mathematical statements and the independently expanded guards.

After acceptance, the direct or reciprocal family can be supplied to the already accepted `W08ConicSeven.exists_five_phi_nodup`. In the reciprocal branch, transfer back to the original values requires the separate algebraic identity

\[
\Phi(U^{-1},V^{-1},W^{-1})=\Phi(U,V,W).
\]

Neither that composition nor an eventual nineteen-parameter or geometric cardinality argument is claimed by this module.

## Pass 20: actual hosted kernel acceptance

The exact source passed in [run 46382232266](https://github.com/tharunekam/open-math-agents/actions/runs/46382232266), job `141726194458`, at review commit `adae57d93d3ade29966cfa28c8b52bbde7b6b58f`, attempt 1. The complete three-module batch accepted all 28 reports: Order's 12, Scale's eight, and this module's eight.

The artifact receipt identifies artifact `15359457118`, 565,173 bytes, ZIP SHA256 `0dd46b00e1fb49bd40ef66e891c991d90c0039d98aad3c4de516e3b8033b0257`. The extracted source, complete module log, compiled output, check record, stage manifests, and compiler environment were read and reconciled. The extracted source equals the unchanged local Lean source byte-for-byte.

| Item | Observed result |
|---|---|
| Source and audit SHA256 | `58a86df071c51cd9a6288447d1bbdcc8b1596cbd20bc233d89432265f40131b0` |
| Lean exit / timeout / elapsed | `0` / `false` / `11.668 s` |
| Required reports accepted | `8`, including all four expanded guards |
| Compiled `.olean` SHA256 | `2462427286048172afe730737a56c1acdd40bb9d36a7067e9de03d9c2bca28ff` |
| Complete log SHA256 | `b70bd84ba1b48c6a7b9185939084794ef68e28e5ff9347a4e56993dd7a4ca7a8` |
| Prepared request evidence SHA256 | `fd9afb7e8af706b08f3183e9a2722bec9a1dd17db3e03bb073177ae1dff284c9` |
| Compiler environment SHA256 | `4091ac5c43622d04c5615b97c4495651b76f424457f1024f27e137be293267fc` |

Every required declaration reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The complete log contains two related style-only warnings at the final `ring` in `inverse_four`: denominator clearing had already solved that goal, so the tactic was unused. There were no elaboration errors.

In particular, the ordinary closed sorting certificate, the arbitrary-four product adapter, both direct/reciprocal selection alternatives, and every expanded guard were actually elaborated and accepted. No source change was needed after the initial freeze. The acceptance remains scoped to these scalar theorems; it does not close a catalogue obligation or establish the separate nineteen-parameter or geometric composition. The original `UNCOMPILED` source comment remains unchanged to preserve the accepted bytes, and this evidence records the later status.
