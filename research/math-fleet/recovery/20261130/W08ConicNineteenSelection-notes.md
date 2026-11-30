# Nineteen signed parameters supply a direct or reciprocal seven-family

## Status and frozen candidate

**Update: this exact module passed the hosted kernel check in pass 22, with all six reports accepted.** The overall three-module run failed on the separate parameter-ordering module, so this is a successful module result within a failed batch. Exact evidence and that distinction are recorded at the end of this note. The earlier preflight and next-action sections describe the initial uncompiled state.

- Source SHA-256: `00ca25696ab60e28dbc0811c896356e41ded24b1396fc18d1469c11db871b091`.
- Source size: 12,457 bytes, 259 lines.
- Imports: `Mathlib`, then `W08ConicSelection`.
- Exact local dependency: `W08ConicSelection.lean`, SHA-256 `58a86df071c51cd9a6288447d1bbdcc8b1596cbd20bc233d89432265f40131b0`. It subsequently passed in pass 20 and was recompiled unchanged, successfully, in pass 22 before this module.
- Reports: three mathematical declarations and three independently expanded guards.

This module proves a scalar selector. It introduces no circle predicate, radius coloring, conic normalization, general-position assumption, or geometric cardinality conclusion. The explicit four-product exclusion is an input whose geometric derivation belongs to the separate adapter.

## Provenance and dependency pins

The surrounding strategy is credited to the same-fork conic continuation:

- [SEVEN_ON_A_HYPERBOLA.md at project commit 4a70269a65ca7e854b93d099f917d0bc956a30c7](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md).
- Exact document Git blob: `cb0f83081cbb4777e828a545c96b1a740669f117`.

The recovery discussion supplied the nineteen-parameter even-index and antipodal-replacement argument. The present source is a new isolated Lean implementation. It uses the previous selector as an imported mathematical dependency and retains the full scale `κ`; it does not copy or claim an existing complete geometric proof.

| Dependency | Exact revision |
|---|---|
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean 4.33.1 | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Formal-conjectures environment | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |

The intended check is a normal Mathlib foundation graph; no original geometric reduction is imported. The positive-division and inverse comparison APIs come from the same pinned Mathlib ordered group-with-zero source used by `W08ConicSelection`.

## Exact final statement

The final theorem is

```text
W08ConicNineteenSelection.seven_selection
```

Its arguments, in order, are:

1. `κ : ℝ`.
2. `t : Fin 19 → ℝ`.
3. `hk : κ ≠ 0`.
4. `hinj : Function.Injective t`.
5. `hnz : ∀ i, t i ≠ 0`.
6. `hmono : Monotone (fun i => t i ^ 2)`.
7. `noProduct`: for every four pairwise-distinct labels `a,b,c,d : Fin 19`, the raw product `t a * t b * t c * t d` is unequal to `κ ^ 2`.

All six label disequalities are explicit in `noProduct`. The hypothesis does not exclude negative products `−κ²`, nor does it assert that magnitudes are globally distinct.

The conclusion is an actual injective label map `f : Fin 7 → Fin 19` such that either

\[
\sigma_i=\frac{t_{f(i)}^2}{|\kappa|}
\]

or its pointwise reciprocal family is positive, strictly increasing, and has product greater than one on every four distinct labels. In the imported notation, this is

```text
∃ f : Fin 7 → Fin 19, Function.Injective f ∧
  (GoodSeven (fun i => t (f i) ^ 2 / |κ|) ∨
   GoodSeven (fun i => (t (f i) ^ 2 / |κ|)⁻¹))
```

The theorem does not assume the existence of that selection, a scalar rainbow conclusion, or a geometric normalization. Its ordering premise concerns the raw squares and permits adjacent ties.

## Proof structure

### 1. Square fibers have at most two raw parameters

For distinct labels `i,j`, injectivity of `t` and equality of their squares imply

\[
t_i=-t_j.
\]

The private lemma factors the difference of squares. The equal-value factor is ruled out by raw injectivity; the other factor gives the antipodal equality.

Consequently, three distinct raw labels cannot have the same square. If `i+2 ≤ j` in the label order and the two endpoint squares were equal, weak monotonicity would force the square at `i+1` to equal them too. Both later raw values would then be the negative of the first and hence equal to each other, contradicting injectivity.

This proves strict square increase across every label gap of at least two. It uses no geometric condition and does not need the raw nonzero hypothesis.

### 2. The even-indexed ten-family is strictly increasing

The public theorem

```text
even_normalized_strictMono
```

defines the fixed map

\[
\operatorname{evenTen}(i)=2i,\qquad i\in\operatorname{Fin}(10),
\]

and proves strict increase of

\[
\rho_i=\frac{t_{2i}^2}{|\kappa|}.
\]

Every distinct increasing pair of even indices has a gap of at least two, and the denominator is positive. In the final theorem, the raw nonzero hypothesis separately gives positivity of every normalized square.

### 3. Try the two explicit seven-selections from those ten values

The final proof first tests the two families from `W08ConicSelection`:

- Direct: the seven even-indexed values whose ten-family labels are `i+3`.
- Reciprocal: the reciprocals whose ten-family labels are `6-i`.

If either four-product predicate holds, its positivity and strict order follow from the already proved ten-family order and the explicit index map. The proof returns the corresponding composite `Fin 7 → Fin 19` map immediately.

Injectivity of the returned label map is proved from strict monotonicity of its selected scalar family: equal raw labels would force equal selected values.

### 4. Both failures force a normalized middle product equal to one

If both tests fail, the imported `ten_middle_product` theorem gives

\[
\frac{t_6^2}{|\kappa|}
\frac{t_8^2}{|\kappa|}
\frac{t_{10}^2}{|\kappa|}
\frac{t_{12}^2}{|\kappa|}=1.
\]

Clearing the nonzero denominator and using `|κ|² = κ²` yields

\[
(t_6t_8t_{10}t_{12})^2=(\kappa^2)^2.
\]

Factoring the difference of these two squares proves that the raw product is `κ²` or `−κ²`. The supplied four-distinct-label exclusion rules out `κ²`, so the raw product must be `−κ²`.

Keeping this scale matters: no rescaling of the raw parameters by a square root is introduced, and the product is not incorrectly replaced by `±1`.

### 5. The middle boundary forces two strict adjacent gaps

The public theorem

```text
middle_boundary_gap
```

proves

\[
t_6^2<t_7^2<t_8^2.
\]

If `t₇² = t₆²`, raw injectivity forces `t₇ = −t₆`. Replacing label 6 by label 7 changes the negative middle product into

\[
t_7t_8t_{10}t_{12}=\kappa^2,
\]

contradicting `noProduct` for the four distinct labels `(7,8,10,12)`.

If `t₇² = t₈²`, the same argument gives `t₇ = −t₈` and the forbidden product on `(6,7,10,12)`.

Weak square monotonicity already gives the two nonstrict inequalities, so excluding equality proves both strict gaps. This narrow statement supplies exactly what the next selection needs; no larger singleton classification is introduced.

### 6. Insert raw index seven into the even-indexed sequence

The fixed eleven-index sequence is

```text
0, 2, 4, 6, 7, 8, 10, 12, 14, 16, 18
```

For every increasing pair of eleven-label indices, either the corresponding raw gap is at least two, or the pair is exactly one of the two new adjacent pairs `(6,7)` and `(7,8)`. A closed ordinary Lean `decide` certificate states this finite classification.

The gap-of-two theorem and `middle_boundary_gap` therefore make this eleven-family strictly increasing. It is positive because all raw parameters are nonzero. The imported `eleven_selection` theorem supplies the final direct or reciprocal seven-family, and the final composite label map is again proved injective.

## Source checks and independently expanded guards

The source preflight found exactly the two intended imports, six root-qualified report commands, and no prohibited proof or evaluation token. No checker, workflow, active request, worker branch, claim, lease, or control state was changed by this task.

An independent finite index audit checked all 45 increasing pairs of the ten even indices and all 55 increasing pairs of the inserted eleven indices. Every even pair has gap at least two. Every inserted pair has gap at least two except exactly the two classified adjacent pairs. This audit checks the finite specification; it does not replace the pending Lean evaluation.

An independent agent read the entire frozen source and the Selection dependency. The review found no concrete mathematical, index, type-interface, or guard blocker. It checked the retained `±κ²` scale, the two concrete antipodal replacements, impossibility of three distinct raw values sharing a square, both exceptional inserted gaps, and the use of scalar strict monotonicity to prove the final label map injective. The review did not claim elaboration or kernel acceptance.

The expanded guards retain all hypotheses and expose:

- The literal `2*i.val` even-index map and the normalized square inequalities.
- The full raw four-product exclusion and the actual normalized middle equality.
- The actual selected map, its injectivity, and both fully expanded positive, strict-order, arbitrary-four-product conclusions.

The exact six reports are:

```text
W08ConicNineteenSelection.even_normalized_strictMono
W08ConicNineteenSelection.middle_boundary_gap
W08ConicNineteenSelection.seven_selection
W08ConicNineteenSelectionGuards.even_order_explicit
W08ConicNineteenSelectionGuards.middle_gap_explicit
W08ConicNineteenSelectionGuards.seven_selection_explicit
```

## Integration boundary and next action

The immediate next action is a fresh hosted check with the exact Selection dependency. This fits the existing foundation graph together with an independently owned parameter-ordering adapter. Acceptance must include both the source and output hashes and all six allowed dependency reports.

The eventual geometric adapter must derive `noProduct` from actual circle geometry and general position. It must also provide the ordered raw enumeration, then use the accepted seven-label scalar certificate, reciprocal invariance, scale identity, and original radius transfer to obtain a geometric rainbow-five conclusion. Those steps are separate from this selector and are not asserted here.

## Pass 22: actual module acceptance, separate ordering failure

The exact source above passed in [run 46384340767](https://github.com/tharunekam/open-math-agents/actions/runs/46384340767), job `141733349848`, at review commit `ff745c623189203ce5c2ea924287e5e76d33d1a4`, attempt 1.

The run compiled Selection unchanged and accepted its eight reports, then compiled this selector and accepted all six reports. The separately requested `W08OrderedParameters` module failed at one image-simplification proof site. Consequently, the overall result remains `failed_or_incomplete`; none of the failed batch or pending geometric consumers is described as accepted here.

The receipt identifies artifact `15360344092`, 276,171 bytes, ZIP SHA256 `a7f6f2e950c3e3508596f6a11148832c07a07c0d38b0ff1f0ea7825953d2ea5e`. The complete selector log, source, compiled output, check record, prepared request binding, compiler environment, and receipt were read. Source, compiled output, and log digests were independently recomputed, and the extracted source matches the unchanged local Lean file byte-for-byte.

| Item | Observed result |
|---|---|
| Source and audit SHA256 | `00ca25696ab60e28dbc0811c896356e41ded24b1396fc18d1469c11db871b091` |
| Module status | `kernel_checked` |
| Lean exit / timeout / elapsed | `0` / `false` / `4.180 s` |
| Required reports accepted | `6`, including all three expanded guards |
| Compiled `.olean` SHA256 | `9be777a77057e9ec23923d993caf70107f564b1e397d8fd0c627d58630255868` |
| Complete log SHA256 | `59118afe813871fc227e819b7c8137ddfd8c97c5c0f39519bdf271f34ad934a9` |
| Prepared request evidence SHA256 | `2eb144bb8953286a4ea80e22b19f9b87538dc9f986cff6da5c87815f25139d33` |
| Compiler environment SHA256 | `58a420848bd2befb0f5b7c4282c3bef8b6d2ffa92ae4bf2dab769d5d31b5f415` |

Each of the six required declarations reported exactly `propext`, `Classical.choice`, and `Quot.sound`. The complete log has two related style-only warnings about the final `ring` at source line 80: denominator clearing already solved that identity. There were no selector elaboration errors.

This establishes the three stated scalar lemmas, their expanded guards, and the closed finite index computation under the pinned Lean/Mathlib runtime. It does not establish the separate ordering adapter, the conic geometry composition, a catalogue obligation, or an independent kernel invocation outside the hosted run. No selector source repair was needed. Its original `UNCOMPILED` source comment remains untouched to preserve the accepted bytes; this appended evidence records the later status.
