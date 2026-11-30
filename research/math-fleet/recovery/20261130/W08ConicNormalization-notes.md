# Euclidean normalization of the actual fan conic

## Status and precise scope

`W08ConicNormalization.lean` is **kernel checked at its exact current bytes in hosted pass seventeen**. The accepted source is 339 lines, 15,490 bytes, SHA-256 `fe763fa7bfdc3b705ad315cc05e3d09c8d132e2bc77389fed885017adb53e9e6`. Its whole-file compiler invocation exited successfully, produced a fresh compiled module, and returned all nine expected reports with only `propext`, `Classical.choice`, and `Quot.sound`. The source was not edited after this acceptance. The earlier failed invocation and bounded repair remain documented below.

This module connects the actual conic produced by `OMA.FanHyperbola.on_hyp` and `label` to a normalized equation

\[
xy=\kappa,\qquad\kappa\ne0,
\]

under an **affine isometry of the Euclidean plane**. There is no rescaling of distances or circumradii. It also proves why the original nonzero-quadratic certificate can be strengthened to a nonzero product constant when at least five points in general position lie on the conic.

The actual fan-support result applies to a supported four-set and all its external fan apexes. Normalizing the whole configuration requires an explicit cover hypothesis: every point outside that same four-set must be its fan apex. The new source does not infer this cover from aggregate inequalities, a large number of dense pairs, or the existence of an arbitrary supported four-set. It does not establish a catalogue target or a rainbow-five theorem.

All project source used here is from `tharunekam/open-math-agents`. The only local helper import is `W08HyperbolaSupport`, alongside Mathlib. Frozen GeometryBridge, FanMultiplicity, Aggregate, NineteenSaturation, and worker/catalogue/control files remain unchanged.

## Exact original conic

The original H3 proof defines, for a center-sum vector \(M\in\mathbb R^2\),

\[
\begin{aligned}
\operatorname{sqx}(M,p)&=(4p_0-M_0)^2-(4p_1-M_1)^2,\\
\operatorname{sqy}(M,p)&=2(4p_0-M_0)(4p_1-M_1).
\end{aligned}
\]

`colz M a x y` is the signed collinearity determinant of the three transformed points `(sqx,sqy)`. For two transformed points \(U=(U_0,U_1)\) and \(W=(W_0,W_1)\), the original coefficient vector `cf M U0 U1 W0 W1` is

\[
\begin{aligned}
(&16\delta,\ 32\varepsilon,\ -16\delta,\\
 &-8\delta M_0-8\varepsilon M_1,\quad
   8\delta M_1-8\varepsilon M_0,\\
 &\gamma+\delta(M_0^2-M_1^2)+2\varepsilon M_0M_1),
\end{aligned}
\]

where

\[
\delta=U_1-W_1,\qquad
\varepsilon=W_0-U_0,\qquad
\gamma=U_0W_1-U_1W_0.
\]

The original evaluator `ev` pairs these six coefficients with \((p_0^2,p_0p_1,p_1^2,p_0,p_1,1)\). The imported `ev_cf` identifies that evaluation with the transformed collinearity determinant. The new source retains these exact definitions.

`label` supplies vertices \(b_1,b_2\in Q\) such that, with \(M=\sum_{q\in Q}q\),

\[
(\operatorname{sqy}(M,b_1)-\operatorname{sqy}(M,b_2))^2+
(\operatorname{sqx}(M,b_2)-\operatorname{sqx}(M,b_1))^2\ne0.
\]

Taking \(U\) and \(W\) to be those transformed vertices gives exactly \(\delta^2+\varepsilon^2\ne0\). This is the nonzero-quadratic certificate. It does not, by itself, exclude a reducible pair of lines.

## Explicit translation and rotation

Let

\[
u=p_0-M_0/4,\qquad v=p_1-M_1/4.
\]

Expanding the original coefficients gives the exact identity

\[
\operatorname{ev}(\operatorname{cf}(M,U,W),p)
=16\bigl(\delta(u^2-v^2)+2\varepsilon uv\bigr)+\gamma.
\]

`centered_cf` proves this by unfolding only the original coefficient/evaluation definitions and polynomial normalization. Thus the translation is exactly by \(-M/4\). No matrix inversion or implicit affine change is hidden here.

Set

\[
z=\varepsilon+i\delta,\qquad \rho=|z|>0.
\]

Choose a complex number \(w=s+it\) satisfying

\[
w^2=z/\rho.
\]

Existence follows from the pinned algebraic-closure theorem for complex numbers. Taking norms proves \(|w|^2=1\), hence \(|w|=1\). Thus \(w\) is an element of Mathlib's `Circle`. Taking real and imaginary parts gives

\[
\rho(s^2-t^2)=\varepsilon,
\qquad 2\rho st=\delta,
\qquad s^2+t^2=1.
\]

Now rotate the translated coordinates:

\[
x'=su-tv,\qquad y'=tu+sv.
\]

The coefficient identities imply

\[
\delta(u^2-v^2)+2\varepsilon uv=2\rho x'y'.
\]

Consequently

\[
\operatorname{ev}(\operatorname{cf}(M,U,W),p)
=32\rho x'y'+\gamma.
\]

Every point on the original conic therefore satisfies

\[
x'y'=\kappa,
\qquad
\kappa=-\frac{\gamma}{32\rho}.
\]

The denominator is nonzero because \(\rho>0\). The factor is **32**, coming from the original factor 16 and the rotation identity's factor 2. Either sign of \(\kappa\) is allowed.

### Why the map is genuinely an isometry

The implementation uses the pinned `Complex.orthonormalBasisOneI.repr` to identify the Euclidean plane with the complex plane, the global Mathlib `rotation w` linear isometry for \(w\in\mathrm{Circle}\), and the inverse of `AffineIsometryEquiv.vaddConst` for the translation. The resulting object has type

~~~lean
ℝ² ≃ᵃⁱ[ℝ] ℝ²
~~~

Its coordinate lemmas agree with the explicit formulas for \(x',y'\) above. The map preserves all distances exactly. Therefore an eventual circumradius adapter can preserve the same radius \(r\), with no similarity factor. This source does not silently substitute a general invertible affine transformation, which would not preserve circles.

The intermediate original expressions `4p-M` are not used as a geometric dilation. The factor 4 is accounted for algebraically inside the coefficient identity; the actual point map translates by \(M/4\) and rotates by a unit complex number.

## Excluding the reducible case

Suppose \(\gamma=0\). Then every normalized point obeys \(x'y'=0\), so it lies on one of the two coordinate axes.

The source proves that each inverse-image axis contains at most two points of a general-position set. It does not assume that the original nonzero-quadratic certificate already implies this fact. Instead, it verifies the signed-area identity

\[
\begin{aligned}
&(e(b)_0-e(a)_0)(e(c)_1-e(a)_1)
 -(e(b)_1-e(a)_1)(e(c)_0-e(a)_0)\\
&\qquad=(b_0-a_0)(c_1-a_1)-(b_1-a_1)(c_0-a_0).
\end{aligned}
\]

Translation cancels in the differences, and the rotation determinant is \(s^2+t^2=1\). Three points on either normalized axis make the left side zero. The already imported `OMA.FanHyperbola.collinear_of_cr3` then makes those three original points collinear, contradicting the no-three-collinear component of the original `EuclideanGeometry.InGeneralPosition` hypothesis.

Thus the union of the two axis preimages contains at most four points. Any conic subset with at least five points in general position forces \(\gamma\ne0\), and hence \(\kappa\ne0\).

Only the no-three-collinear component is needed for this degeneracy exclusion. The full original general-position predicate is preserved in the public interfaces; its no-four-concyclic component is used by the original geometric fan results supplying the conic.

This argument proves the precise property needed by the normalized parameterization, namely a nonzero product constant. It does not rely on a previously formalized theorem calling the original conic irreducible or a nondegenerate hyperbola.

## Instantiating the actual fan family

Let \(Q\subseteq X\) have four elements and have at least one actual external fan apex. The fan predicate remains the original `OMA.FanHyperbola.cycP`: four original `Erdos827.OnCircleOfRadius` triangle predicates around one four-cycle, at a common existential radius. Set

\[
S=Q\cup\{a\in X:a\notin Q\ \land\ \operatorname{cycP}(a,Q)\}.
\]

Then:

1. \(S\subseteq X\), since the vertices and all filtered apexes are in \(X\).
2. \(|S|\ge5\), since one external apex can be inserted into the four-element \(Q\).
3. `label` supplies the exact nonzero-quadratic certificate from two vertices of \(Q\).
4. The vertex conjunct of `on_hyp` puts every member of \(Q\) on that conic.
5. The apex conjunct of `on_hyp` puts every filtered external apex on the **same** conic, with the same \(M\), \(U\), and \(W\).

`normalize_fan_support` applies the general normalization theorem once to this family. Its conclusion uses one affine isometry and one nonzero \(\kappa\) for every vertex and every external apex; it does not choose a separate map for each point or radius witness.

`normalize_of_fan_cover` additionally assumes

~~~lean
∀ x ∈ X, x ∈ Q ∨ OMA.FanHyperbola.cycP x Q
~~~

and concludes that the same isometry normalizes every point of \(X\). The premise is an actual geometric fan-cover condition. Establishing it from later incidence arguments remains separate. No cardinality-37, no-rainbow, one-dense, or dense-pair-count premise is inserted into the normalization theorem.

## Public statements and independent guards

| Declaration | Content |
|---|---|
| `centered_cf` | Exact completed-square identity for the original coefficient vector |
| `normalize_cf` | Original conic plus nonzero quadratic part and at least five GP points gives an affine isometry to nonzero `xy = κ` |
| `normalize_fan_support` | Instantiation for the actual four vertices and all actual external fan apexes |
| `normalize_of_fan_cover` | Whole-configuration normalization with an explicit same-fan cover premise |
| `normalization_explicit` | Independent fully expanded centered-conic hypothesis |
| `fan_support_explicit` | Independent full original four-circle predicates, explicit subset and four-cardinality assumptions |
| `fan_cover_explicit` | Independent full original fan-cover hypothesis and whole-set conclusion |

The two fan guards use pointwise membership disjunctions, so the counted-filter decision-instance problems from earlier aggregation guards are not introduced at their specification boundary. The generic guard retains the exact original general-position predicate and the explicit five-point lower bound.

The nine root-qualified report requests are:

~~~text
OMA.FanHyperbola.on_hyp
OMA.FanHyperbola.label
W08ConicNormalization.centered_cf
W08ConicNormalization.normalize_cf
W08ConicNormalization.normalize_fan_support
W08ConicNormalization.normalize_of_fan_cover
W08ConicNormalizationGuards.normalization_explicit
W08ConicNormalizationGuards.fan_support_explicit
W08ConicNormalizationGuards.fan_cover_explicit
~~~

Actual compilation must reject any forbidden dependency, including an elaboration-recovery axiom. The imported source's unrelated catalogue placeholders are not used to justify any theorem here. No new axiom, admission, unsafe declaration, or native-decision shortcut is introduced in the candidate.

## Exact source and API provenance

The actual fan-conic definitions and proofs come from this fork's pinned H3 source:

- Commit: `9022c04362ddea54f83818720ab39cf3251986c7`.
- Path: `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean`.
- Git blob: `038270f2f0f784441c5e29905911ccc56f85c6d0`.
- Original credit: `@bnb9001`, retaining that source's upstream geometry credits.
- [Exact H3 source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean).

The exact retained `OMA.FanHyperbola` block is imported through the separately checked `W08HyperbolaSupport` helper. Its original reduction dependency is `R1.H3.R1`, blob `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`, and the root `R1` reduction. No new original project reduction is required for this module. No complete original `OMA.solution` proof module is imported.

Pinned public runtime: Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

The following exact pinned public APIs were read before implementation:

- `Complex.orthonormalBasisOneI.repr` and both explicit coordinate formulas in [PiL2.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/PiL2.lean).
- The **global** `rotation : Circle →* ℂ ≃ₗᵢ[ℝ] ℂ`, and `rotation_apply`, in [Complex/Isometry.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Isometry.lean).
- `AffineIsometryEquiv.vaddConst`, its inverse coordinate action, composition, and `LinearIsometryEquiv.toAffineIsometryEquiv` in [Affine/Isometry.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Normed/Affine/Isometry.lean).
- `IsAlgClosed.exists_pow_nat_eq` in [IsAlgClosed/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/IsAlgClosed/Basic.lean).
- `Circle.norm_coe`, `Circle.normSq_coe`, and the unit-sphere representation in [Complex/Circle.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Complex/Circle.lean).
- `Complex.normSq_apply` in [Data/Complex/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Complex/Basic.lean).
- The genuine `NonTrilinear` and `InGeneralPosition` definitions in pinned Formal Conjectures [Geometry/2d.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Geometry/2d.lean).

## Remaining geometric integration

A separate adapter still needs to transport the original circle predicate through the produced isometry, express points as `(t, κ/t)` with nonzero and distinct parameters, and connect actual circumradii to the rational squared-radius formula. The finite saturation and quartic modules provide separate conditional pieces; importing them does not discharge these geometric premises. Acceptance of this normalization source does not by itself prove that adapter or the whole-configuration fan-cover premise.

The source therefore closes a specific normalization gap while leaving the remaining common-conic reduction and formula bridge explicit. It does not relabel a conditional helper as a completed catalogue proof.

## Bounded independent source review

An independent read-only review of source SHA-256 `9575861e7488ae2e7847c3642109a2a1697281e66a9b2354ee7261a7c2202995` found no concrete mathematical, interface, or expanded-guard blocker. It checked the center `M/4`, factor 32, unit complex square-root rotation, determinant-one coordinate identity, five-point exclusion of the two axes, and preservation of the single labeled conic across all vertices and external apexes. It also re-read the pinned rotation, translation-inverse, orthonormal-coordinate, circle-norm, and algebraic-closure APIs.

The whole-set cover remains an explicit additional hypothesis. Delimiter and declaration-pattern checks found no unmatched delimiters or admissions/new axioms. These were bounded source checks only; the later actual acceptance recorded below supplies the distinct compilation and dependency evidence.

## Actual pass-fifteen diagnostic and bounded repair

[Hosted run `46372529528`](https://github.com/tharunekam/open-math-agents/actions/runs/46372529528), at review commit `ed9ac32c89aacfea82496e79fef6c7b0be78b604`, checked source SHA-256 `9575861e7488ae2e7847c3642109a2a1697281e66a9b2354ee7261a7c2202995`. The complete Normalization log was independently read; it contains exactly two elaboration errors, at the prior lines 130 and 132, and otherwise only nonfatal tactic-style warnings. The verified log SHA-256 is `3adb133cd9a311199f3407be0af4c712708d31ddd43d07da5ee3cd4453b7bbfd`. The coordinator verified artifact `15355957303`, ZIP SHA-256 `4b0ebd3468eebc36bbc187b23de84e6a5d2bcabb8766ce6b728bed9c56e68517`.

After the finite split on the coordinate index, the hypotheses `hai`, `hbi`, and `hci` retained an identity function applied to a `Fin 2` constructor. The determinant target used the ordinary coordinate numerals 0 and 1. The rewrite matcher did not identify those forms directly. In each branch the repair adds three explicit `change` commands that state the exact same hypotheses at the corresponding coordinate numeral, followed by the original rewrite and ring proof.

Only those six private proof commands are added. The public normalization theorems, their proofs, all three independent guard bodies, and all nine report requests remain byte-for-byte unchanged. The center, rotation, affine-isometry type, five-point condition, original general position, nonzero product constant, and explicit whole-set cover condition are preserved.

The imported `on_hyp`, imported `label`, and `centered_cf` each reported only allowed axioms in the failed run. The six reports depending on the failed private axis proof included the recovery axiom `sorryAx`, so the checker correctly rejected that invocation. None of its partial reports was treated as acceptance of the normalization; the later full check below is the acceptance evidence.

## Actual pass-seventeen acceptance

[Hosted run `46376227309`](https://github.com/tharunekam/open-math-agents/actions/runs/46376227309), review commit `9634482c61469a5362afb4281e44de7ecf6d71a0`, job `141704547765`, accepted the exact repaired source. The invocation exited with code 0 in 4.378 seconds and produced all nine expected allowed-dependency reports. The full log has nonfatal tactic-style warnings and no elaboration error or recovery axiom.

| Evidence | Exact value |
|---|---|
| Source SHA-256 | `fe763fa7bfdc3b705ad315cc05e3d09c8d132e2bc77389fed885017adb53e9e6` |
| Log SHA-256 | `95fd0f52024c9f5e18539c7a3bc9822235651655304f6593b84434c97676d8da` |
| Compiled module SHA-256 | `034c8cca5934eccdc45b352f2d1d1f39c2a8a59f1c92593c6cc6fa9a9c98fe02` |
| Compiled module size | 1,168,880 bytes |
| Hosted artifact | `15355974529` |
| Artifact ZIP SHA-256 | `52bbb3a9623380735cf0643ee2cfed219fb00e1ef8b986543a20f5b0f4c05094` |
| Artifact ZIP size | 5,056,112 bytes |

The source, complete log, and compiled module hashes were independently recomputed from the extracted artifact; its source bytes equal the current repository file. The coordinator also reconciled the prepared/request/run/environment bindings, two original reduction source blobs, and two original dependency probes. The entire three-module profile accepted HyperbolaSupport, ConicRadius, and ConicNormalization, with 34 actual helper reports in total.

This is an actual kernel check of the recorded helper declarations. The receipt explicitly retains `official_checked: false`, `catalog_obligation_closed: false`, and `new_submission: false`. The independent reconciliation is a review of the actual hosted invocation and artifacts, not a claim that a second compiler invocation was run locally.
