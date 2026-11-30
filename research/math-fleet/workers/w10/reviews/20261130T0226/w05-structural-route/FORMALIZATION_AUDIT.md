# Scalar-projection and formalization audit

**Disposition: research route only; not ready for catalog-proof implementation.** The scalar projection can depend on the finite input without violating H1, but its geometric exceptions and all complexity bounds must be uniform in the degree bound. Several essential transfers remain unstated or unproved. Pinned Mathlib supplies useful general foundations, not the main sectional-monodromy, collinearity-classification, or popularity theorems required here.

This bounded audit reads the [scheduled handoff](SCHEDULED-HANDOFF.md), [exact H1 source](../w05-independent-review/exact-reduction.lean), and targeted primary Mathlib sources at commit `0df444a360eaa60ab8c11dca51a86af692955474`. The paper-specific monodromy and RSZ hypotheses are being reviewed separately; they are not assumed verified here. No accepted Lean source was edited or recompiled.

## 1. Quantifiers that the route must preserve

H1 fixes `d,η>0`, then chooses `M,N`, before the finite set `S`, curve polynomial `F`, and size bound `n` are supplied. Its partners belong to `Good=(S×S)\Bad`; common neighbors still range over **all of `S×S`**, and self is included as a partner. The same `M` is both the strict common-neighbor threshold and partner-count bound.

A projection chosen after seeing `F,S` is permitted. For example, excluding the finitely many directions that identify two points of `S` can make a linear functional injective on `S`. This does not change its degree. However, bounds depending on coefficients, the chosen direction, the number of excluded directions, or the particular exceptional fibers do not automatically give `M(d,η),N(d,η)`.

## 2. Adversarial checks on the proposed scalar reduction

| Issue | Required repair or explicit gate |
|---|---|
| **Finite-set injectivity is only one condition.** | Exhibit a nonempty parameter set of projections that are also finite on the curve and satisfy the needed generic branch conditions. Intersect that set with the finite injectivity exclusions. Specify whether one common projection or three independent projections are used; genericity in a larger parameter space does not establish genericity on its diagonal. |
| **Real irreducibility is weaker than absolute irreducibility.** | H1 assumes irreducibility over `ℝ`; the monodromy route assumes a complex irreducible curve. Retain the separately justified bounded-real-point case for a complex-reducible curve, with a uniform exception budget. |
| **Generic line sections do not cover the finite input by assertion.** | Prove that every proper collinear triple lies in the closure of the main correspondence, or bound the omitted special triples and their effect on each retained parameter. An arbitrary finite `S` may meet singular points, ramification points, tangent sections, and exceptional fibers. |
| **Irreducible image is not yet an RSZ input.** | Prove the projected closure has dimension two, is cut out by one irreducible polynomial of uniformly bounded degree, and genuinely depends on every scalar coordinate. Finite projection, closure, elimination, and nonvanishing partial derivatives require their own hypotheses. |
| **Projection can add false-positive triples.** | Injectivity on `S` does not make membership in the scalar image equivalent to collinearity of the unique points selected from `S`: other lifts on the curve may realize the projected triple. A one-way cover can suffice for an upper bound, but its enlarged correspondence must satisfy the actual popularity theorem and group-alternative exclusion. |
| **Deleting exceptional points does not delete common neighbors in H1.** | Supply a uniform per-good-parameter bound on genuine neighbors omitted from the scalar cover. A global incidence estimate or replacing `S` everywhere by a smaller set does not preserve the target's full-neighbor semantics. |
| **Multiplicity is indexed by parameters.** | Bound the number of surviving original pairs whose scalar curves contain each component, including repeated identical curves and self. Counting only distinct geometric curves is insufficient. |

The full-neighbor issue is repairable for some finite exceptions. If `E⊆S` is a uniformly bounded set and the endpoints of a good parameter lie outside `E`, then the existing no-five-collinear hypothesis bounds the neighbors with a specified exceptional endpoint or exceptional witness by a constant: each relevant line contains at most four input points. Thus the losses from finitely many such points can be charged per parameter. **This does not establish the same bound for an arbitrary exceptional algebraic family.** Its positive-dimensional fibers and parameter exceptions must first be controlled uniformly.

Exceptional parameter curves are more manageable once their equations are supplied. A nonzero bivariate polynomial of degree `K` meets a finite square grid in at most `K·|A|` points, by Schwartz–Zippel. This handles vertical components as well. It does not supply the polynomial, its nonzeroness, or a uniform degree bound for a discriminant/elimination locus.

## 3. What the pinned library actually supplies

All paths below are relative to `Mathlib/` at the pinned commit. Exact source hashes are recorded in [FORMALIZATION_AUDIT.json](FORMALIZATION_AUDIT.json).

| Needed ingredient | Available primary source and precise boundary |
|---|---|
| Permutations acting on ordered distinct triples | `GroupTheory/GroupAction/MultipleTransitivity.lean`: `Equiv.Perm.isMultiplyPretransitive` and `exists_smul_eq_embedding`. The elementary permutation-action step is available **after** proving the actual sectional group is the full symmetric group. |
| Monodromy | `Topology/Homotopy/Lifting.lean`: `IsCoveringMap.monodromyPerm` and the fundamental-group action. This is general topological covering machinery. No sectional-monodromy/full-symmetric theorem for plane curves was found. The geometric covering and comparison with algebraic irreducibility still need construction. |
| Irreducible images and closure | `Topology/Irreducible.lean`: `IsIrreducible.image` and `IsIrreducible.closure`. These apply in the correct topology. Algebraic irreducibility needs a Zariski/scheme model, not the usual Hausdorff topology on complex points. They do not give image dimension, an irreducible defining equation, or a degree bound. |
| Finite fibers | `AlgebraicGeometry/Morphisms/QuasiFinite.lean`: `Scheme.Hom.finite_preimage_singleton` under locally quasi-finite and quasi-compact hypotheses. This is qualitative finiteness, not a uniform degree-dependent fiber cardinality or exceptional-set estimate. General finite and étale morphism files also exist. |
| Finite irreducible decomposition | `Topology/NoetherianSpace.lean`: `NoetherianSpace.finite_irreducibleComponents`. Finiteness does not establish a bound by degree or a bound on the number of parameters producing the same component. |
| Polynomial and ideal foundations | `RingTheory/Nullstellensatz.lean`: `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`; polynomial resultants and `MvPolynomial.totalDegree_add`/`totalDegree_mul` are available. These do not constitute the quantitative projection, intersection, and component-degree theorems needed by the route. |
| Finite-grid exception count | `Algebra/MvPolynomial/SchwartzZippel.lean`: `MvPolynomial.schwartz_zippel_totalDegree`. This is directly useful once a uniformly bounded nonzero exceptional polynomial is proved. |
| Quantitative algebraic-geometric degree theory | No suitable generalized Bézout/image-degree/component-degree theorem was located in the targeted scan. `RingTheory/Bezout.lean` concerns Bézout rings. `RingTheory/Polynomial/HilbertPoly.lean` treats rational power-series numerators; its own TODO explicitly leaves Hilbert polynomials of finitely generated graded modules open. Neither is the required intersection-degree package. |
| Proper-collinearity classification and RSZ popularity | No Elekes–Szabó/Raz–Sharir–de Zeeuw classification, group-alternative exclusion, or parameter-multiplicity popularity theorem was found in the searched sources. These remain major mathematical formalization inputs, not routine theorem applications. |

These absence findings are bounded to the pinned source searches, not claims about every external Lean project. Conversely, finding a generic theorem with a matching keyword is not evidence that the geometric statement has been formalized.

## 4. Concrete completion gates

Before this route can support H1, establish the following uniform interface in ordinary mathematics, then formalize its exact statements:

1. Construct the main proper-collinearity correspondence, justify irreducibility and all nongeneric coverage, and handle the real-versus-complex irreducibility branch.
2. Produce suitable scalar projections and the irreducible scalar polynomial with explicit degree bounds depending only on `d`; verify the exact hypotheses required by the paper theorems.
3. Produce `Bad` with `|Bad|≤K(d)n`, including all parameter exceptions, and a curve cover of degree at most `D(d)` missing at most `B(d)` genuine neighbors per good parameter in the **full** `S²` domain.
4. Prove each retained component belongs to at most `L(d)` good parameter-indexed curves, using the justified classification/RSZ transfer rather than assuming its conclusion.
5. Prove the quantitative intersection bound and finite counting bridge. If nonsharing curves have at most `D²` covered common neighbors and each has at most `D` components, then `M≥max(B+D²,DL,1)` suffices. Choose `N` to cover `K n≤ηn²` and the separate bounded-size branch. Include self and the exact exception budget.

This identifies where the route could succeed, but none of Gates 1–4 is completed by the handoff. The formal gaps are substantial enough that this is not currently a near-term catalog closure. The useful next decision is whether the separate mathematical reviews close the uniform geometric interface; this audit does not launch a new algebraic-geometry implementation.

## Evidence and actions

Handoff SHA256: `ab63ab5bbb926c6d0b7267a33a0ed3d681e3a3f18af38a21725e38fff1159de0`. Exact H1 source SHA256: `04419cf4e0939b768258969e6ea2296e7c99c3cdc57ff3a40d929cfc95c7e0ea`, Git blob `b2be563e833e0ab1756ce8efc9a33f92f3b3a287`.

Actions were limited to reading the supplied route/target and bounded local primary-source searches. No accepted Lean or README was changed, no old test or compiler check was run, and no target claim, PR, or submission was created. Catalog closures credited by this audit: **zero**.
