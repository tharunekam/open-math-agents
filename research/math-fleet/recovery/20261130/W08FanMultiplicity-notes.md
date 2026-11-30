# Fan incidence is supported on the two-two class

## Status and exact scope

`W08FanMultiplicity.lean` is a complementary research helper **kernel checked in hosted pass twelve**, including all nine expected allowed-dependency reports. Its accepted source is 491 lines, 25,229 bytes, SHA-256 `5f4c011011c1201ee844d2a6748ccea1f2192cfd71a7e7b3bf06faa41a192c0a`. The preceding source had failed its final expanded guard; the repaired exact bytes are now accepted. No catalogue verdict, completed Erdős problem, or new proof of the existing one-dense route is claimed here.

The new geometric result is that an actual fan-cycle four-set has the structural **two-two** face-color pattern. This gives both the support bound `P ≤ d22` and the incidence bound `I ≤ (X.card - 4) * d22`; for 37 points the latter is `I ≤ 33 * d22`.

All project source used here belongs to `tharunekam/open-math-agents`. No worker branch, lease, control state, catalogue target, or verifier protocol is changed by this helper. The separate hosted checker remains responsible for exact source hashes, dependency order, compilation, and allowed-axiom reports.

## Exact objects being counted

Fix a finite point set `X` and a coloring `color : Finset ℝ² → ℝ` with the original exact realization property

```lean
∀ T ⊆ X, T.card = 3 → ∀ r,
  color T = r ↔ Erdos827.OnCircleOfRadius T r
```

For a point `a` and a finite set `Q`, `FanCycle a Q` is precisely

```lean
∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
  Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
  Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
  Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
  Erdos827.OnCircleOfRadius {a, b₄, b₁} r
```

This is verbatim the predicate `OMA.FanHyperbola.cycP` in the pinned H3 source, under a local name so that the whole proof module and its `OMA.solution` declaration need not be imported. It uses the original `Erdos827.OnCircleOfRadius`, not an abstract substitute.

The associated counts are:

| Symbol | Exact count |
|---|---|
| `I` | `∑ a ∈ X, (((X.erase a).powersetCard 4).filter (FanCycle a)).card` |
| `P` | `((X.powersetCard 4).filter (fun Q => ∃ a ∈ X, a ∉ Q ∧ FanCycle a Q)).card` |
| `d22` | `((X.powersetCard 4).filter (fun Q => W08Multiplicity.TwoTwo (Q.powersetCard 3) color)).card` |

The count `I` counts each pair `(a,Q)` once. It does not count witnesses of the existential radius or label ordering. Membership in `(X.erase a).powersetCard 4` enforces all four conditions needed by the geometric argument: `Q ⊆ X`, `Q.card = 4`, `a ∈ X` from the outer sum, and `a ∉ Q`. In particular the four labels in a fan witness are pairwise distinct.

`TwoTwo F color` means that for every `A ∈ F`, exactly two members `B ∈ F` have `color B = color A`. For the four faces of `Q`, this is exactly two color classes of size two.

## Geometric proof

The proof retains `EuclideanGeometry.InGeneralPosition (X : Set ℝ²)` and the exact radius realization property. It adds no no-rainbow assumption, arbitrary choice of a common color, positivity assumption on a radius, or special number of points until the final 37-point specialization.

1. The four equal-radius fan triangles have four centers. General position prevents two adjacent centers from coinciding, since that would place four distinct points on one circle.
2. Applying the existing `Erdos827Fan.chord_sum` to the four common chords yields `b₁ + b₃ = b₂ + b₄`. Thus the fan four-set is a parallelogram.
3. Central reflection `y ↦ b₁ + b₃ - y` maps face `123` to face `341` and face `234` to face `412`. Reflection preserves the radius. The exact realization equivalence converts the two radius equalities into two color equalities. Four distinct ordered equal-color face pairs are exhibited explicitly.
4. `W08GeometryBridge.threeClosed_of_radius_realization` supplies closure under completion of three equal-color faces, using the original geometric completion theorem.
5. `W08Parallelogram.parallelogram_twoTwo` rules out the all-equal alternative using general position and the actual parallelogram equation. Together with at least four ordered pairs and the established four-face classification, the four-set has the two-two pattern.

The all-equal alternative is genuinely excluded, rather than inferred from an incorrect claim that all faces of a general parallelogram have the same circumradius. A general parallelogram can have two distinct circumradii.

This establishes the pointwise support implication `FanCycle a Q → TwoTwo (Q.powersetCard 3) color` under all displayed membership and geometry assumptions. Taking the cardinality of a filter inclusion proves `P ≤ d22`.

## Finite double count and the factor 33

The first two public theorems are independent of geometry. For any relation `R : α → Finset α → Prop`, the source proves

```lean
(∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => R a Q)).card) =
  ∑ Q ∈ X.powersetCard 4, (X.filter (fun a => a ∉ Q ∧ R a Q)).card
```

The proof identifies each row's four-set filter with a filter of `X.powersetCard 4`, converts cardinalities to sums of indicators, and interchanges the finite sums. Zero-contribution four-sets remain in the sum.

Given any predicate `good` and the explicit hypothesis that every incident `(a,Q)` has `good Q`, each good four-set has at most `X.card - 4` possible external apexes: its apex filter is a subset of `X \ Q`, and `Q ⊆ X`, `Q.card = 4` give the exact cardinality. A four-set that is not good contributes zero. Summing proves the generic bound by `(X.card - 4)` times the number of good four-sets.

Specializing `R` to the exact fan predicate and `good` to `TwoTwo` proves the geometric bound. `X.card = 37` is used only to replace `X.card - 4` by 33.

The existential theorem obtains a single actual coloring from `Erdos827Fan.radius_coloring`, preserving its realization equivalence and fixed-edge cap, and applies the new bound to that same coloring. More generally, the bound works for every exact radius coloring, so it can be used with the witness already used by the geometry bridge and global aggregation identities. No reconciliation of independently chosen colorings is required.

## Import graph and provenance

The direct imports are exactly:

```lean
import W08GeometryBridge
import W08Parallelogram
```

Their local closure contains the current `W08Multiplicity`, `W08FaceClosure`, and `W08PairAggregation` helpers. The only original project reduction module newly prepared by the existing geometry setup is `OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1`, together with its root `R1` dependency. No new original reduction needs to be generated for FanMultiplicity.

| Original project source at commit `9022c04362ddea54f83818720ab39cf3251986c7` | Git blob | Use |
|---|---|---|
| `reductions/Erdos827.erdos_827.variants.n_five_le.R1.lean` | `b148a6f5eda651dda96e6687c9f37e4ff36b2f66` | Existing root generated reduction dependency |
| `reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean` | `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f` | Existing `chord_sum`, completion, and exact radius coloring |
| `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H2.lean` | `9cf22fba4fa993d5aef5db05692f061aa59cfe4e` | Small faithful proof slice and adapted pointwise reflection argument; no import |
| `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean` | `038270f2f0f784441c5e29905911ccc56f85c6d0` | Exact fan predicate and further incidence statement reviewed as source; no import |

Pinned source links: [root reduction](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.lean), [geometry reduction](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean), [H2 fan-parallelogram proof](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H2.lean), and [H3 incidence proof](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean).

The H2 source credits `@bnb9001`. Its `reflect_circle`, `distinct4`, `centres_ne`, and `fan_parallelogram` arguments are faithfully retained as private helpers. The only change in the last argument is calling the already imported, identical `Erdos827Fan.chord_sum`. The four-face construction is adapted from the pointwise part of that source's `OMA.solution`; the explicit realization equivalence replaces radius witnesses by color equalities. The source's radius-coloring implementation is not copied. There is no imported `OMA.solution`, catalogue target, added axiom, admission, or unsafe declaration in the new module.

The already frozen runtime pins remain Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Unused placeholders in the imported Formal Conjectures library do not establish or invalidate a new theorem by themselves; the actual compiled declaration dependencies must pass the axiom gate.

## Arithmetic consequence and remaining feasibility

The existing collision-budget notes give the abstract inequalities

```text
EX ≥ 23310 + 21δ + 50d22 + 238d4
EX + 4I ≥ 45288 + 19δ + 50d22 + 226d4.
```

With `I ≤ 33d22`, the second becomes

```text
EX + 82d22 ≥ 45288 + 19δ + 226d4.
```

This rules out the earlier arithmetic pattern with `d22 = 0` and positive fan incidence. For nonnegative integer counts, the two displayed bounds force `EX ≥ 31660`: if `d22 ≤ 166`, the second gives at least 31676; if `d22 ≥ 167`, the first gives at least 31660. An independent numeric helper owns formalization of this arithmetic; no duplicate numeric theorem is included here.

These inequalities alone remain feasible. The exact abstract witness

```text
E=110402, d=11155, A=22644, d22=167, d4=0,
EX=31660, δ=0, I=5495, E1=265424
```

satisfies the base shadow, refined factor-12, collision, radius cap, fan, and displayed pending weighted budgets. The corresponding nonnegative slacks are `0, 0, 0, 0, 2, 16, 0, 538438`, where the sixth is `33d22-I`. This is a witness for a system of aggregate integer inequalities, not a finite geometric configuration.

### Further source-only strengthening

The pinned H3 theorem `OMA.FanHyperbola.main_ineq` assumes only 37 points and general position. It supplies

```text
I ≤ 31P  OR  I ≤ 33min(P,153) + 9(P−153),
```

with natural truncated subtraction. Applying the new support bound `P ≤ d22` would yield

```text
I ≤ max(31d22, 33min(d22,153) + 9(d22−153)).
```

Both branch bounds are monotone in the support count. Combining this stronger cap with the two existing abstract budgets raises the least possible `EX` to **32190**, attained arithmetically at `d22 = 177`. One can check the minimum by three intervals: at most 153 gives at least 32742; 154 through 166 gives at least 32756; from 167 onward the competing bounds are `23310+50d22` and `45288−74d22`, whose integer minimum is 32190 at 177. Nonnegative `δ` and `d4` only increase these lower bounds.

If each dense apex-radius contribution is at most 864, the original new cap implies at least 37 dense pairs; the further H3 combination implies at least 38, since `37*864=31968<32190`. Neither statement asserts an exact number of dense pairs or solves the full root problem.

Even the stronger aggregate system remains feasible:

```text
E=110652, d=11145, A=22644, d22=177, d4=0,
EX=32190, δ=0, I=5487, P=177, E1=265884.
```

For this witness, the shadow slack is zero; the refined factor-12 slack is 30; collision and radius-cap slacks are zero; the fan slack is zero; `33d22-I=354`; `d22-P=0`; the first H3 branch `31P-I=0`; the pending weighted shadow slack is zero; and the pending weighted fan slack is 537978. This is again only an aggregate arithmetic certificate.

The H3 module is not imported by this helper and its further combination is not one of the new Lean statements. A future use must bind the exact source theorem and its dependencies to a real compiler/axiom check. This note does not re-prove the already existing one-dense route or treat source inspection as kernel evidence.

## Statements, guards, and validation boundary

The source contains nine root-qualified axiom report requests:

1. `W08FanMultiplicity.incidence_sum_eq`
2. `W08FanMultiplicity.incidence_le_support`
3. `W08FanMultiplicity.fanCycle_twoTwo`
4. `W08FanMultiplicity.fan_support_le_twoTwo`
5. `W08FanMultiplicity.fan_incidence_le_twoTwo`
6. `W08FanMultiplicity.fan_incidence_le_33_twoTwo`
7. `W08FanMultiplicity.exists_radius_coloring_fan_bound`
8. `W08FanMultiplicityGuards.support_bound_explicit`
9. `W08FanMultiplicityGuards.fan_bound_explicit`

The final guard independently spells out both the original existential geometric fan predicate and the two-two fiber-cardinality predicate. It retains all original geometric, membership, and cardinality assumptions. Both outer and inner filter cardinalities are transported by extensional equality, avoiding reliance on definitional equality between different `Decidable` implementations.

An independent read-only review found no mathematical mismatch, count-specification mismatch, four-face orientation error, or interface error against the current parallelogram helper and pinned sources. A flagged inner-filter elaboration risk was addressed with explicit extensional transport. Source scanning found no admissions, new axioms, or unsafe declarations. These are source checks only: successful elaboration and the nine expected allowed-axiom reports are still required before any kernel-checked status can be assigned.

## Actual pass-ten diagnostic and bounded repair

[Hosted run `46367722865`](https://github.com/tharunekam/open-math-agents/actions/runs/46367722865), at review commit `6e80bb367f785c434fd82397cdaf9049ecad1427`, checked the prior source SHA-256 `5618cf9b0ed842e85d606323bdaf403a883db23d2d88a65a0cd84598a1e1b2a0`. The exact log contains one unsolved goal at the prior source line 444, column 67: the left side of the expanded incidence-count guard had simplified to powerset membership conjoined with the literal fan predicate, while the right side retained membership in the same filtered family. The mathematical predicate was identical; ordinary membership simplification had not removed the filter's retained decision instance.

The seven public mathematical declarations and `support_bound_explicit` each report only `propext`, `Classical.choice`, and `Quot.sound`. The failed `fan_bound_explicit` reports `sorryAx` from recovery after the unsolved goal. Lean exited with code 1 and the checker marked the file failed, leaving Aggregate blocked. Partial allowed reports do not establish file-level acceptance. The verified log SHA-256 is `0e674fec4431c8a0e366146ad4ef5c2aa8345322c50873dfbdd7a55e42838414`.

The repair adds a private `filter_transport` helper that retains both exact `DecidablePred` arguments and invokes fully explicit `Finset.filter_congr`. The diagnosed left incidence-filter equality now uses that helper with an unchanged carrier and definitionally identical predicates. The existing right-side two-two transport and every mathematical proof remain unchanged. Both public expanded statements and all nine report commands are unchanged. This is the same transport pattern accepted for PairAggregation and GeometryBridge. No assumption, counted family, multiplicity, bound, or geometric conclusion changes.

The repair was subsequently checked successfully in pass twelve, as recorded below. The failed pass-ten source remains distinct from the accepted exact bytes.

## Actual pass-twelve success

[Hosted run `46369737738`](https://github.com/tharunekam/open-math-agents/actions/runs/46369737738), at review commit `1a3abc504923c4884e9f8394c4ff32aa4b06c863`, compiled the repaired source SHA-256 `5f4c011011c1201ee844d2a6748ccea1f2192cfd71a7e7b3bf06faa41a192c0a` with exit code 0. The check record reports `status: kernel_checked` and `source_unchanged: true`. The frozen local source matches the artifact's source bytes exactly.

All nine reports contain only `propext`, `Classical.choice`, and `Quot.sound`, including the previously failed `fan_bound_explicit`. The verified log SHA-256 is `c30691dd076dea4f12b755178f8b08a690c52b8bb98599a4dfec3a0d183c9d9b`. The produced `W08FanMultiplicity.olean` SHA-256 is `10c334f191d2072fd478b9f11344c9f839ec3d686eb587d73dc0108661755f54`. Both were recomputed locally and match the check record. The coordinator verified the artifact ZIP SHA-256 `c17d680fb0e1db1d8b06deba1c16593736ed917a9b949ef1dcd448555dc6f06c`.

This is acceptance of the actual fan support and incidence bounds and their expanded statements under the stated geometric hypotheses. The overall run remained `failed_or_incomplete` because the separate Aggregate module reached its first concrete elaboration failures. No catalogue obligation was closed. This success-note update changes no accepted Lean source.
