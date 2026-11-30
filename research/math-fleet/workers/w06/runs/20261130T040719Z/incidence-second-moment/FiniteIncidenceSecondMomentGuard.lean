/-!
UNCOMPILED named original-statement guards. Append after the incidence source.
Every filter, codegree, and squared column expression is stated explicitly.
-/

open scoped BigOperators Classical

namespace FleetIncidenceGuard

theorem same_label_ordered_pairs_le_guard {X K : Type*}
    (S : Finset X) (label : X → K) (W : ℝ)
    (hcap : ∀ k, ((S.filter fun x => label x = k).card : ℝ) ≤ W) :
    (((S.product S).filter fun pair => label pair.2 = label pair.1).card : ℝ) ≤
      W * (S.card : ℝ) :=
  _root_.FleetIncidence.same_label_ordered_pairs_le S label W hcap

theorem sum_column_sq_eq_sum_codegrees_guard {X Y : Type*}
    (S : Finset X) (T : Finset Y) (a : X → Y → ℝ) :
    (∑ y ∈ T, (∑ x ∈ S, a x y) ^ 2) =
      ∑ x ∈ S, ∑ x' ∈ S, ∑ y ∈ T, a x y * a x' y :=
  _root_.FleetIncidence.sum_column_sq_eq_sum_codegrees S T a

theorem matrix_second_moment_bound_guard {X Y K : Type*}
    (S : Finset X) (T : Finset Y) (label : X → K) (a : X → Y → ℝ)
    (μ p m W : ℝ) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hcap : ∀ k, ((S.filter fun x => label x = k).card : ℝ) ≤ W)
    (hsize : (T.card : ℝ) ≤ (1 + p) * m)
    (hrow : ∀ x ∈ S, (1 - p) * μ * m ≤ ∑ y ∈ T, a x y)
    (hdiff : ∀ x ∈ S, ∀ x' ∈ S, label x ≠ label x' →
      (∑ y ∈ T, a x y * a x' y) ≤ (1 + p) * μ ^ 2 * m)
    (hall : ∀ x ∈ S, ∀ x' ∈ S,
      (∑ y ∈ T, a x y * a x' y) ≤ (1 + p) * μ * m) :
    (∑ y ∈ T, ((∑ x ∈ S, a x y) - μ * (S.card : ℝ)) ^ 2) ≤
      4 * p * μ ^ 2 * m * (S.card : ℝ) ^ 2 +
        (1 + p) * μ * m * W * (S.card : ℝ) :=
  _root_.FleetIncidence.matrix_second_moment_bound
    S T label a μ p m W hμ hp hm hcap hsize hrow hdiff hall

theorem incidence_second_moment_bound_guard {X Y K : Type*}
    (S : Finset X) (T : Finset Y) (label : X → K) (R : X → Y → Prop)
    (μ p m W : ℝ) (hμ : 0 ≤ μ) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hcap : ∀ k, ((S.filter fun x => label x = k).card : ℝ) ≤ W)
    (hsize : (T.card : ℝ) ≤ (1 + p) * m)
    (hrow : ∀ x ∈ S,
      (1 - p) * μ * m ≤ ((T.filter fun y => R x y).card : ℝ))
    (hdiff : ∀ x ∈ S, ∀ x' ∈ S, label x ≠ label x' →
      ((T.filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (1 + p) * μ ^ 2 * m)
    (hall : ∀ x ∈ S, ∀ x' ∈ S,
      ((T.filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (1 + p) * μ * m) :
    (∑ y ∈ T,
      (((S.filter fun x => R x y).card : ℝ) - μ * (S.card : ℝ)) ^ 2) ≤
      4 * p * μ ^ 2 * m * (S.card : ℝ) ^ 2 +
        (1 + p) * μ * m * W * (S.card : ℝ) :=
  _root_.FleetIncidence.incidence_second_moment_bound
    S T label R μ p m W hμ hp hm hcap hsize hrow hdiff hall

end FleetIncidenceGuard

#print axioms FleetIncidence.same_label_ordered_pairs_le
#print axioms FleetIncidenceGuard.same_label_ordered_pairs_le_guard
#print axioms FleetIncidence.sum_column_sq_eq_sum_codegrees
#print axioms FleetIncidenceGuard.sum_column_sq_eq_sum_codegrees_guard
#print axioms FleetIncidence.matrix_second_moment_bound
#print axioms FleetIncidenceGuard.matrix_second_moment_bound_guard
#print axioms FleetIncidence.incidence_second_moment_bound
#print axioms FleetIncidenceGuard.incidence_second_moment_bound_guard
