/-! UNCOMPILED named original-statement guards for matching-pool damage.
Every filter, eligibility condition, weight, and averaging factor is explicit. -/

open scoped BigOperators Classical

namespace FleetMatchingDamageGuard

theorem row_damage_sum_le_guard {X Y K : Type*}
    (P : Finset (X ≃ Y)) (S : Finset X) (label : X → K) (k : K)
    (R : Finset Y)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1) :
    (∑ f ∈ P, (S.filter fun x => label x = k ∧ f x ∈ R).card) ≤
      (S.filter fun x => label x = k).card * R.card :=
  _root_.FleetMatchingDamage.row_damage_sum_le P S label k R hsparse

theorem row_damage_credit_bound_guard {X Y K : Type*}
    (P : Finset (X ≃ Y)) (hP : P.Nonempty)
    (S : Finset X) (label : X → K) (k : K) (R : Finset Y) (β : ℝ)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hβ : 1 / (P.card : ℝ) ≤ β) :
    (∑ f ∈ P, ((S.filter fun x => label x = k ∧ f x ∈ R).card : ℝ)) ≤
      (P.card : ℝ) *
        (β * (((S.filter fun x => label x = k).card : ℝ) * (R.card : ℝ))) :=
  _root_.FleetMatchingDamage.row_damage_credit_bound P hP S label k R β hsparse hβ

theorem weighted_column_damage_sum_le_guard {X Y K : Type*}
    (P : Finset (X ≃ Y)) (S : Finset X) (label : X → K)
    (weight : K → ℝ) (y : Y)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hweight : ∀ k, 0 ≤ weight k) :
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) ≤
      ∑ x ∈ S, weight (label x) :=
  _root_.FleetMatchingDamage.weighted_column_damage_sum_le
    P S label weight y hsparse hweight

theorem column_damage_eq_preimage_weight_guard {X Y K : Type*} [Fintype X]
    (f : X ≃ Y) (label : X → K) (weight : K → ℝ) (y : Y) :
    (∑ x : X, if f x = y then weight (label x) else 0) =
      weight (label (f.symm y)) :=
  _root_.FleetMatchingDamage.column_damage_eq_preimage_weight f label weight y

theorem sum_label_weights_eq_sum_fibers_guard {X K : Type*}
    (S : Finset X) (labels : Finset K) (label : X → K) (weight : K → ℝ)
    (hcover : ∀ x ∈ S, label x ∈ labels) :
    (∑ x ∈ S, weight (label x)) =
      ∑ k ∈ labels, ((S.filter fun x => label x = k).card : ℝ) * weight k :=
  _root_.FleetMatchingDamage.sum_label_weights_eq_sum_fibers
    S labels label weight hcover

theorem eligible_weighted_column_damage_sum_le_guard {X Y K : Type*}
    (P : Finset (X ≃ Y)) (S : Finset X) (labels : Finset K)
    (label : X → K) (weight : K → ℝ) (eligible : K → Prop) (y : Y)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hweight : ∀ k, 0 ≤ weight k)
    (hcover : ∀ x ∈ S, label x ∈ labels)
    (hlegal : ∀ f ∈ P, ∀ x ∈ S, f x = y → eligible (label x)) :
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) ≤
      ∑ k ∈ labels, if eligible k then
        ((S.filter fun x => label x = k).card : ℝ) * weight k else 0 :=
  _root_.FleetMatchingDamage.eligible_weighted_column_damage_sum_le
    P S labels label weight eligible y hsparse hweight hcover hlegal

theorem eligible_weighted_column_credit_bound_guard {X Y K : Type*}
    (P : Finset (X ≃ Y)) (hP : P.Nonempty)
    (S : Finset X) (labels : Finset K) (label : X → K)
    (weight : K → ℝ) (eligible : K → Prop) (y : Y) (β : ℝ)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hweight : ∀ k, 0 ≤ weight k)
    (hcover : ∀ x ∈ S, label x ∈ labels)
    (hlegal : ∀ f ∈ P, ∀ x ∈ S, f x = y → eligible (label x))
    (hβ : 1 / (P.card : ℝ) ≤ β) :
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) ≤
      (P.card : ℝ) * (β *
        (∑ k ∈ labels, if eligible k then
          ((S.filter fun x => label x = k).card : ℝ) * weight k else 0)) :=
  _root_.FleetMatchingDamage.eligible_weighted_column_credit_bound
    P hP S labels label weight eligible y β hsparse hweight hcover hlegal hβ

end FleetMatchingDamageGuard

#print axioms FleetMatchingDamage.row_damage_sum_le
#print axioms FleetMatchingDamage.row_damage_credit_bound
#print axioms FleetMatchingDamage.weighted_column_damage_sum_le
#print axioms FleetMatchingDamage.column_damage_eq_preimage_weight
#print axioms FleetMatchingDamage.sum_label_weights_eq_sum_fibers
#print axioms FleetMatchingDamage.eligible_weighted_column_damage_sum_le
#print axioms FleetMatchingDamage.eligible_weighted_column_credit_bound
#print axioms FleetMatchingDamageGuard.row_damage_sum_le_guard
#print axioms FleetMatchingDamageGuard.row_damage_credit_bound_guard
#print axioms FleetMatchingDamageGuard.weighted_column_damage_sum_le_guard
#print axioms FleetMatchingDamageGuard.column_damage_eq_preimage_weight_guard
#print axioms FleetMatchingDamageGuard.sum_label_weights_eq_sum_fibers_guard
#print axioms FleetMatchingDamageGuard.eligible_weighted_column_damage_sum_le_guard
#print axioms FleetMatchingDamageGuard.eligible_weighted_column_credit_bound_guard
