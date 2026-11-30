import Mathlib

/-!
UNCOMPILED aggregate damage bounds from a finite pool of bijections.

The multiplicity hypothesis is exactly the endpoint-pair bound returned by
FleetFactorBridge.exists_matching_pool_of_cut. No independence is assumed.
Eligibility is retained in the grouped column bounds, for the H9 interface.
This file supplies neither the pool nor a complete chronological schedule.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetMatchingDamage

private theorem indicator_sum_nat {Z : Type*}
    (S : Finset Z) (predicate : Z → Prop) [DecidablePred predicate] :
    (∑ z ∈ S, if predicate z then (1 : ℕ) else 0) =
      (S.filter predicate).card := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem weighted_indicator_sum {Z : Type*}
    (S : Finset Z) (predicate : Z → Prop) (weight : ℝ) :
    (∑ z ∈ S, if predicate z then weight else 0) =
      ((S.filter predicate).card : ℝ) * weight := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]

private theorem options_sending_into_le {X Y : Type*}
    (P : Finset (X ≃ Y)) (R : Finset Y) (x : X)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1) :
    (P.filter fun f => f x ∈ R).card ≤ R.card := by
  classical
  let Q := P.filter fun f => f x ∈ R
  have hinj : Set.InjOn (fun f : X ≃ Y => f x) Q := by
    intro f hf g hg hfg
    have hfP : f ∈ P := (Finset.mem_filter.mp hf).1
    have hgP : g ∈ P := (Finset.mem_filter.mp hg).1
    exact (Finset.card_le_one.mp (hsparse x (f x))) f
      (Finset.mem_filter.mpr ⟨hfP, rfl⟩) g
      (Finset.mem_filter.mpr ⟨hgP, hfg.symm⟩)
  have hsubset : Q.image (fun f : X ≃ Y => f x) ⊆ R := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hf).2
  change Q.card ≤ R.card
  calc
    Q.card = (Q.image (fun f : X ≃ Y => f x)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ R.card := Finset.card_le_card hsubset

private theorem total_le_card_mul_credit {Option : Type*}
    (P : Finset Option) (hP : P.Nonempty) (total bound β : ℝ)
    (hbound : 0 ≤ bound) (htotal : total ≤ bound)
    (hβ : 1 / (P.card : ℝ) ≤ β) :
    total ≤ (P.card : ℝ) * (β * bound) := by
  have hcard : 0 < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP
  have hscaled : 1 ≤ β * (P.card : ℝ) := (div_le_iff₀ hcard).mp hβ
  calc
    total ≤ bound := htotal
    _ ≤ (β * (P.card : ℝ)) * bound := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hscaled hbound
    _ = (P.card : ℝ) * (β * bound) := by ring

/-- Sum the exact row-label damage over every pool member. Each fixed token
can be sent to each destination by at most one member of the pool. -/
theorem row_damage_sum_le {X Y K : Type*}
    (P : Finset (X ≃ Y)) (S : Finset X) (label : X → K) (k : K)
    (R : Finset Y)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1) :
    (∑ f ∈ P, (S.filter fun x => label x = k ∧ f x ∈ R).card) ≤
      (S.filter fun x => label x = k).card * R.card := by
  classical
  let F := S.filter fun x => label x = k
  have hfilter (f : X ≃ Y) :
      (S.filter fun x => label x = k ∧ f x ∈ R) =
        F.filter (fun x => f x ∈ R) := by
    ext x
    simp only [F, Finset.mem_filter, and_assoc]
  calc
    (∑ f ∈ P, (S.filter fun x => label x = k ∧ f x ∈ R).card) =
        ∑ f ∈ P, ∑ x ∈ F, if f x ∈ R then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [hfilter]
      exact (indicator_sum_nat F (fun x => f x ∈ R)).symm
    _ = ∑ x ∈ F, ∑ f ∈ P, if f x ∈ R then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _x ∈ F, R.card := by
      apply Finset.sum_le_sum
      intro x hx
      rw [indicator_sum_nat]
      exact options_sending_into_le P R x hsparse
    _ = (S.filter fun x => label x = k).card * R.card := by
      simp [Finset.sum_const, nsmul_eq_mul, F]

/-- Row-damage form of the potential theorem's finite-average premise.
The bound β can be any upper bound on the reciprocal pool cardinality. -/
theorem row_damage_credit_bound {X Y K : Type*}
    (P : Finset (X ≃ Y)) (hP : P.Nonempty)
    (S : Finset X) (label : X → K) (k : K) (R : Finset Y) (β : ℝ)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hβ : 1 / (P.card : ℝ) ≤ β) :
    (∑ f ∈ P, ((S.filter fun x => label x = k ∧ f x ∈ R).card : ℝ)) ≤
      (P.card : ℝ) *
        (β * (((S.filter fun x => label x = k).card : ℝ) * (R.card : ℝ))) := by
  have htotal :
      (∑ f ∈ P, ((S.filter fun x => label x = k ∧ f x ∈ R).card : ℝ)) ≤
        ((S.filter fun x => label x = k).card : ℝ) * (R.card : ℝ) := by
    exact_mod_cast row_damage_sum_le P S label k R hsparse
  exact total_le_card_mul_credit P hP _ _ β (by positivity) htotal hβ

/-- Aggregate weighted column damage. Nonnegative label weights permit
multiplying the endpoint-pair multiplicity bound by each token's weight. -/
theorem weighted_column_damage_sum_le {X Y K : Type*}
    (P : Finset (X ≃ Y)) (S : Finset X) (label : X → K)
    (weight : K → ℝ) (y : Y)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hweight : ∀ k, 0 ≤ weight k) :
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) ≤
      ∑ x ∈ S, weight (label x) := by
  classical
  calc
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) =
        ∑ x ∈ S, ∑ f ∈ P, if f x = y then weight (label x) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ x ∈ S, weight (label x) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [weighted_indicator_sum]
      have hcount : ((P.filter fun f => f x = y).card : ℝ) ≤ 1 := by
        exact_mod_cast hsparse x y
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hcount (hweight (label x))

/-- For one bijection on the full token type, the column expression is
exactly the weight of the unique token sent to y. -/
theorem column_damage_eq_preimage_weight {X Y K : Type*} [Fintype X]
    (f : X ≃ Y) (label : X → K) (weight : K → ℝ) (y : Y) :
    (∑ x : X, if f x = y then weight (label x) else 0) =
      weight (label (f.symm y)) := by
  classical
  calc
    (∑ x : X, if f x = y then weight (label x) else 0) =
        (if f (f.symm y) = y then weight (label (f.symm y)) else 0) := by
      apply Finset.sum_eq_single_of_mem (f.symm y) (Finset.mem_univ _)
      intro x hx hne
      have hxy : f x ≠ y := by
        intro h
        exact hne (f.injective (h.trans (f.apply_symm_apply y).symm))
      simp only [if_neg hxy]
    _ = weight (label (f.symm y)) := by simp

/-- Exact finite label grouping, with the label-cover hypothesis explicit.
No sign assumption is needed for this identity. -/
theorem sum_label_weights_eq_sum_fibers {X K : Type*}
    (S : Finset X) (labels : Finset K) (label : X → K) (weight : K → ℝ)
    (hcover : ∀ x ∈ S, label x ∈ labels) :
    (∑ x ∈ S, weight (label x)) =
      ∑ k ∈ labels, ((S.filter fun x => label x = k).card : ℝ) * weight k := by
  classical
  symm
  calc
    (∑ k ∈ labels, ((S.filter fun x => label x = k).card : ℝ) * weight k) =
        ∑ k ∈ labels, ∑ x ∈ S, if label x = k then weight k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (weighted_indicator_sum S (fun x => label x = k) (weight k)).symm
    _ = ∑ x ∈ S, ∑ k ∈ labels, if label x = k then weight k else 0 :=
      Finset.sum_comm
    _ = ∑ x ∈ S, weight (label x) := by
      apply Finset.sum_congr rfl
      intro x hx
      calc
        (∑ k ∈ labels, if label x = k then weight k else 0) =
            (if label x = label x then weight (label x) else 0) := by
          apply Finset.sum_eq_single_of_mem (label x) (hcover x hx)
          intro k hk hne
          simp only [if_neg (Ne.symm hne)]
        _ = weight (label x) := by simp

/-- Eligibility-preserving column bound. In the H2 application eligibility
is y in A_k, so only the label terms satisfying H9's premise remain. -/
theorem eligible_weighted_column_damage_sum_le {X Y K : Type*}
    (P : Finset (X ≃ Y)) (S : Finset X) (labels : Finset K)
    (label : X → K) (weight : K → ℝ) (eligible : K → Prop) (y : Y)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hweight : ∀ k, 0 ≤ weight k)
    (hcover : ∀ x ∈ S, label x ∈ labels)
    (hlegal : ∀ f ∈ P, ∀ x ∈ S, f x = y → eligible (label x)) :
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) ≤
      ∑ k ∈ labels, if eligible k then
        ((S.filter fun x => label x = k).card : ℝ) * weight k else 0 := by
  classical
  let masked : K → ℝ := fun k => if eligible k then weight k else 0
  have hmasked (k : K) : 0 ≤ masked k := by
    by_cases hk : eligible k
    · simpa only [masked, if_pos hk] using hweight k
    · simp only [masked, if_neg hk, le_refl]
  have hreplace :
      (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) =
        ∑ f ∈ P, ∑ x ∈ S, if f x = y then masked (label x) else 0 := by
    apply Finset.sum_congr rfl
    intro f hf
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxy : f x = y
    · simp only [if_pos hxy, masked, if_pos (hlegal f hf x hx hxy)]
    · simp only [if_neg hxy]
  calc
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) =
        ∑ f ∈ P, ∑ x ∈ S, if f x = y then masked (label x) else 0 := hreplace
    _ ≤ ∑ x ∈ S, masked (label x) :=
      weighted_column_damage_sum_le P S label masked y hsparse hmasked
    _ = ∑ k ∈ labels, ((S.filter fun x => label x = k).card : ℝ) * masked k :=
      sum_label_weights_eq_sum_fibers S labels label masked hcover
    _ = ∑ k ∈ labels, if eligible k then
          ((S.filter fun x => label x = k).card : ℝ) * weight k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases helig : eligible k
      · simp only [masked, if_pos helig]
      · simp only [masked, if_neg helig, mul_zero]

/-- The eligibility-preserving column premise for finite potential averaging.
No probability space or independence assertion is introduced. -/
theorem eligible_weighted_column_credit_bound {X Y K : Type*}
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
          ((S.filter fun x => label x = k).card : ℝ) * weight k else 0)) := by
  have hbound : 0 ≤
      ∑ k ∈ labels, if eligible k then
        ((S.filter fun x => label x = k).card : ℝ) * weight k else 0 := by
    apply Finset.sum_nonneg
    intro k hk
    by_cases helig : eligible k
    · simp only [if_pos helig]
      exact mul_nonneg (Nat.cast_nonneg _) (hweight k)
    · simp only [if_neg helig, le_refl]
  have htotal := eligible_weighted_column_damage_sum_le
    P S labels label weight eligible y hsparse hweight hcover hlegal
  exact total_le_card_mul_credit P hP _ _ β hbound htotal hβ

end FleetMatchingDamage

end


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



#print axioms _root_.FleetMatchingDamage.row_damage_sum_le
#print axioms _root_.FleetMatchingDamageGuard.row_damage_sum_le_guard
#print axioms _root_.FleetMatchingDamage.row_damage_credit_bound
#print axioms _root_.FleetMatchingDamageGuard.row_damage_credit_bound_guard
#print axioms _root_.FleetMatchingDamage.weighted_column_damage_sum_le
#print axioms _root_.FleetMatchingDamageGuard.weighted_column_damage_sum_le_guard
#print axioms _root_.FleetMatchingDamage.column_damage_eq_preimage_weight
#print axioms _root_.FleetMatchingDamageGuard.column_damage_eq_preimage_weight_guard
#print axioms _root_.FleetMatchingDamage.sum_label_weights_eq_sum_fibers
#print axioms _root_.FleetMatchingDamageGuard.sum_label_weights_eq_sum_fibers_guard
#print axioms _root_.FleetMatchingDamage.eligible_weighted_column_damage_sum_le
#print axioms _root_.FleetMatchingDamageGuard.eligible_weighted_column_damage_sum_le_guard
#print axioms _root_.FleetMatchingDamage.eligible_weighted_column_credit_bound
#print axioms _root_.FleetMatchingDamageGuard.eligible_weighted_column_credit_bound_guard
