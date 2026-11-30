import Mathlib

/-!
An isolated, UNCOMPILED research candidate for the finite incidence second
moment used in section 3 of the reviewed Erdos743 H2 argument.

Every pair sum is over all ordered pairs, including the diagonal and every
same-label pair. No independence, distinct-vertex omission, or graph-specific
embedding premise is used. This file is not an exact H2 catalog proof.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetIncidence

private theorem sum_indicator_eq_card {X : Type*}
    (S : Finset X) (predicate : X → Prop) [DecidablePred predicate] :
    (∑ x ∈ S, if predicate x then (1 : ℝ) else 0) =
      ((S.filter predicate).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem same_label_pair_mass_le {X K : Type*}
    (S : Finset X) (label : X → K) (W : ℝ)
    (hcap : ∀ k, ((S.filter fun x => label x = k).card : ℝ) ≤ W) :
    (∑ x ∈ S, ∑ x' ∈ S, if label x' = label x then (1 : ℝ) else 0) ≤
      W * (S.card : ℝ) := by
  classical
  calc
    (∑ x ∈ S, ∑ x' ∈ S, if label x' = label x then (1 : ℝ) else 0) ≤
        ∑ _x ∈ S, W := by
      apply Finset.sum_le_sum
      intro x hx
      rw [sum_indicator_eq_card]
      exact hcap (label x)
    _ = W * (S.card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_comm _ _

/-- All ordered same-label pairs, including the diagonal, have mass at most
the fiber cap times the number of vertices. -/
theorem same_label_ordered_pairs_le {X K : Type*}
    (S : Finset X) (label : X → K) (W : ℝ)
    (hcap : ∀ k, ((S.filter fun x => label x = k).card : ℝ) ≤ W) :
    (((S.product S).filter fun pair => label pair.2 = label pair.1).card : ℝ) ≤
      W * (S.card : ℝ) := by
  classical
  calc
    (((S.product S).filter fun pair => label pair.2 = label pair.1).card : ℝ) =
        ∑ pair ∈ S.product S,
          if label pair.2 = label pair.1 then (1 : ℝ) else 0 :=
      (sum_indicator_eq_card (S.product S)
        (fun pair => label pair.2 = label pair.1)).symm
    _ = ∑ x ∈ S, ∑ x' ∈ S,
        if label x' = label x then (1 : ℝ) else 0 := by
      rw [Finset.product_eq_sprod, Finset.sum_product]
    _ ≤ W * (S.card : ℝ) := same_label_pair_mass_le S label W hcap

/-- The squared column sums equal the sum of all ordered row inner products. -/
theorem sum_column_sq_eq_sum_codegrees {X Y : Type*}
    (S : Finset X) (T : Finset Y) (a : X → Y → ℝ) :
    (∑ y ∈ T, (∑ x ∈ S, a x y) ^ 2) =
      ∑ x ∈ S, ∑ x' ∈ S, ∑ y ∈ T, a x y * a x' y := by
  classical
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]

/-- A finite matrix version of the incidence variance bound. It requires only
the displayed row-sum and inner-product inequalities; no sign or independence
premise is needed on the individual matrix entries. -/
theorem matrix_second_moment_bound {X Y K : Type*}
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
        (1 + p) * μ * m * W * (S.card : ℝ) := by
  classical
  let s : ℝ := (S.card : ℝ)
  let goodBound : ℝ := (1 + p) * μ ^ 2 * m
  let badBound : ℝ := (1 + p) * μ * m
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hgood : 0 ≤ goodBound := by dsimp [goodBound]; positivity
  have hbad : 0 ≤ badBound := by dsimp [badBound]; positivity
  have hbadpairs :
      (∑ x ∈ S, ∑ x' ∈ S, if label x' = label x then (1 : ℝ) else 0) ≤
        W * s := by
    simpa only [s] using same_label_pair_mass_le S label W hcap
  have hpair (x : X) (hx : x ∈ S) (x' : X) (hx' : x' ∈ S) :
      (∑ y ∈ T, a x y * a x' y) ≤
        goodBound + badBound * (if label x' = label x then (1 : ℝ) else 0) := by
    by_cases heq : label x' = label x
    · simp only [if_pos heq, mul_one]
      exact (hall x hx x' hx').trans (le_add_of_nonneg_left hgood)
    · simpa only [if_neg heq, mul_zero, add_zero] using
        hdiff x hx x' hx' (Ne.symm heq)
  have hinner (x : X) :
      (∑ x' ∈ S,
        (goodBound + badBound * (if label x' = label x then (1 : ℝ) else 0))) =
      s * goodBound + badBound *
        (∑ x' ∈ S, if label x' = label x then (1 : ℝ) else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
    simp only [nsmul_eq_mul, s]
  have hdouble :
      (∑ x ∈ S, ∑ x' ∈ S,
        (goodBound + badBound * (if label x' = label x then (1 : ℝ) else 0))) =
      goodBound * s ^ 2 + badBound *
        (∑ x ∈ S, ∑ x' ∈ S, if label x' = label x then (1 : ℝ) else 0) := by
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
    simp only [nsmul_eq_mul]
    dsimp [s]
    ring
  have hsecond : (∑ y ∈ T, (∑ x ∈ S, a x y) ^ 2) ≤
      goodBound * s ^ 2 + badBound * W * s := by
    calc
      (∑ y ∈ T, (∑ x ∈ S, a x y) ^ 2) =
          ∑ x ∈ S, ∑ x' ∈ S, ∑ y ∈ T, a x y * a x' y :=
        sum_column_sq_eq_sum_codegrees S T a
      _ ≤ ∑ x ∈ S, ∑ x' ∈ S,
          (goodBound + badBound * (if label x' = label x then (1 : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro x' hx'
        exact hpair x hx x' hx'
      _ = goodBound * s ^ 2 + badBound *
          (∑ x ∈ S, ∑ x' ∈ S, if label x' = label x then (1 : ℝ) else 0) := hdouble
      _ ≤ goodBound * s ^ 2 + badBound * (W * s) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hbadpairs hbad)
      _ = goodBound * s ^ 2 + badBound * W * s := by ring
  have hmass : s * ((1 - p) * μ * m) ≤
      ∑ y ∈ T, ∑ x ∈ S, a x y := by
    calc
      s * ((1 - p) * μ * m) = ∑ _x ∈ S, (1 - p) * μ * m := by
        simp only [Finset.sum_const, nsmul_eq_mul, s]
      _ ≤ ∑ x ∈ S, ∑ y ∈ T, a x y := Finset.sum_le_sum hrow
      _ = ∑ y ∈ T, ∑ x ∈ S, a x y := Finset.sum_comm
  have hscale : 0 ≤ 2 * μ * s := by positivity
  have hmassScaled := mul_le_mul_of_nonneg_left hmass hscale
  have hsizeScaled : (T.card : ℝ) * μ ^ 2 * s ^ 2 ≤
      ((1 + p) * m) * μ ^ 2 * s ^ 2 :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsize (sq_nonneg μ)) (sq_nonneg s)
  have hexpand (y : Y) :
      ((∑ x ∈ S, a x y) - μ * s) ^ 2 =
        (∑ x ∈ S, a x y) ^ 2 -
          (2 * μ * s) * (∑ x ∈ S, a x y) + (μ * s) ^ 2 := by ring
  have hvariance :
      (∑ y ∈ T, ((∑ x ∈ S, a x y) - μ * s) ^ 2) =
        (∑ y ∈ T, (∑ x ∈ S, a x y) ^ 2) -
          (2 * μ * s) * (∑ y ∈ T, ∑ x ∈ S, a x y) +
            (T.card : ℝ) * μ ^ 2 * s ^ 2 := by
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  change (∑ y ∈ T, ((∑ x ∈ S, a x y) - μ * s) ^ 2) ≤
    4 * p * μ ^ 2 * m * s ^ 2 + (1 + p) * μ * m * W * s
  calc
    (∑ y ∈ T, ((∑ x ∈ S, a x y) - μ * s) ^ 2) =
        (∑ y ∈ T, (∑ x ∈ S, a x y) ^ 2) -
          (2 * μ * s) * (∑ y ∈ T, ∑ x ∈ S, a x y) +
            (T.card : ℝ) * μ ^ 2 * s ^ 2 := hvariance
    _ ≤ (goodBound * s ^ 2 + badBound * W * s) -
        (2 * μ * s) * (s * ((1 - p) * μ * m)) +
          ((1 + p) * m) * μ ^ 2 * s ^ 2 :=
      add_le_add (sub_le_sub hsecond hmassScaled) hsizeScaled
    _ = 4 * p * μ ^ 2 * m * s ^ 2 + (1 + p) * μ * m * W * s := by
      dsimp [goodBound, badBound]
      ring

/-- Incidence-cardinality form of the exact second-moment estimate used by H2.
The hypotheses cover every ordered pair, including x = x'. Row and codegree
conditions are required only at actual members of S. -/
theorem incidence_second_moment_bound {X Y K : Type*}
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
        (1 + p) * μ * m * W * (S.card : ℝ) := by
  classical
  let a : X → Y → ℝ := fun x y => if R x y then 1 else 0
  have row_eq (x : X) : (∑ y ∈ T, a x y) =
      ((T.filter fun y => R x y).card : ℝ) :=
    sum_indicator_eq_card T (fun y => R x y)
  have column_eq (y : Y) : (∑ x ∈ S, a x y) =
      ((S.filter fun x => R x y).card : ℝ) :=
    sum_indicator_eq_card S (fun x => R x y)
  have codegree_eq (x x' : X) : (∑ y ∈ T, a x y * a x' y) =
      ((T.filter fun y => R x y ∧ R x' y).card : ℝ) := by
    have hmul (y : Y) : a x y * a x' y =
        if R x y ∧ R x' y then (1 : ℝ) else 0 := by
      by_cases hx : R x y <;> by_cases hx' : R x' y <;> simp [a, hx, hx']
    simp_rw [hmul]
    exact sum_indicator_eq_card T (fun y => R x y ∧ R x' y)
  have h := matrix_second_moment_bound S T label a μ p m W hμ hp hm hcap hsize
    (fun x hx => by simpa only [row_eq] using hrow x hx)
    (fun x hx x' hx' hne => by simpa only [codegree_eq] using hdiff x hx x' hx' hne)
    (fun x hx x' hx' => by simpa only [codegree_eq] using hall x hx x' hx')
  simpa only [column_eq] using h

end FleetIncidence

end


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



#print axioms _root_.FleetIncidence.same_label_ordered_pairs_le
#print axioms _root_.FleetIncidenceGuard.same_label_ordered_pairs_le_guard
#print axioms _root_.FleetIncidence.sum_column_sq_eq_sum_codegrees
#print axioms _root_.FleetIncidenceGuard.sum_column_sq_eq_sum_codegrees_guard
#print axioms _root_.FleetIncidence.matrix_second_moment_bound
#print axioms _root_.FleetIncidenceGuard.matrix_second_moment_bound_guard
#print axioms _root_.FleetIncidence.incidence_second_moment_bound
#print axioms _root_.FleetIncidenceGuard.incidence_second_moment_bound_guard
