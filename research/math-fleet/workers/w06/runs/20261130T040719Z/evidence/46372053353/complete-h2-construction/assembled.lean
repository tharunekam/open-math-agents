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
UNCOMPILED complementary helpers for the large-cut step of the Erdos743 H2
argument. A finite variance bound gives a cut lower bound; the numerical
second-moment budget and bounded deletions give the constants 7/8 and 13/16.
No graph construction, matching pool, or complete H2 proof is asserted here.
-/

noncomputable section
open scoped BigOperators

namespace FleetVarianceCuts

/-- A finite variance budget controls the sum on any selected column set.
The center may be any real number; the error radius is nonnegative. -/
theorem sum_ge_center_sub_error {Y : Type*}
    (T B : Finset Y) (hBT : B ⊆ T) (f : Y → ℝ)
    (center error : ℝ) (herror : 0 ≤ error)
    (hvariance : (∑ y ∈ T, (f y - center) ^ 2) ≤
      error ^ 2 * (B.card : ℝ)) :
    (center - error) * (B.card : ℝ) ≤ ∑ y ∈ B, f y := by
  classical
  let b : ℝ := (B.card : ℝ)
  let discrepancy : ℝ := ∑ y ∈ B, (f y - center)
  let radius : ℝ := error * b
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hradius : 0 ≤ radius := mul_nonneg herror hb
  have hpartial : (∑ y ∈ B, (f y - center) ^ 2) ≤
      ∑ y ∈ T, (f y - center) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hBT (fun _ _ _ => sq_nonneg _)
  have hcs : discrepancy ^ 2 ≤ b * (∑ y ∈ B, (f y - center) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ))
      (fun y => f y - center)
    simpa only [discrepancy, b, one_mul, one_pow, Finset.sum_const,
      nsmul_eq_mul, mul_one] using h
  have hsquare : discrepancy ^ 2 ≤ radius ^ 2 := by
    calc
      discrepancy ^ 2 ≤ b * (∑ y ∈ B, (f y - center) ^ 2) := hcs
      _ ≤ b * (error ^ 2 * (B.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpartial.trans hvariance) hb
      _ = radius ^ 2 := by dsimp [radius, b]; ring
  have hlower : -radius ≤ discrepancy := by
    by_contra h
    have hlt : discrepancy < -radius := lt_of_not_ge h
    have hleft : discrepancy + radius < 0 := by linarith only [hlt]
    have hright : 0 < radius - discrepancy := by linarith only [hradius, hlt]
    have hproduct := mul_neg_of_neg_of_pos hleft hright
    nlinarith only [hsquare, hproduct]
  have hdiscrepancy : discrepancy = (∑ y ∈ B, f y) - b * center := by
    dsimp only [discrepancy, b]
    rw [Finset.sum_sub_distrib, Finset.sum_const]
    simp only [nsmul_eq_mul]
  rw [hdiscrepancy] at hlower
  dsimp only [radius, b] at hlower
  nlinarith only [hlower]

/-- A bound on losses at each selected column transfers any initial sum
lower bound. No sign assumption on the values or deletion budget is needed. -/
theorem lower_sum_after_deletions {Y : Type*}
    (B : Finset Y) (before after : Y → ℝ) (density deletion : ℝ)
    (hbefore : density * (B.card : ℝ) ≤ ∑ y ∈ B, before y)
    (hdeletion : ∀ y ∈ B, before y - deletion ≤ after y) :
    (density - deletion) * (B.card : ℝ) ≤ ∑ y ∈ B, after y := by
  classical
  have hsum : (∑ y ∈ B, before y) - (B.card : ℝ) * deletion ≤
      ∑ y ∈ B, after y := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum hdeletion)
  nlinarith only [hbefore, hsum]

/-- A convenient sufficient parameter budget for the H2 second moment.
These conditions are weaker than the ordinary proof's eventual parameters. -/
theorem moment_bound_le_cut_budget
    (μ p m W s t : ℝ) (hμ : 0 ≤ μ) (hp : 0 ≤ p)
    (hm : 0 ≤ m) (hW : 0 ≤ W)
    (hpSmall : p ≤ μ / 4096) (hpOne : p ≤ 1)
    (hWsmall : W ≤ μ ^ 3 * m / 16384)
    (hs : μ * m / 8 ≤ s) (ht : μ * m / 8 ≤ t) :
    4 * p * μ ^ 2 * m * s ^ 2 + (1 + p) * μ * m * W * s ≤
      (μ * s / 8) ^ 2 * t := by
  have hs0 : 0 ≤ s := le_trans (by positivity : 0 ≤ μ * m / 8) hs
  have hfirstCoefficient : 4 * p * m ≤ t / 128 := by
    have hpM := mul_le_mul_of_nonneg_right hpSmall hm
    nlinarith only [hpM, ht]
  have hfirst : 4 * p * μ ^ 2 * m * s ^ 2 ≤ μ ^ 2 * s ^ 2 * t / 128 := by
    calc
      4 * p * μ ^ 2 * m * s ^ 2 = (4 * p * m) * (μ ^ 2 * s ^ 2) := by ring
      _ ≤ (t / 128) * (μ ^ 2 * s ^ 2) :=
        mul_le_mul_of_nonneg_right hfirstCoefficient
          (mul_nonneg (sq_nonneg μ) (sq_nonneg s))
      _ = μ ^ 2 * s ^ 2 * t / 128 := by ring
  have hst : (μ * m / 8) * (μ * m / 8) ≤ s * t :=
    mul_le_mul hs ht (by positivity) hs0
  have hbudget : 256 * m * W ≤ μ * s * t := by
    have hWm := mul_le_mul_of_nonneg_left hWsmall (by positivity : 0 ≤ 256 * m)
    have hμst := mul_le_mul_of_nonneg_left hst hμ
    nlinarith only [hWm, hμst]
  have hbudgetScaled := mul_le_mul_of_nonneg_left hbudget (mul_nonneg hμ hs0)
  have hpFactor : (1 + p) * (μ * m * W * s) ≤ 2 * (μ * m * W * s) :=
    mul_le_mul_of_nonneg_right (by linarith : 1 + p ≤ 2) (by positivity)
  have hsecond : (1 + p) * μ * m * W * s ≤ μ ^ 2 * s ^ 2 * t / 128 := by
    nlinarith only [hpFactor, hbudgetScaled]
  calc
    4 * p * μ ^ 2 * m * s ^ 2 + (1 + p) * μ * m * W * s ≤
        μ ^ 2 * s ^ 2 * t / 128 + μ ^ 2 * s ^ 2 * t / 128 :=
      add_le_add hfirst hsecond
    _ = (μ * s / 8) ^ 2 * t := by ring

/-- The incidence second-moment estimate gives density at least 7μ/8 on
every selected column set once both cut sides exceed the threshold μm/8. -/
theorem large_cut_lower_bound {Y : Type*}
    (T B : Finset Y) (hBT : B ⊆ T) (before : Y → ℝ)
    (μ p m W s : ℝ) (hμ : 0 ≤ μ) (hp : 0 ≤ p)
    (hm : 0 ≤ m) (hW : 0 ≤ W)
    (hpSmall : p ≤ μ / 4096) (hpOne : p ≤ 1)
    (hWsmall : W ≤ μ ^ 3 * m / 16384)
    (hs : μ * m / 8 ≤ s) (hB : μ * m / 8 ≤ (B.card : ℝ))
    (hvariance : (∑ y ∈ T, (before y - μ * s) ^ 2) ≤
      4 * p * μ ^ 2 * m * s ^ 2 + (1 + p) * μ * m * W * s) :
    (7 * μ / 8) * s * (B.card : ℝ) ≤ ∑ y ∈ B, before y := by
  have hs0 : 0 ≤ s := le_trans (by positivity : 0 ≤ μ * m / 8) hs
  have hbudget := moment_bound_le_cut_budget μ p m W s (B.card : ℝ)
    hμ hp hm hW hpSmall hpOne hWsmall hs hB
  have h := sum_ge_center_sub_error T B hBT before (μ * s) (μ * s / 8)
    (by positivity) (hvariance.trans hbudget)
  calc
    (7 * μ / 8) * s * (B.card : ℝ) =
        (μ * s - μ * s / 8) * (B.card : ℝ) := by ring
    _ ≤ ∑ y ∈ B, before y := h

/-- After a loss of at most μ²m/128 at every selected column, the cut
retains density at least 13μ/16. The row side's threshold pays that loss. -/
theorem large_cut_after_bounded_deletion {Y : Type*}
    (T B : Finset Y) (hBT : B ⊆ T) (before after : Y → ℝ)
    (μ p m W s : ℝ) (hμ : 0 ≤ μ) (hp : 0 ≤ p)
    (hm : 0 ≤ m) (hW : 0 ≤ W)
    (hpSmall : p ≤ μ / 4096) (hpOne : p ≤ 1)
    (hWsmall : W ≤ μ ^ 3 * m / 16384)
    (hs : μ * m / 8 ≤ s) (hB : μ * m / 8 ≤ (B.card : ℝ))
    (hvariance : (∑ y ∈ T, (before y - μ * s) ^ 2) ≤
      4 * p * μ ^ 2 * m * s ^ 2 + (1 + p) * μ * m * W * s)
    (hdeletion : ∀ y ∈ B, before y - μ ^ 2 * m / 128 ≤ after y) :
    (13 * μ / 16) * s * (B.card : ℝ) ≤ ∑ y ∈ B, after y := by
  have hbefore := large_cut_lower_bound T B hBT before μ p m W s
    hμ hp hm hW hpSmall hpOne hWsmall hs hB hvariance
  have hafter := lower_sum_after_deletions B before after
    ((7 * μ / 8) * s) (μ ^ 2 * m / 128) hbefore hdeletion
  have hdeletionBudget : μ ^ 2 * m / 128 ≤ μ * s / 16 := by
    have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ μ / 16)
    nlinarith only [h]
  have hcoefficient : (13 * μ / 16) * s ≤
      (7 * μ / 8) * s - μ ^ 2 * m / 128 := by
    nlinarith only [hdeletionBudget]
  exact (mul_le_mul_of_nonneg_right hcoefficient (by positivity)).trans hafter

end FleetVarianceCuts

end



/-!
UNCOMPILED explicit numerical parameter instantiation for the H2 helpers.

This supplies q, d, eventual natural-size/logarithm thresholds, the increment
scale bound, and the natural ceiling pool size. It does not construct a
matching schedule or discharge the graph-specific H2 hypotheses.
-/

open Filter

namespace FleetH2Parameters

/-- The exact probability and increment constants, with the small-p bounds
used by the cut, minimum-degree, and column-credit arguments. -/
theorem parameter_choices (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    0 < μ^4 / 65536 ∧
      ∀ p ∈ Set.Ioo 0 (μ^4 / 65536),
        0 < μ^2 * p / 4096 ∧ p ≤ μ / 4096 ∧
          p ≤ (1 / 8 : ℝ) ∧ p ≤ (1 / 4 : ℝ) := by
  have hμ2 : μ^2 ≤ μ := by
    have h := mul_le_mul_of_nonneg_left hμ1 hμ.le
    nlinarith only [h]
  have hμ2one : μ^2 ≤ 1 := hμ2.trans hμ1
  have hμ4two : μ^4 ≤ μ^2 := by
    have h := mul_le_mul_of_nonneg_left hμ2one (sq_nonneg μ)
    nlinarith only [h]
  have hμ4 : μ^4 ≤ μ := hμ4two.trans hμ2
  refine ⟨by positivity, ?_⟩
  intro p hp
  have hp0 : 0 < p := hp.1
  have hpraw : p * 65536 < μ^4 :=
    (lt_div_iff₀ (show (0 : ℝ) < 65536 by norm_num)).mp hp.2
  have hpmu : p ≤ μ / 4096 := by
    nlinarith only [hp0, hpraw, hμ4]
  have hpeight : p ≤ (1 / 8 : ℝ) := by
    nlinarith only [hpraw, hμ4, hμ1]
  have hpfour : p ≤ (1 / 4 : ℝ) := by linarith only [hpeight]
  exact ⟨by positivity, hpmu, hpeight, hpfour⟩

/-- One threshold works for size, positive-degree slack, and the logarithm.
The proof takes a natural integer above the explicit real maximum. -/
theorem eventually_size_and_log_bounds (μ p : ℝ) (hμ : 0 < μ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 16 ≤ μ * p * (n : ℝ) / 2 ∧
        8 / μ ≤ Real.log (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (2 : ℝ) (max (32 / (μ * p)) (Real.exp (8 / μ))))
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmax : max (2 : ℝ) (max (32 / (μ * p)) (Real.exp (8 / μ))) ≤
      (n : ℝ) := (le_of_lt hN).trans hNn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hmax
  have htail : max (32 / (μ * p)) (Real.exp (8 / μ)) ≤ (n : ℝ) :=
    (le_max_right _ _).trans hmax
  have hlinear : 32 / (μ * p) ≤ (n : ℝ) := (le_max_left _ _).trans htail
  have hexp : Real.exp (8 / μ) ≤ (n : ℝ) := (le_max_right _ _).trans htail
  have hsize : 16 ≤ μ * p * (n : ℝ) / 2 := by
    have hprod := (div_le_iff₀ (show 0 < μ * p by positivity)).mp hlinear
    nlinarith only [hprod]
  have hlog : 8 / μ ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (8 / μ)) hexp
    simpa only [Real.log_exp] using h
  exact ⟨by exact_mod_cast hn2, hsize, hlog⟩

/-- The logarithmic threshold makes the actual H2 increment scale positive
and bounds it by the exact small-fiber allowance used in the cut estimate. -/
theorem increment_scale_bounds (μ p n : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hlog : 8 / μ ≤ Real.log n) :
    0 < (μ^2 * p / 4096) * n / Real.log n ∧
      (μ^2 * p / 4096) * n / Real.log n ≤
        μ^3 * (p * n / 2) / 16384 := by
  have hlogpos : 0 < Real.log n :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 8 / μ) hlog
  have hW : 0 < (μ^2 * p / 4096) * n / Real.log n := by positivity
  have hprod : 8 ≤ Real.log n * μ := (div_le_iff₀ hμ).mp hlog
  have hscaled := mul_le_mul_of_nonneg_right hprod
    (show 0 ≤ μ^2 * p * n by positivity)
  refine ⟨hW, ?_⟩
  apply (div_le_iff₀ hlogpos).2
  nlinarith only [hscaled]

/-- The pool degree is a positive natural number with the exact rounded
bounds. Only the displayed product lower bound is needed. -/
theorem natural_ceil_pool_bounds (μ m : ℝ) (hsize : 16 ≤ μ * m) :
    0 < ⌈μ * m / 2⌉₊ ∧
      μ * m / 2 ≤ (⌈μ * m / 2⌉₊ : ℝ) ∧
        (⌈μ * m / 2⌉₊ : ℝ) ≤ 9 * μ * m / 16 := by
  have harg : 0 ≤ μ * m / 2 := by nlinarith only [hsize]
  have hlo := Nat.le_ceil (μ * m / 2)
  have hup := Nat.ceil_lt_add_one harg
  have hpos : (0 : ℝ) < (⌈μ * m / 2⌉₊ : ℝ) := by
    nlinarith only [hsize, hlo]
  refine ⟨by exact_mod_cast hpos, hlo, ?_⟩
  nlinarith only [hsize, hup]

/-- The explicit numerical existential prefix needed to instantiate the H2
helper chain. The equalities pin q and d to the displayed constants. -/
theorem explicit_h2_parameter_prefix (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ q : ℝ, 0 < q ∧ q = μ^4 / 65536 ∧
      ∀ p ∈ Set.Ioo 0 q,
        ∃ d : ℝ, 0 < d ∧ d = μ^2 * p / 4096 ∧
          p ≤ μ / 4096 ∧ p ≤ (1 / 8 : ℝ) ∧ p ≤ (1 / 4 : ℝ) ∧
          ∀ᶠ n : ℕ in atTop,
            2 ≤ n ∧ 16 ≤ μ * (p * (n : ℝ) / 2) ∧
              8 / μ ≤ Real.log (n : ℝ) ∧
              0 < d * (n : ℝ) / Real.log (n : ℝ) ∧
              d * (n : ℝ) / Real.log (n : ℝ) ≤
                μ^3 * (p * (n : ℝ) / 2) / 16384 ∧
              0 < ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ ∧
              μ * (p * (n : ℝ) / 2) / 2 ≤
                (⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ : ℝ) ∧
              (⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ : ℝ) ≤
                9 * μ * (p * (n : ℝ) / 2) / 16 := by
  have hchoices := parameter_choices μ hμ hμ1
  refine ⟨μ^4 / 65536, hchoices.1, rfl, ?_⟩
  intro p hp
  obtain ⟨hd, hpmu, hpeight, hpfour⟩ := hchoices.2 p hp
  refine ⟨μ^2 * p / 4096, hd, rfl, hpmu, hpeight, hpfour, ?_⟩
  filter_upwards [eventually_size_and_log_bounds μ p hμ hp.1] with n hn
  obtain ⟨hn2, hsize, hlog⟩ := hn
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hsize' : 16 ≤ μ * (p * (n : ℝ) / 2) := by
    nlinarith only [hsize]
  obtain ⟨hW, hWupper⟩ := increment_scale_bounds μ p (n : ℝ) hμ hp.1 hnpos hlog
  obtain ⟨hK, hKlower, hKupper⟩ :=
    natural_ceil_pool_bounds μ (p * (n : ℝ) / 2) hsize'
  exact ⟨hn2, hsize', hlog, hW, hWupper, hK, hKlower, hKupper⟩

end FleetH2Parameters



/-! Research helper, not an OMA submission. Uncompiled. The arithmetic of
Ore's bipartite factor condition follows from minimum degree and cut density.
The edge-count inequalities are hypotheses to be discharged by double counting.
-/
namespace HourlyFactorResearch

theorem cut_arithmetic {n r h s t e : ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsn : s ≤ n) (htn : t ≤ n)
    (row : s * (r + h - (n - t)) ≤ e)
    (col : t * (r + h - (n - s)) ≤ e)
    (large : h < s → h < t → r * s * t ≤ n * e) :
    r * (s + t - n) ≤ e := by
  by_cases hsum : s + t ≤ n
  · exact (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hsum)).trans he
  by_cases hsmall : s ≤ h
  · have h₁ : r ≤ r + h - (n - t) := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ hs
    have h₃ : r * (s + t - n) ≤ r * s :=
      mul_le_mul_of_nonneg_left (by linarith) hr
    exact h₃.trans (by simpa only [mul_comm s r] using h₂.trans row)
  by_cases hsmall' : t ≤ h
  · have h₁ : r ≤ r + h - (n - s) := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ ht
    have h₃ : r * (s + t - n) ≤ r * t :=
      mul_le_mul_of_nonneg_left (by linarith) hr
    exact h₃.trans (by simpa only [mul_comm t r] using h₂.trans col)
  · have hprod := mul_nonneg (sub_nonneg.mpr hsn) (sub_nonneg.mpr htn)
    have hcross : n * (s + t - n) ≤ s * t := by nlinarith only [hprod]
    have hbound' : n * (r * (s + t - n)) ≤ n * e := by
      calc
        _ = r * (n * (s + t - n)) := by ring
        _ ≤ r * (s * t) := mul_le_mul_of_nonneg_left hcross hr
        _ = r * s * t := by ring
        _ ≤ n * e := large (lt_of_not_ge hsmall) (lt_of_not_ge hsmall')
    exact le_of_mul_le_mul_left hbound' hn

end HourlyFactorResearch

/-!
Complementary finite-relation bridge for the reviewed Erdos743 H2 argument.
The preceding HourlyFactorResearch.cut_arithmetic is an existing, previously
uncompiled owned-repository helper with two explicit multiplication-commutation
repairs. The exact original and narrow derived-copy diff are recorded separately. The new work below discharges its row and column edge-count premises and
produces the literal natural-number cut required by the checked factor bridge.
This source is UNCOMPILED until an exact hosted verification records otherwise.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetFactorCuts

private theorem sum_indicator_eq_card {X : Type*}
    (S : Finset X) (predicate : X → Prop) [DecidablePred predicate] :
    (∑ x ∈ S, if predicate x then (1 : ℝ) else 0) =
      ((S.filter predicate).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem restricted_sum_lower_bound {Y : Type*} [Fintype Y]
    (a : Y → ℝ) (c : ℝ) (hupper : ∀ y, a y ≤ 1)
    (hdegree : c ≤ ∑ y, a y) (T : Finset Y) :
    c - ((Fintype.card Y : ℝ) - (T.card : ℝ)) ≤ ∑ y ∈ T, a y := by
  classical
  have hrest : (∑ y ∈ (Finset.univ : Finset Y) \ T, a y) ≤
      (((Finset.univ : Finset Y) \ T).card : ℝ) := by
    calc
      (∑ y ∈ (Finset.univ : Finset Y) \ T, a y) ≤
          ∑ _y ∈ (Finset.univ : Finset Y) \ T, (1 : ℝ) :=
        Finset.sum_le_sum (fun y _ => hupper y)
      _ = (((Finset.univ : Finset Y) \ T).card : ℝ) := by simp
  have hcardNat : ((Finset.univ : Finset Y) \ T).card + T.card =
      Fintype.card Y := by
    simpa only [Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  have hcard : (((Finset.univ : Finset Y) \ T).card : ℝ) +
      (T.card : ℝ) = (Fintype.card Y : ℝ) := by
    exact_mod_cast hcardNat
  have hsplit := Finset.sum_sdiff (Finset.subset_univ T) (f := a)
  linarith only [hdegree, hrest, hcard, hsplit]

/-- Unit-capacity finite matrices: minimum row/column mass and the displayed
large-rectangle inequality imply every real factor cut. Nonempty X supplies
the positive common side size used by the existing scalar lemma. -/
theorem matrix_cut_bound {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (a : X → Y → ℝ) (r h : ℝ) (hr : 0 ≤ r)
    (bal : Fintype.card X = Fintype.card Y)
    (hentry : ∀ x y, 0 ≤ a x y ∧ a x y ≤ 1)
    (hrow : ∀ x, r + h ≤ ∑ y, a x y)
    (hcol : ∀ y, r + h ≤ ∑ x, a x y)
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      r * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) * (∑ x ∈ S, ∑ y ∈ T, a x y)) :
    ∀ S : Finset X, ∀ T : Finset Y,
      r * ((S.card : ℝ) + (T.card : ℝ) - (Fintype.card X : ℝ)) ≤
        ∑ x ∈ S, ∑ y ∈ T, a x y := by
  classical
  intro S T
  have hn : 0 < (Fintype.card X : ℝ) := by
    have hnNat : 0 < Fintype.card X := Fintype.card_pos
    exact_mod_cast hnNat
  have hs : 0 ≤ (S.card : ℝ) := by positivity
  have ht : 0 ≤ (T.card : ℝ) := by positivity
  have hsn : (S.card : ℝ) ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast Finset.card_le_univ S
  have htn : (T.card : ℝ) ≤ (Fintype.card X : ℝ) := by
    rw [bal]
    exact_mod_cast Finset.card_le_univ T
  have he : 0 ≤ ∑ x ∈ S, ∑ y ∈ T, a x y := by
    apply Finset.sum_nonneg
    intro x hx
    exact Finset.sum_nonneg (fun y _ => (hentry x y).1)
  have lower_row (x : X) :
      r + h - ((Fintype.card X : ℝ) - (T.card : ℝ)) ≤
        ∑ y ∈ T, a x y := by
    simpa only [bal] using
      restricted_sum_lower_bound (a x) (r + h) (fun y => (hentry x y).2)
        (hrow x) T
  have lower_col (y : Y) :
      r + h - ((Fintype.card X : ℝ) - (S.card : ℝ)) ≤
        ∑ x ∈ S, a x y :=
    restricted_sum_lower_bound (fun x => a x y) (r + h)
      (fun x => (hentry x y).2) (hcol y) S
  have row : (S.card : ℝ) *
      (r + h - ((Fintype.card X : ℝ) - (T.card : ℝ))) ≤
        ∑ x ∈ S, ∑ y ∈ T, a x y := by
    calc
      (S.card : ℝ) * (r + h - ((Fintype.card X : ℝ) - (T.card : ℝ))) =
          ∑ _x ∈ S, (r + h - ((Fintype.card X : ℝ) - (T.card : ℝ))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, ∑ y ∈ T, a x y :=
        Finset.sum_le_sum (fun x _ => lower_row x)
  have col : (T.card : ℝ) *
      (r + h - ((Fintype.card X : ℝ) - (S.card : ℝ))) ≤
        ∑ x ∈ S, ∑ y ∈ T, a x y := by
    calc
      (T.card : ℝ) * (r + h - ((Fintype.card X : ℝ) - (S.card : ℝ))) =
          ∑ _y ∈ T, (r + h - ((Fintype.card X : ℝ) - (S.card : ℝ))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ T, ∑ x ∈ S, a x y :=
        Finset.sum_le_sum (fun y _ => lower_col y)
      _ = ∑ x ∈ S, ∑ y ∈ T, a x y := Finset.sum_comm
  exact HourlyFactorResearch.cut_arithmetic hn hr he hs ht hsn htn row col
    (fun hS hT => hlarge S T hS hT)

private theorem rectangle_indicator_sum_eq_card {X Y : Type*}
    (S : Finset X) (T : Finset Y) (R : X → Y → Prop) :
    (∑ x ∈ S, ∑ y ∈ T, if R x y then (1 : ℝ) else 0) =
      (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ) := by
  classical
  calc
    (∑ x ∈ S, ∑ y ∈ T, if R x y then (1 : ℝ) else 0) =
        ∑ pair ∈ S.product T, if R pair.1 pair.2 then (1 : ℝ) else 0 := by
      rw [Finset.product_eq_sprod, Finset.sum_product]
    _ = (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ) :=
      sum_indicator_eq_card (S.product T) (fun pair => R pair.1 pair.2)

/-- Relation form with literal rectangle cardinalities. No cut hypothesis is
assumed for small sets, and k = 0 and empty S or V are permitted. -/
theorem relation_all_cut_of_min_degree_and_large_cut
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (h : ℝ)
    (bal : Fintype.card X = Fintype.card Y)
    (hrow : ∀ x, (k : ℝ) + h ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ))
    (hcol : ∀ y, (k : ℝ) + h ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ)) :
    ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((S.product ((Finset.univ : Finset Y) \ V)).filter
          fun pair => R pair.1 pair.2).card := by
  classical
  let a : X → Y → ℝ := fun x y => if R x y then 1 else 0
  have row_eq (x : X) : (∑ y, a x y) =
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) :=
    sum_indicator_eq_card Finset.univ (fun y => R x y)
  have col_eq (y : Y) : (∑ x, a x y) =
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ) :=
    sum_indicator_eq_card Finset.univ (fun x => R x y)
  have rectangle_eq (S : Finset X) (T : Finset Y) :
      (∑ x ∈ S, ∑ y ∈ T, a x y) =
        (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ) :=
    rectangle_indicator_sum_eq_card S T R
  have hentry : ∀ x y, 0 ≤ a x y ∧ a x y ≤ 1 := by
    intro x y
    by_cases hR : R x y <;> simp [a, hR]
  have rowA (x : X) : (k : ℝ) + h ≤ ∑ y, a x y := by
    rw [row_eq]
    exact hrow x
  have colA (y : Y) : (k : ℝ) + h ≤ ∑ x, a x y := by
    rw [col_eq]
    exact hcol y
  have largeA : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) * (∑ x ∈ S, ∑ y ∈ T, a x y) := by
    intro S T hS hT
    rw [rectangle_eq]
    exact hlarge S T hS hT
  intro S V
  have hbound := matrix_cut_bound a (k : ℝ) h (by positivity) bal hentry
    rowA colA largeA S ((Finset.univ : Finset Y) \ V)
  rw [rectangle_eq] at hbound
  have hcardNat : ((Finset.univ : Finset Y) \ V).card + V.card =
      Fintype.card Y := by
    simpa only [Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V)
  have hcard : (((Finset.univ : Finset Y) \ V).card : ℝ) +
      (V.card : ℝ) = (Fintype.card X : ℝ) := by
    rw [bal]
    exact_mod_cast hcardNat
  have hsize : (S.card : ℝ) + (((Finset.univ : Finset Y) \ V).card : ℝ) -
      (Fintype.card X : ℝ) = (S.card : ℝ) - (V.card : ℝ) := by
    linarith only [hcard]
  rw [hsize] at hbound
  have hreal : (k : ℝ) * (S.card : ℝ) ≤ (k : ℝ) * (V.card : ℝ) +
      (((S.product ((Finset.univ : Finset Y) \ V)).filter
        fun pair => R pair.1 pair.2).card : ℝ) := by
    nlinarith only [hbound]
  exact_mod_cast hreal

/-- The same conclusion written literally for the finite subtype of relation
edges. With left e = e.val.1 and right e = e.val.2, this is the exact all-cut
premise of FleetFactorBridge.exists_matching_pool_of_cut. Endpoint-pair
injectivity follows from Subtype.ext; no parallel edge multiplicity occurs. -/
theorem subtype_edge_all_cut_of_min_degree_and_large_cut
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (h : ℝ)
    (bal : Fintype.card X = Fintype.card Y)
    (hrow : ∀ x, (k : ℝ) + h ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ))
    (hcol : ∀ y, (k : ℝ) + h ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ)) :
    ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((Finset.univ : Finset {pair : X × Y // R pair.1 pair.2}).filter
          fun e => e.val.1 ∈ S ∧ e.val.2 ∉ V).card := by
  classical
  intro S V
  have hcard :
      ((Finset.univ : Finset {pair : X × Y // R pair.1 pair.2}).filter
        fun e => e.val.1 ∈ S ∧ e.val.2 ∉ V).card =
      ((S.product ((Finset.univ : Finset Y) \ V)).filter
        fun pair => R pair.1 pair.2).card := by
    apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      have hedge := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨hedge.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hedge.2⟩⟩,
          e.property⟩
    · intro e he e' he' heq
      exact Subtype.ext heq
    · intro pair hpair
      obtain ⟨hprod, hR⟩ := Finset.mem_filter.mp hpair
      obtain ⟨hS, hT⟩ := Finset.mem_product.mp hprod
      refine ⟨⟨pair, hR⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hS, (Finset.mem_sdiff.mp hT).2⟩
  rw [hcard]
  exact relation_all_cut_of_min_degree_and_large_cut R k h bal hrow hcol hlarge S V

end FleetFactorCuts

end




/-! Research helper. A finite capacity-one bipartite factor via Hall.
The edge type E can also index parallel edges; for a simple graph take E to be
 the subtype of allowed pairs. This is not a catalog proof. -/
namespace FleetFactor
open Finset
open scoped Classical
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

noncomputable def neighbors (left : E → X) (right : E → Y) (k : ℕ) :
    (X × Fin k ⊕ E) → Finset (Y × Fin k ⊕ E)
  | .inl a => (∅ : Finset (Y × Fin k)).disjSum
      (univ.filter fun e => left e = a.1)
  | .inr e => (({right e} : Finset Y) ×ˢ (univ : Finset (Fin k))).disjSum {e}

/-- The natural-number cut form avoids truncated subtraction. V is the set
of right vertices whose slots are already neighbors of private left nodes. -/
theorem gadget_hall (left : E → X) (right : E → Y) (k : ℕ)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        (univ.filter fun e : E => left e ∈ S ∧ right e ∉ V).card)
    (U : Finset (X × Fin k ⊕ E)) :
    U.card ≤ (U.biUnion (neighbors left right k)).card := by
  classical
  let S := U.toLeft.image Prod.fst
  let P := U.toRight
  let V := P.image right
  let Z := (univ : Finset E).filter fun e => left e ∈ S ∧ right e ∉ V
  let N := U.biUnion (neighbors left right k)
  have slots : U.toLeft ⊆ S ×ˢ (univ : Finset (Fin k)) := by
    intro a ha
    exact mem_product.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩, mem_univ _⟩
  have rightSlots : V ×ˢ (univ : Finset (Fin k)) ⊆ N.toLeft := by
    rintro ⟨y,i⟩ hy
    obtain ⟨e,he,hey⟩ := mem_image.mp (mem_product.mp hy).1
    apply mem_toLeft.mpr
    refine mem_biUnion.mpr ⟨Sum.inr e, mem_toRight.mp he, ?_⟩
    simp [neighbors,hey]
  have privateNodes : P ⊆ N.toRight := by
    intro e he
    exact mem_toRight.mpr (mem_biUnion.mpr
      ⟨Sum.inr e, mem_toRight.mp he, by simp [neighbors]⟩)
  have crossNodes : Z ⊆ N.toRight := by
    intro e he
    obtain ⟨a,ha,hae⟩ := mem_image.mp (mem_filter.mp he).2.1
    apply mem_toRight.mpr
    refine mem_biUnion.mpr ⟨Sum.inl a, mem_toLeft.mp ha, ?_⟩
    simpa [neighbors] using hae.symm
  have disj : Disjoint P Z := by
    apply Finset.disjoint_left.mpr
    intro e he hz
    exact (mem_filter.mp hz).2.2 (mem_image.mpr ⟨e,he,rfl⟩)
  have c1 : U.toLeft.card ≤ k * S.card := by
    simpa [mul_comm] using card_le_card slots
  have c2 : k * V.card ≤ N.toLeft.card := by
    simpa [mul_comm] using card_le_card rightSlots
  have c3 : P.card + Z.card ≤ N.toRight.card := by
    rw [← card_union_of_disjoint disj]
    exact card_le_card (union_subset privateNodes crossNodes)
  have cu : U.toLeft.card + P.card = U.card := card_toLeft_add_card_toRight
  have cn : N.toLeft.card + N.toRight.card = N.card := card_toLeft_add_card_toRight
  have hcut : k * S.card ≤ k * V.card + Z.card := cut S V
  change U.card ≤ N.card
  omega

/-- Equal side sizes turn the Hall injection into a bijection, including k=0. -/
theorem exists_auxiliary_equiv (left : E → X) (right : E → Y) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        (univ.filter fun e : E => left e ∈ S ∧ right e ∉ V).card) :
    ∃ f : (X × Fin k ⊕ E) ≃ (Y × Fin k ⊕ E),
      ∀ a, f a ∈ neighbors left right k a := by
  classical
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (neighbors left right k)).mp (gadget_hall left right k cut)
  have cards : Fintype.card (X × Fin k ⊕ E) = Fintype.card (Y × Fin k ⊕ E) := by
    simp [bal]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,cards⟩),hf⟩

/-- Extract a capacity-one factor from an auxiliary perfect matching. -/
theorem factor_of_auxiliary (left : E → X) (right : E → Y) (k : ℕ)
    (f : (X × Fin k ⊕ E) ≃ (Y × Fin k ⊕ E))
    (legal : ∀ a, f a ∈ neighbors left right k a) :
    ∃ F : Finset E,
      (∀ x, (F.filter fun e => left e = x).card = k) ∧
      (∀ y, (F.filter fun e => right e = y).card = k) := by
  classical
  have leftShape (a : X × Fin k) :
      ∃ e : E, f (.inl a) = .inr e ∧ left e = a.1 := by
    have h := legal (.inl a)
    cases he : f (.inl a) with
    | inl b => simp [he,neighbors] at h
    | inr e => exact ⟨e,by first | exact he | rfl,by simpa [he,neighbors] using h⟩
  have rightShape (b : Y × Fin k) :
      ∃ e : E, f (.inr e) = .inl b ∧ right e = b.1 := by
    obtain ⟨a,ha⟩ := f.surjective (.inl b)
    have h := legal a
    rcases a with a | e
    · simp [ha,neighbors] at h
    · refine ⟨e, ha, ?_⟩
      have hb : ∃ i : Fin k, (right e, i) = b := by
        simpa [ha, neighbors] using h
      obtain ⟨i, hi⟩ := hb
      exact congrArg Prod.fst hi
  let selected (e : E) : Prop := ∃ a : X × Fin k, f (.inl a) = .inr e
  have selected_iff (e : E) : selected e ↔ ∃ b : Y × Fin k, f (.inr e) = .inl b := by
    constructor
    · rintro ⟨a,ha⟩
      cases he : f (.inr e) with
      | inl b => exact ⟨b,by first | exact he | rfl⟩
      | inr e' =>
        have ee : e' = e := by simpa [he,neighbors] using legal (.inr e)
        have bad : Sum.inl a = Sum.inr e := f.injective (ha.trans (by simpa [ee] using he.symm))
        cases bad
    · rintro ⟨b,hb⟩
      obtain ⟨a,ha⟩ := f.surjective (.inr e)
      rcases a with a | e'
      · exact ⟨a,ha⟩
      · have ee : e = e' := by simpa [ha,neighbors] using legal (.inr e')
        subst e'
        rw [hb] at ha
        cases ha
  let F := (univ : Finset E).filter selected
  let pickL (x : X) (i : Fin k) := Classical.choose (leftShape (x,i))
  let pickR (y : Y) (i : Fin k) := Classical.choose (rightShape (y,i))
  have leftSpec (x : X) (i : Fin k) :
      f (.inl (x,i)) = .inr (pickL x i) ∧ left (pickL x i) = x :=
    Classical.choose_spec (leftShape (x,i))
  have rightSpec (y : Y) (i : Fin k) :
      f (.inr (pickR y i)) = .inl (y,i) ∧ right (pickR y i) = y :=
    Classical.choose_spec (rightShape (y,i))
  refine ⟨F,?_,?_⟩
  · intro x
    have inj : Function.Injective (pickL x) := by
      intro i j h
      have eq : Sum.inl (x,i) = Sum.inl (x,j) := f.injective
        (calc
          f (.inl (x,i)) = .inr (pickL x i) := (leftSpec x i).1
          _ = .inr (pickL x j) := by rw [h]
          _ = f (.inl (x,j)) := (leftSpec x j).1.symm)
      simpa using eq
    have same : (univ : Finset (Fin k)).image (pickL x) = F.filter (fun e => left e = x) := by
      ext e
      constructor
      · intro he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨(x,i),(leftSpec x i).1⟩⟩,(leftSpec x i).2⟩
      · intro he
        obtain ⟨hf,hx⟩ := mem_filter.mp he
        obtain ⟨⟨z,i⟩,hzi⟩ := (mem_filter.mp hf).2
        have hz : left e = z := by simpa [hzi,neighbors] using legal (.inl (z,i))
        have zx : z = x := hz.symm.trans hx
        have hxi : f (.inl (x, i)) = .inr e := by
          simpa only [zx] using hzi
        exact mem_image.mpr ⟨i, mem_univ _,
          Sum.inr.inj ((leftSpec x i).1.symm.trans hxi)⟩
    rw [← same,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro y
    have inj : Function.Injective (pickR y) := by
      intro i j h
      have eq : Sum.inl (y,i) = Sum.inl (y,j) :=
        calc
          Sum.inl (y,i) = f (.inr (pickR y i)) := (rightSpec y i).1.symm
          _ = f (.inr (pickR y j)) := by rw [h]
          _ = Sum.inl (y,j) := (rightSpec y j).1
      simpa using eq
    have same : (univ : Finset (Fin k)).image (pickR y) = F.filter (fun e => right e = y) := by
      ext e
      constructor
      · intro he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(selected_iff _).2 ⟨(y,i),(rightSpec y i).1⟩⟩,(rightSpec y i).2⟩
      · intro he
        obtain ⟨hf,hy⟩ := mem_filter.mp he
        obtain ⟨⟨z,i⟩,hzi⟩ := (selected_iff e).1 (mem_filter.mp hf).2
        have hz : right e = z := by simpa [hzi,neighbors,eq_comm] using legal (.inr e)
        have zy : z = y := hz.symm.trans hy
        have hyi : f (.inr e) = .inl (y, i) := by
          simpa only [zy] using hzi
        have eq : Sum.inr (pickR y i) = Sum.inr e := f.injective ((rightSpec y i).1.trans hyi.symm)
        exact mem_image.mpr ⟨i,mem_univ _,by simpa using eq⟩
    rw [← same,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-- The sufficient direction of the finite capacity-one factor criterion. -/
theorem exists_factor (left : E → X) (right : E → Y) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        (univ.filter fun e : E => left e ∈ S ∧ right e ∉ V).card) :
    ∃ F : Finset E,
      (∀ x, (F.filter fun e => left e = x).card = k) ∧
      (∀ y, (F.filter fun e => right e = y).card = k) := by
  obtain ⟨f,hf⟩ := exists_auxiliary_equiv left right k bal cut
  exact factor_of_auxiliary left right k f hf

end FleetFactor




/-! Complementary research helper. A finite regular bipartite relation
decomposes into edge-disjoint perfect matchings. This is not the H2 schedule
or a catalog submission. -/

namespace FleetRegular

open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Positive equal degrees imply the full Hall condition. -/
theorem regular_hall (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((univ : Finset X).filter fun x => R x y).card = k)
    (S : Finset X) :
    S.card ≤ (S.biUnion fun x => (univ : Finset Y).filter (R x)).card := by
  classical
  let T := S.biUnion fun x => (univ : Finset Y).filter (R x)
  have rowT (x : X) (hx : x ∈ S) :
      T.bipartiteAbove R x = (univ : Finset Y).filter (R x) := by
    ext y
    simp only [mem_bipartiteAbove, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, h⟩⟩, h⟩
  have count : S.card * k ≤ T.card * k :=
    card_mul_le_card_mul R
      (fun x hx => by rw [rowT x hx, row x])
      (fun y _ => by
        calc
          (S.bipartiteBelow R y).card ≤
              ((univ : Finset X).filter fun x => R x y).card := by
            apply card_le_card
            intro x hx
            exact mem_filter.mpr ⟨mem_univ _, ((mem_bipartiteBelow R).mp hx).2⟩
          _ = k := col y)
  exact Nat.le_of_mul_le_mul_right count hk

/-- A positive regular relation on equal finite sides has a legal equivalence. -/
theorem exists_perfect_matching (R : X → Y → Prop) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y) (hk : 0 < k)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((univ : Finset X).filter fun x => R x y).card = k) :
    ∃ f : X ≃ Y, ∀ x, R x (f x) := by
  classical
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun x => (univ : Finset Y).filter (R x))).mp
      (regular_hall R k hk row col)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, bal⟩), ?_⟩
  intro x
  exact (mem_filter.mp (hf x)).2

/-- Every finite regular balanced bipartite relation is a union of k
pointwise edge-disjoint legal perfect matchings. No nonempty-side hypothesis
is needed for this indexed-family statement. -/
theorem exists_decomposition (R : X → Y → Prop) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((univ : Finset X).filter fun x => R x y).card = k) :
    ∃ σ : Fin k → (X ≃ Y),
      (∀ i x, R x (σ i x)) ∧
      (∀ i j x, σ i x = σ j x → i = j) := by
  classical
  induction k generalizing R with
  | zero =>
      refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ k ih =>
      obtain ⟨f, hf⟩ := exists_perfect_matching R (k + 1) bal (Nat.succ_pos _) row col
      let R' : X → Y → Prop := fun x y => R x y ∧ y ≠ f x
      letI : DecidableRel R' := fun _ _ => Classical.propDecidable _
      have row' (x : X) : ((univ : Finset Y).filter (R' x)).card = k := by
        have erase_eq : (univ : Finset Y).filter (R' x) =
            ((univ : Finset Y).filter (R x)).erase (f x) := by
          ext y
          simp [R', and_comm]
        rw [erase_eq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hf x⟩), row x]
        exact Nat.add_sub_cancel k 1
      have col' (y : Y) : ((univ : Finset X).filter fun x => R' x y).card = k := by
        have erase_eq : (univ : Finset X).filter (fun x => R' x y) =
            ((univ : Finset X).filter fun x => R x y).erase (f.symm y) := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_erase]
          change (R x y ∧ y ≠ f x) ↔ (x ≠ f.symm y ∧ R x y)
          constructor
          · rintro ⟨hxy, hne⟩
            refine ⟨?_, hxy⟩
            intro hx
            apply hne
            simp [hx]
          · rintro ⟨hne, hxy⟩
            refine ⟨hxy, ?_⟩
            intro hy
            exact hne (f.eq_symm_apply.mpr hy.symm)
        have hmem : f.symm y ∈ (univ : Finset X).filter fun x => R x y := by
          exact mem_filter.mpr ⟨mem_univ _, by simpa using hf (f.symm y)⟩
        rw [erase_eq, card_erase_of_mem hmem, col y]
        exact Nat.add_sub_cancel k 1
      obtain ⟨σ, hlegal, hdisjoint⟩ := ih R' row' col'
      refine ⟨Fin.cases f σ, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hf
        · intro x
          exact (hlegal j x).1
      · intro i j x
        refine Fin.cases ?_ (fun a => ?_) i
        · refine Fin.cases ?_ (fun b => ?_) j
          · exact fun _ => rfl
          · intro h
            exact False.elim ((hlegal b x).2 h.symm)
        · refine Fin.cases ?_ (fun b => ?_) j
          · intro h
            exact False.elim ((hlegal a x).2 h)
          · intro h
            exact congrArg Fin.succ (hdisjoint a b x h)

/-- A pointwise edge-disjoint legal family of k matchings covers every edge
when every row of the relation has exactly k elements. -/
theorem decomposition_covers (R : X → Y → Prop) (k : ℕ)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (σ : Fin k → (X ≃ Y))
    (legal : ∀ i x, R x (σ i x))
    (disjoint : ∀ i j x, σ i x = σ j x → i = j) :
    ∀ x y, R x y ↔ ∃ i, σ i x = y := by
  classical
  intro x y
  have inj : Function.Injective (fun i => σ i x) := fun i j h => disjoint i j x h
  have image_eq : (univ : Finset (Fin k)).image (fun i => σ i x) =
      (univ : Finset Y).filter (R x) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _, legal i x⟩
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, row x]
  constructor
  · intro h
    have hy : y ∈ (univ : Finset (Fin k)).image (fun i => σ i x) := by
      rw [image_eq]
      exact mem_filter.mpr ⟨mem_univ _, h⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp hy
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact legal i x

end FleetRegular




/-! Research helper: a nonempty finite pool from an edge-disjoint family.
This does not establish the global guest-colored matching schedule. -/
namespace FleetMatchingPool
open Finset
open scoped Classical

theorem matching_pool {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (σ : Fin k → X ≃ Y)
    (legal : ∀ i x, R x (σ i x))
    (edge_disjoint : ∀ i j x, σ i x = σ j x → i = j) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  classical
  let P := (univ : Finset (Fin k)).image σ
  have inj : Function.Injective σ := by
    intro i j hij
    exact edge_disjoint i j (Classical.arbitrary X)
      (congrArg (fun f : X ≃ Y => f (Classical.arbitrary X)) hij)
  have count : P.card = k := by
    simpa [P] using card_image_of_injective (univ : Finset (Fin k)) inj
  have sparse (x : X) (y : Y) : (P.filter fun f => f x = y).card ≤ 1 := by
    apply card_le_one.mpr
    intro f hf g hg
    obtain ⟨hf, hfy⟩ := mem_filter.mp hf
    obtain ⟨hg, hgy⟩ := mem_filter.mp hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    obtain ⟨j, _, rfl⟩ := mem_image.mp hg
    exact congrArg σ (edge_disjoint i j x (hfy.trans hgy.symm))
  refine ⟨P, count, card_pos.mp (count ▸ hk), ?_, sparse, ?_⟩
  · intro f hf x
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    exact legal i x
  · intro x y
    rw [count]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast sparse x y) (Nat.cast_nonneg k)

end FleetMatchingPool


namespace FleetRegular
open scoped Classical

/-- A positive regular balanced bipartite relation has a uniform finite pool
of legal perfect matchings with edge marginals bounded by the reciprocal degree.
Nonempty X is needed for the pool to have k distinct elements. -/
theorem exists_matching_pool {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (bal : Fintype.card X = Fintype.card Y)
    (row : ∀ x, ((Finset.univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((Finset.univ : Finset X).filter (fun x => R x y)).card = k) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  obtain ⟨σ, legal, disjoint⟩ := exists_decomposition R k bal row col
  exact FleetMatchingPool.matching_pool R k hk σ legal disjoint

end FleetRegular


/-! Complementary research component. Combine the finite indexed-edge factor
criterion with the regular-relation matching pool. Endpoint-pair injectivity
is essential: parallel edge indices cannot be collapsed into a simple relation
while preserving degree. This component does not prove the global H2 schedule.
Dependencies: the checked HallFactor and RegularMatchingPool components. -/

namespace FleetFactorBridge

open Finset
open scoped Classical

/-- A simple finite bipartite edge system satisfying every k-factor cut
inequality has a k-element pool of legal perfect matchings, with no original
endpoint pair occurring in more than one member of the pool. -/
theorem exists_matching_pool_of_cut
    {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] [Nonempty X]
    (left : E → X) (right : E → Y)
    (simple : Function.Injective fun e => (left e, right e))
    (k : ℕ) (hk : 0 < k)
    (bal : Fintype.card X = Fintype.card Y)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((univ : Finset E).filter fun e => left e ∈ S ∧ right e ∉ V).card) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, ∃ e : E, left e = x ∧ right e = f x) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  classical
  obtain ⟨F, rowF, colF⟩ := FleetFactor.exists_factor left right k bal cut
  let R : X → Y → Prop := fun x y => ∃ e ∈ F, left e = x ∧ right e = y
  letI : DecidableRel R := fun _ _ => Classical.propDecidable _
  have rowR (x : X) : ((univ : Finset Y).filter (R x)).card = k := by
    have image_eq : (F.filter fun e => left e = x).image right =
        (univ : Finset Y).filter (R x) := by
      ext y
      constructor
      · intro hy
        obtain ⟨e, he, rfl⟩ := mem_image.mp hy
        obtain ⟨he, hx⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_univ _, ⟨e, he, hx, rfl⟩⟩
      · intro hy
        obtain ⟨e, he, hx, hy⟩ := (mem_filter.mp hy).2
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩, hy⟩
    have inj : Set.InjOn right (F.filter fun e => left e = x) := by
      intro e he e' he' hright
      apply simple
      apply Prod.ext
      · exact (mem_filter.mp he).2.trans (mem_filter.mp he').2.symm
      · exact hright
    rw [← image_eq, card_image_of_injOn inj, rowF x]
  have colR (y : Y) : ((univ : Finset X).filter fun x => R x y).card = k := by
    have image_eq : (F.filter fun e => right e = y).image left =
        (univ : Finset X).filter (fun x => R x y) := by
      ext x
      constructor
      · intro hx
        obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        obtain ⟨he, hy⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_univ _, ⟨e, he, rfl, hy⟩⟩
      · intro hx
        obtain ⟨e, he, hx, hy⟩ := (mem_filter.mp hx).2
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hy⟩, hx⟩
    have inj : Set.InjOn left (F.filter fun e => right e = y) := by
      intro e he e' he' hleft
      apply simple
      apply Prod.ext
      · exact hleft
      · exact (mem_filter.mp he).2.trans (mem_filter.mp he').2.symm
    rw [← image_eq, card_image_of_injOn inj, colF y]
  obtain ⟨P, hcard, hne, hlegal, hsingle, hfreq⟩ :=
    FleetRegular.exists_matching_pool R k hk bal rowR colR
  refine ⟨P, hcard, hne, ?_, hsingle, hfreq⟩
  intro f hf x
  obtain ⟨e, _, hx, hy⟩ := hlegal f hf x
  exact ⟨e, hx, hy⟩

end FleetFactorBridge



/-! Compose the finite degree/density cut bridge with the unchanged checked
factor-to-pool proof. The hypotheses are expanded relation degree and rectangle
counts, not an assumed all-cut condition. This additional statement is
UNCOMPILED until exact hosted evidence records its acceptance. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetFactorCuts

/-- A finite balanced relation with the displayed minimum degrees and large
rectangle bounds has a nonempty pool of k legal, edge-disjoint bijections.
The edge marginal is at most the reciprocal pool size. -/
theorem exists_matching_pool_of_min_degree_and_large_cut
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k) (h : ℝ)
    (bal : Fintype.card X = Fintype.card Y)
    (hrow : ∀ x, (k : ℝ) + h ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ))
    (hcol : ∀ y, (k : ℝ) + h ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ)) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  classical
  let E := {pair : X × Y // R pair.1 pair.2}
  let left : E → X := fun e => e.val.1
  let right : E → Y := fun e => e.val.2
  have simple : Function.Injective fun e : E => (left e, right e) := by
    intro e e' heq
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  obtain ⟨P, hcard, hne, hlegal, hsingle, hfreq⟩ :=
    _root_.FleetFactorBridge.exists_matching_pool_of_cut left right simple k hk bal
      (subtype_edge_all_cut_of_min_degree_and_large_cut R k h bal hrow hcol hlarge)
  refine ⟨P, hcard, hne, ?_, hsingle, hfreq⟩
  intro f hf x
  obtain ⟨e, hx, hy⟩ := hlegal f hf x
  have he : R (left e) (right e) := e.property
  simpa only [hx, hy] using he

end FleetFactorCuts

end


/-!
UNCOMPILED composition from a labelled initial relation and bounded residual
deletions to an actual matching pool. Append after FleetIncidence,
FleetVarianceCuts, FleetH2Parameters, and FleetFactorCuts dependencies.
The original relation R is fixed; all second moments are computed in R.
Only the explicit lost-edge bounds depend on the residual relation R'.
This is not an instantiation of the full H2 leaf/history statement.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetResidualPool

private theorem sum_indicator_eq_card {X : Type*}
    (S : Finset X) (P : X → Prop) [DecidablePred P] :
    (∑ x ∈ S, if P x then (1 : ℝ) else 0) =
      ((S.filter P).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem filter_card_split_loss {X : Type*}
    (S : Finset X) (P Q : X → Prop) [DecidablePred P] [DecidablePred Q]
    (hsub : ∀ x, Q x → P x) :
    ((S.filter P).card : ℝ) = ((S.filter Q).card : ℝ) +
      ((S.filter fun x => P x ∧ ¬ Q x).card : ℝ) := by
  classical
  calc
    ((S.filter P).card : ℝ) =
        ∑ x ∈ S, if P x then (1 : ℝ) else 0 :=
      (sum_indicator_eq_card S P).symm
    _ = ∑ x ∈ S, ((if Q x then (1 : ℝ) else 0) +
        (if P x ∧ ¬ Q x then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hQ : Q x
      · simp [hQ, hsub x hQ]
      · by_cases hP : P x <;> simp [hP, hQ]
    _ = ((S.filter Q).card : ℝ) +
        ((S.filter fun x => P x ∧ ¬ Q x).card : ℝ) := by
      rw [Finset.sum_add_distrib, sum_indicator_eq_card, sum_indicator_eq_card]

private theorem restricted_loss_bound {X : Type*} [Fintype X]
    (S : Finset X) (P Q : X → Prop) [DecidablePred P] [DecidablePred Q]
    (hsub : ∀ x, Q x → P x) (B : ℝ)
    (hloss : (((Finset.univ : Finset X).filter
      fun x => P x ∧ ¬ Q x).card : ℝ) ≤ B) :
    ((S.filter P).card : ℝ) - B ≤ ((S.filter Q).card : ℝ) := by
  classical
  have hsubset : (S.filter fun x => P x ∧ ¬ Q x) ⊆
      ((Finset.univ : Finset X).filter fun x => P x ∧ ¬ Q x) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hmono : ((S.filter fun x => P x ∧ ¬ Q x).card : ℝ) ≤
      (((Finset.univ : Finset X).filter fun x => P x ∧ ¬ Q x).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have hsplit := filter_card_split_loss S P Q hsub
  linarith only [hsplit, hmono, hloss]

private theorem rectangle_column_sum_eq_card {X Y : Type*}
    (S : Finset X) (T : Finset Y) (R : X → Y → Prop) [DecidableRel R] :
    (∑ y ∈ T, ((S.filter fun x => R x y).card : ℝ)) =
      (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ) := by
  classical
  calc
    (∑ y ∈ T, ((S.filter fun x => R x y).card : ℝ)) =
        ∑ y ∈ T, ∑ x ∈ S, if R x y then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      exact (sum_indicator_eq_card S (fun x => R x y)).symm
    _ = ∑ x ∈ S, ∑ y ∈ T, if R x y then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ pair ∈ S.product T,
        if R pair.1 pair.2 then (1 : ℝ) else 0 := by
      rw [Finset.product_eq_sprod, Finset.sum_product]
    _ = (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ) :=
      sum_indicator_eq_card (S.product T) (fun pair => R pair.1 pair.2)

/-- A labelled initial relation with the H2 degree/codegree bounds retains
a uniform finite matching pool after row and column losses at most mu^2*m/128.
All assumptions and the natural ceiling pool size are written literally. -/
theorem exists_matching_pool_of_labelled_residual_bounds
    {X Y Label : Type*} [Fintype X] [Fintype Y]
    (label : X → Label) (R R' : X → Y → Prop)
    (μ p m W : ℝ) (hμ : 0 < μ) (hμOne : μ ≤ 1)
    (hp : 0 ≤ p) (hm : 0 < m) (hW : 0 ≤ W)
    (hpSmall : p ≤ μ / 4096)
    (hWsmall : W ≤ μ ^ 3 * m / 16384) (hsize : 16 ≤ μ * m)
    (bal : Fintype.card X = Fintype.card Y)
    (hcard : (1 - p) * m ≤ (Fintype.card Y : ℝ) ∧
      (Fintype.card Y : ℝ) ≤ (1 + p) * m)
    (hcap : ∀ k, (((Finset.univ : Finset X).filter
      fun x => label x = k).card : ℝ) ≤ W)
    (hrow : ∀ x, (1 - p) * μ * m ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) ∧
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) ≤
        (1 + p) * μ * m)
    (hcol : ∀ y, (1 - p) * μ * m ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hdiff : ∀ x x', label x ≠ label x' →
      (((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (1 + p) * μ ^ 2 * m)
    (hsub : ∀ x y, R' x y → R x y)
    (hrowLoss : ∀ x, (((Finset.univ : Finset Y).filter
      fun y => R x y ∧ ¬ R' x y).card : ℝ) ≤ μ ^ 2 * m / 128)
    (hcolLoss : ∀ y, (((Finset.univ : Finset X).filter
      fun x => R x y ∧ ¬ R' x y).card : ℝ) ≤ μ ^ 2 * m / 128) :
    ∃ P : Finset (X ≃ Y),
      P.card = ⌈μ * m / 2⌉₊ ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R' x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (⌈μ * m / 2⌉₊ : ℝ) := by
  classical
  let degree : ℕ := ⌈μ * m / 2⌉₊
  obtain ⟨hdegreePos, hdegreeLower, hdegreeUpper⟩ :=
    FleetH2Parameters.natural_ceil_pool_bounds μ m hsize
  have hk : 0 < degree := hdegreePos
  have hkUpper : (degree : ℝ) ≤ 9 * μ * m / 16 := hdegreeUpper
  have hpEighth : p ≤ (1 / 8 : ℝ) := by nlinarith only [hpSmall, hμOne]
  have hpOne : p ≤ 1 := by linarith only [hpEighth]
  have hμm : 0 ≤ μ * m := by positivity
  have hNlower : (1 - p) * m ≤ (Fintype.card X : ℝ) := by
    simpa only [bal] using hcard.1
  have hNseven : (7 / 8 : ℝ) * m ≤ (Fintype.card X : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hpEighth hm.le
    nlinarith only [h, hNlower]
  have hNpos : 0 < (Fintype.card X : ℝ) :=
    lt_of_lt_of_le (by positivity) hNseven
  have hNnat : 0 < Fintype.card X := by exact_mod_cast hNpos
  have hUniv : 0 < (Finset.univ : Finset X).card := by
    simpa only [Finset.card_univ] using hNnat
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hUniv
  letI : Nonempty X := ⟨x0⟩

  -- Numerical capacity bounds are kept inside this substantive composition.
  have hpTerm : p * μ * m ≤ μ * m / 8 := by
    have h := mul_le_mul_of_nonneg_right hpEighth hμm
    nlinarith only [h]
  have hmuTerm : μ ^ 2 * m / 128 ≤ μ * m / 128 := by
    have h := mul_le_mul_of_nonneg_right hμOne hμm
    nlinarith only [h]
  have hresidualMargin : 111 * μ * m / 128 ≤
      (1 - p) * μ * m - μ ^ 2 * m / 128 := by
    nlinarith only [hpTerm, hmuTerm]
  have hdegreeMargin : (degree : ℝ) + μ * m / 8 ≤ 111 * μ * m / 128 := by
    nlinarith only [hkUpper, hμm]
  have hdegreeAllowance : (degree : ℝ) + μ * m / 8 ≤
      (1 - p) * μ * m - μ ^ 2 * m / 128 :=
    hdegreeMargin.trans hresidualMargin
  have hdegreeDensity : (degree : ℝ) ≤
      (13 * μ / 16) * (Fintype.card X : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hNseven
      (show 0 ≤ 13 * μ / 16 by positivity)
    nlinarith only [hkUpper, h, hμm]

  have rowAfter (x : X) : (degree : ℝ) + μ * m / 8 ≤
      (((Finset.univ : Finset Y).filter fun y => R' x y).card : ℝ) := by
    have hkeep := restricted_loss_bound (Finset.univ : Finset Y)
      (R x) (R' x) (hsub x) (μ ^ 2 * m / 128) (hrowLoss x)
    nlinarith only [hdegreeAllowance, (hrow x).1, hkeep]
  have colAfter (y : Y) : (degree : ℝ) + μ * m / 8 ≤
      (((Finset.univ : Finset X).filter fun x => R' x y).card : ℝ) := by
    have hkeep := restricted_loss_bound (Finset.univ : Finset X)
      (fun x => R x y) (fun x => R' x y) (fun x => hsub x y)
      (μ ^ 2 * m / 128) (hcolLoss y)
    nlinarith only [hdegreeAllowance, hcol y, hkeep]

  have allCodegree (x x' : X) :
      (((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (1 + p) * μ * m := by
    have hsubset : ((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y) ⊆
        ((Finset.univ : Finset Y).filter fun y => R x y) := by
      intro y hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
    have hmono :
        (((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    exact hmono.trans (hrow x).2
  have subsetFiber (S : Finset X) (k : Label) :
      ((S.filter fun x => label x = k).card : ℝ) ≤ W := by
    have hsubset : (S.filter fun x => label x = k) ⊆
        ((Finset.univ : Finset X).filter fun x => label x = k) := by
      intro x hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    have hmono : ((S.filter fun x => label x = k).card : ℝ) ≤
        (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    exact hmono.trans (hcap k)

  have largeAfter : ∀ S : Finset X, ∀ T : Finset Y,
      μ * m / 8 < (S.card : ℝ) → μ * m / 8 < (T.card : ℝ) →
      (degree : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R' pair.1 pair.2).card : ℝ) := by
    intro S T hS hT
    have hvariance := FleetIncidence.incidence_second_moment_bound
      S (Finset.univ : Finset Y) label R μ p m W hμ.le hp hm.le
      (subsetFiber S)
      (by simpa only [Finset.card_univ] using hcard.2)
      (fun x _ => (hrow x).1)
      (fun x _ x' _ hne => hdiff x x' hne)
      (fun x _ x' _ => allCodegree x x')
    have hkeep (y : Y) :
        ((S.filter fun x => R x y).card : ℝ) - μ ^ 2 * m / 128 ≤
          ((S.filter fun x => R' x y).card : ℝ) :=
      restricted_loss_bound S (fun x => R x y) (fun x => R' x y)
        (fun x => hsub x y) (μ ^ 2 * m / 128) (hcolLoss y)
    have hcutSum := FleetVarianceCuts.large_cut_after_bounded_deletion
      (Finset.univ : Finset Y) T (Finset.subset_univ T)
      (fun y => ((S.filter fun x => R x y).card : ℝ))
      (fun y => ((S.filter fun x => R' x y).card : ℝ))
      μ p m W (S.card : ℝ) hμ.le hp hm.le hW hpSmall hpOne hWsmall
      hS.le hT.le hvariance (fun y _ => hkeep y)
    have hrectangle :
        (13 * μ / 16) * (S.card : ℝ) * (T.card : ℝ) ≤
          (((S.product T).filter fun pair => R' pair.1 pair.2).card : ℝ) := by
      calc
        (13 * μ / 16) * (S.card : ℝ) * (T.card : ℝ) ≤
            ∑ y ∈ T, ((S.filter fun x => R' x y).card : ℝ) := hcutSum
        _ = (((S.product T).filter fun pair => R' pair.1 pair.2).card : ℝ) :=
          rectangle_column_sum_eq_card S T R'
    calc
      (degree : ℝ) * (S.card : ℝ) * (T.card : ℝ) =
          (degree : ℝ) * ((S.card : ℝ) * (T.card : ℝ)) := by ring
      _ ≤ ((13 * μ / 16) * (Fintype.card X : ℝ)) *
          ((S.card : ℝ) * (T.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hdegreeDensity (by positivity)
      _ = (Fintype.card X : ℝ) *
          ((13 * μ / 16) * (S.card : ℝ) * (T.card : ℝ)) := by ring
      _ ≤ (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R' pair.1 pair.2).card : ℝ) :=
        mul_le_mul_of_nonneg_left hrectangle (by positivity)

  simpa only [degree] using
    (FleetFactorCuts.exists_matching_pool_of_min_degree_and_large_cut
      R' degree hk (μ * m / 8) bal rowAfter colAfter largeAfter)

end FleetResidualPool

end



/-!
UNCOMPILED complementary helpers for the actual omitted-leaf domain in
Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2.

The cardinality bridge identifies the source's Nat.card weights. The
reconstruction bridge starts from explicit completed-schedule outputs;
it does not assert that such a schedule exists or that H2 is proved.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetLeafTokens

abbrev AtHost {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) :=
  {t : Sigma Leaf // host t.1 t.2 = u}

/-- Host-local tokens are exactly the dependent sum of the original leaf
fibers at that host. No replacement or copying of the leaf domain occurs. -/
def host_fiber_equiv {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) :
    AtHost Leaf host u ≃ (Σ k : K, {x : Leaf k // host k x = u}) where
  toFun t := ⟨t.val.1, ⟨t.val.2, t.property⟩⟩
  invFun t := ⟨⟨t.1, t.2.val⟩, t.2.property⟩
  left_inv := by
    rintro ⟨⟨k, x⟩, hx⟩
    rfl
  right_inv := by
    rintro ⟨k, ⟨x, hx⟩⟩
    rfl

/-- Restricting host-local tokens to one guest recovers that guest's exact
original omitted-leaf host fiber. -/
def guest_fiber_equiv {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) (k : K) :
    {t : AtHost Leaf host u // t.val.1 = k} ≃
      {x : Leaf k // host k x = u} where
  toFun := by
    rintro ⟨⟨⟨l, x⟩, hx⟩, hl⟩
    change l = k at hl
    subst l
    exact ⟨x, hx⟩
  invFun x := ⟨⟨⟨k, x.val⟩, x.property⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨l, x⟩, hx⟩, hl⟩
    change l = k at hl
    subst l
    rfl
  right_inv := by
    rintro ⟨x, hx⟩
    rfl

/-- Total token counts, exact guest fibers, subset fiber bounds, and positive
weight from an actual token. These are the four source-facing count facts. -/
theorem token_fiber_card_data {K H : Type*} [Fintype K]
    (Leaf : K → Type*) [∀ k, Fintype (Leaf k)]
    (host : (k : K) → Leaf k → H) :
    (∀ u, Nat.card (AtHost Leaf host u) =
      ∑ k, Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u k, Nat.card {t : AtHost Leaf host u // t.val.1 = k} =
      Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u (Q : Finset (AtHost Leaf host u)) k,
      (Q.filter fun t => t.val.1 = k).card ≤
        Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ k (x : Leaf k), 0 < Nat.card {y : Leaf k // host k y = host k x}) := by
  classical
  have htotal (u : H) : Nat.card (AtHost Leaf host u) =
      ∑ k, Nat.card {x : Leaf k // host k x = u} := by
    rw [Nat.card_congr (host_fiber_equiv Leaf host u)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hguest (u : H) (k : K) :
      Nat.card {t : AtHost Leaf host u // t.val.1 = k} =
        Nat.card {x : Leaf k // host k x = u} :=
    Nat.card_congr (guest_fiber_equiv Leaf host u k)
  have hsubset (u : H) (Q : Finset (AtHost Leaf host u)) (k : K) :
      (Q.filter fun t => t.val.1 = k).card ≤
        Nat.card {x : Leaf k // host k x = u} := by
    have hsub : Q.filter (fun t => t.val.1 = k) ⊆
        (Finset.univ : Finset (AtHost Leaf host u)).filter (fun t => t.val.1 = k) := by
      intro t ht
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2⟩
    have hc := Finset.card_le_card hsub
    have hfull :
        ((Finset.univ : Finset (AtHost Leaf host u)).filter
          (fun t => t.val.1 = k)).card =
        Nat.card {t : AtHost Leaf host u // t.val.1 = k} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hfull, hguest u k] at hc
    exact hc
  have hpositive (k : K) (x : Leaf k) :
      0 < Nat.card {y : Leaf k // host k y = host k x} := by
    letI : Nonempty {y : Leaf k // host k y = host k x} := ⟨⟨x, rfl⟩⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  exact ⟨htotal, hguest, hsubset, hpositive⟩

/-- Reconstruct guest embeddings from a completed legal schedule. Local
injectivity handles equal hosts; chronological freshness handles unequal
hosts. The same local injectivity gives the required guest-label implication. -/
theorem reconstruct_embeddings {K H V : Type*} [LinearOrder H]
    (Leaf : K → Type*) (host : (k : K) → Leaf k → H)
    (dest : Sigma Leaf → V) (D : H → Finset V) (A : K → Finset V)
    (hlocal : ∀ u,
      Function.Injective (fun t : AtHost Leaf host u => dest t.val))
    (hallowed : ∀ t : Sigma Leaf, dest t ∈ D (host t.1 t.2) ∩ A t.1)
    (hfresh : ∀ k (x y : Leaf k), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : K) → Leaf k ↪ V,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  classical
  have equal_of_host_and_dest (t t' : Sigma Leaf)
      (hh : host t.1 t.2 = host t'.1 t'.2) (hd : dest t = dest t') : t = t' := by
    have he : (⟨t, rfl⟩ : AtHost Leaf host (host t.1 t.2)) =
        ⟨t', hh.symm⟩ := hlocal (host t.1 t.2) hd
    exact congrArg Subtype.val he
  have hinjective (k : K) : Function.Injective (fun x : Leaf k => dest ⟨k, x⟩) := by
    intro x y he
    by_cases hh : host k x = host k y
    · have ht := equal_of_host_and_dest ⟨k, x⟩ ⟨k, y⟩ hh he
      exact eq_of_heq (Sigma.mk.inj ht).2
    · rcases lt_or_gt_of_ne hh with hlt | hgt
      · exact False.elim (hfresh k x y hlt he)
      · exact False.elim (hfresh k y x hgt he.symm)
  let g (k : K) : Leaf k ↪ V := ⟨fun x => dest ⟨k, x⟩, hinjective k⟩
  refine ⟨g, ?_, ?_⟩
  · intro k x
    exact hallowed ⟨k, x⟩
  · intro k l x y hh hd
    exact congrArg (fun t : Sigma Leaf => t.1)
      (equal_of_host_and_dest ⟨k, x⟩ ⟨l, y⟩ hh hd)

/-- The counting bridge instantiated on exactly the source's omitted leaves
and Nat.card weight definition. In particular, an actual token establishes
the positive-weight premise of the source's conditional degree estimates. -/
theorem h2_token_fibers (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n) :
    let w (u : Fin n) (k : Set.Icc 2 n) :=
      Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
    (∀ u, Nat.card
      {t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u} =
      ∑ k, w u k) ∧
    (∀ u k, Nat.card
      {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
        host token.1 token.2 = u} // t.val.1 = k} = w u k) ∧
    (∀ u (Q : Finset
      {t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u}) k,
      (Q.filter fun t => t.val.1 = k).card ≤ w u k) ∧
    (∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}), 0 < w (host k x) k) := by
  classical
  obtain ⟨htotal, hguest, hsubset, hpositive⟩ :=
    token_fiber_card_data (fun k : Set.Icc 2 n => {v : Fin k // v ∉ C k}) host
  refine ⟨htotal, hguest, ?_, hpositive⟩
  intro u Q k
  have hsub : Q.filter (fun t => t.val.1 = k) ⊆
      (Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter (fun t => t.val.1 = k) := by
    intro t ht
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
  have hbound := Finset.card_le_card hsub
  have hfull :
      ((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter (fun t => t.val.1 = k)).card =
      Nat.card
        {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host token.1 token.2 = u} // t.val.1 = k} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hfull, hguest u k] at hbound
  exact hbound

/-- Exactly the concluding existential of H2, reconstructed on its original
dependent omitted-leaf domain from explicit completed-schedule outputs. -/
theorem h2_output_of_legal_schedule (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (dest : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n)
    (hlocal : ∀ u, Function.Injective
      (fun t : {token : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
        host token.1 token.2 = u} => dest t.val))
    (hallowed : ∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}),
      dest ⟨k, x⟩ ∈ D (host k x) ∩ A k)
    (hfresh : ∀ (k : Set.Icc 2 n) (x y : {v : Fin k // v ∉ C k}), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  classical
  obtain ⟨g, hg, hseparate⟩ :=
    reconstruct_embeddings (fun k : Set.Icc 2 n => {v : Fin k // v ∉ C k})
      host dest D A hlocal
      (by
        rintro ⟨k, x⟩
        simpa only [Finset.mem_inter] using hallowed k x)
      hfresh
  refine ⟨g, ?_, hseparate⟩
  intro k x
  simpa only [Finset.mem_inter] using hg k x

end FleetLeafTokens

end


/-!
UNCOMPILED exact counts for the source-specific allowed and residual relations.
The right side is the actual subtype of D. The H2 wrapper retains the original
dependent omitted-leaf domain and derives positivity from an actual token.
Append after FleetLeafTokens; no averaged-count or independence assumption is used.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetAllowedIncidence

private theorem indicator_sum_nat {X : Type*}
    (S : Finset X) (P : X → Prop) [DecidablePred P] :
    (∑ x ∈ S, if P x then (1 : ℕ) else 0) = (S.filter P).card := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem subtype_filter_card {V : Type*} [Fintype V]
    (D : Finset V) (P : V → Prop) [DecidablePred P] :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter fun y => P y.val).card =
      (D.filter P).card := by
  classical
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨y.property, (Finset.mem_filter.mp hy).2⟩
  · intro y hy y' hy' heq
    exact Subtype.ext heq
  · intro y hy
    refine ⟨⟨y, (Finset.mem_filter.mp hy).1⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩

private theorem card_label_filter {X K : Type*} [Fintype X] [Fintype K]
    (label : X → K) (P : K → Prop) [DecidablePred P] :
    ((Finset.univ : Finset X).filter fun x => P (label x)).card =
      ∑ k, if P k then
        ((Finset.univ : Finset X).filter fun x => label x = k).card else 0 := by
  classical
  symm
  calc
    (∑ k, if P k then
        ((Finset.univ : Finset X).filter fun x => label x = k).card else 0) =
        ∑ k, ∑ x, if label x = k then (if P k then (1 : ℕ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hP : P k
      · simp only [if_pos hP]
        exact (indicator_sum_nat Finset.univ (fun x => label x = k)).symm
      · simp only [if_neg hP, ite_self, Finset.sum_const_zero]
    _ = ∑ x, ∑ k, if label x = k then (if P k then (1 : ℕ) else 0) else 0 :=
      Finset.sum_comm
    _ = ∑ x, if P (label x) then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      calc
        (∑ k, if label x = k then (if P k then (1 : ℕ) else 0) else 0) =
            (if label x = label x then (if P (label x) then (1 : ℕ) else 0)
              else 0) := by
          apply Finset.sum_eq_single_of_mem (label x) (Finset.mem_univ _)
          intro k hk hne
          simp only [if_neg (Ne.symm hne)]
        _ = (if P (label x) then (1 : ℕ) else 0) := by simp
    _ = ((Finset.univ : Finset X).filter fun x => P (label x)).card :=
      indicator_sum_nat Finset.univ (fun x => P (label x))

/-- A row of the actual destination-subtype relation is the literal allowed
intersection from H2. No bijection to an unrelated destination domain is used. -/
theorem row_card_eq_intersection {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A : K → Finset V) (x : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x)).card = (D ∩ A (label x)).card := by
  classical
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    exact Finset.mem_inter.mpr ⟨y.property, (Finset.mem_filter.mp hy).2⟩
  · intro y hy y' hy' heq
    exact Subtype.ext heq
  · intro y hy
    obtain ⟨hyD, hyA⟩ := Finset.mem_inter.mp hy
    exact ⟨⟨y, hyD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA⟩, rfl⟩

/-- Ordered codegrees, including same-label and diagonal pairs, are counted
by the actual triple intersection. The identity itself needs no inequality. -/
theorem codegree_card_eq_intersection {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A : K → Finset V) (x x' : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x) ∧ y.val ∈ A (label x')).card =
        (D ∩ A (label x) ∩ A (label x')).card := by
  classical
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    obtain ⟨hyA, hyA'⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨y.property, hyA⟩, hyA'⟩
  · intro y hy y' hy' heq
    exact Subtype.ext heq
  · intro y hy
    obtain ⟨hyDA, hyA'⟩ := Finset.mem_inter.mp hy
    obtain ⟨hyD, hyA⟩ := Finset.mem_inter.mp hyDA
    exact ⟨⟨y, hyD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA, hyA'⟩, rfl⟩

/-- A column count is the eligibility-masked sum of the exact label fibers.
The real casts match the weighted right-degree premise of H2. -/
theorem column_card_eq_sum_label_fibers {X K V : Type*}
    [Fintype X] [Fintype K]
    (label : X → K) (D : Finset V) (A : K → Finset V)
    (y : {y : V // y ∈ D}) :
    (((Finset.univ : Finset X).filter fun x => y.val ∈ A (label x)).card : ℝ) =
      ∑ k, if y.val ∈ A k then
        (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
  classical
  exact_mod_cast card_label_filter label (fun k => y.val ∈ A k)

/-- The lost row edges of R' = allowed AND unused are exactly the allowed
destinations already used by that label. -/
theorem lost_row_card_eq_intersection {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A used : K → Finset V) (x : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x) ∧
        ¬ (y.val ∈ A (label x) ∧ y.val ∉ used (label x))).card =
      (D ∩ A (label x) ∩ used (label x)).card := by
  classical
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    obtain ⟨hyA, hnot⟩ := (Finset.mem_filter.mp hy).2
    have hyU : y.val ∈ used (label x) := by
      by_contra hyU
      exact hnot ⟨hyA, hyU⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨y.property, hyA⟩, hyU⟩
  · intro y hy y' hy' heq
    exact Subtype.ext heq
  · intro y hy
    obtain ⟨hyDA, hyU⟩ := Finset.mem_inter.mp hy
    obtain ⟨hyD, hyA⟩ := Finset.mem_inter.mp hyDA
    refine ⟨⟨y, hyD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA, ?_⟩, rfl⟩
    intro hnot
    exact hnot.2 hyU

/-- Lost column edges retain eligibility. A previously used destination
contributes its label fiber only when it is also in that label's allowed set. -/
theorem lost_column_card_eq_sum_label_fibers {X K V : Type*}
    [Fintype X] [Fintype K]
    (label : X → K) (D : Finset V) (A used : K → Finset V)
    (y : {y : V // y ∈ D}) :
    (((Finset.univ : Finset X).filter
      fun x => y.val ∈ A (label x) ∧
        ¬ (y.val ∈ A (label x) ∧ y.val ∉ used (label x))).card : ℝ) =
      ∑ k, if y.val ∈ A k ∧ y.val ∈ used k then
        (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
  classical
  have hfilter : ((Finset.univ : Finset X).filter
      fun x => y.val ∈ A (label x) ∧
        ¬ (y.val ∈ A (label x) ∧ y.val ∉ used (label x))) =
      ((Finset.univ : Finset X).filter
        fun x => y.val ∈ A (label x) ∧ y.val ∈ used (label x)) := by
    ext x
    by_cases hA : y.val ∈ A (label x) <;>
      by_cases hU : y.val ∈ used (label x) <;> simp [hA, hU]
  rw [hfilter]
  exact_mod_cast card_label_filter label (fun k => y.val ∈ A k ∧ y.val ∈ used k)

/-- The generic label-fiber counts above are exactly the source Nat.card
weights on the original omitted leaves. Each actual host token supplies the
positive-weight premise needed by the source's conditional H4 and H6. -/
theorem h2_host_fiber_counts_and_positive (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n) :
    (∀ (u : Fin n) (k : Set.Icc 2 n),
      ((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter fun t => t.val.1 = k).card =
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}) ∧
    (∀ (u : Fin n)
      (t : {token : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
        host token.1 token.2 = u}),
      0 < Nat.card
        {x : {v : Fin t.val.1 // v ∉ C t.val.1} // host t.val.1 x = u}) := by
  classical
  have hdata := FleetLeafTokens.h2_token_fibers n C host
  constructor
  · intro u k
    calc
      ((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter fun t => t.val.1 = k).card =
          Nat.card
            {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
              host token.1 token.2 = u} // t.val.1 = k} := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ = Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u} := hdata.2.1 u k
  · intro u t
    have hpos := hdata.2.2.2 t.val.1 t.val.2
    simpa only [t.property] using hpos

end FleetAllowedIncidence

end


/-!
UNCOMPILED direct local-availability wrapper for the original H2 domains.
Append after FleetAllowedIncidence and FleetResidualPool dependencies.
The first six structural premises are the original source assumptions.
Only the two displayed loss bounds depend on the used-destination history.
No complete schedule, embedding, or parent H2 conclusion is assumed.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2LocalPool

/-- The actual omitted-leaf token relation at a host has a nonempty sparse
matching pool once the exact row and column losses are bounded. -/
theorem local_host_pool (n : ℕ) (μ p d : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (hμ : 0 < μ) (hμOne : μ ≤ 1) (hp : 0 < p)
    (hpSmall : p ≤ μ / 4096)
    (hWsmall : d * (n : ℝ) / Real.log (n : ℝ) ≤
      μ ^ 3 * (p * (n : ℝ) / 2) / 16384)
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hsource :
      let w (u : Fin n) (k : Set.Icc 2 n) :=
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
      let m := p * (n : ℝ) / 2
      let near (x y : ℝ) := |x - y| ≤ p * y
      (∀ u, ∑ k, w u k = (D u).card) ∧
      (∀ u, near (D u).card m) ∧
      (∀ u k, (w u k : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ)) ∧
      (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
      (∀ u, ∀ y ∈ D u,
        near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
      (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
        near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)))
    (u : Fin n) (used : Set.Icc 2 n → Finset (Fin n))
    (hrowLoss : ∀ k, ((D u ∩ A k ∩ used k).card : ℝ) ≤
      μ ^ 2 * (p * (n : ℝ) / 2) / 128)
    (hcolLoss : ∀ y ∈ D u,
      (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used k then
        (Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u} : ℝ) else 0) ≤
      μ ^ 2 * (p * (n : ℝ) / 2) / 128) :
    ∃ P : Finset
      ({t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
          host t.1 t.2 = u} ≃ {y : Fin n // y ∈ D u}),
      P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ t,
        (f t).val ∈ A t.val.1 ∧ (f t).val ∉ used t.val.1) ∧
      (∀ t y, (P.filter fun f => f t = y).card ≤ 1) ∧
      ∀ t y, ((P.filter fun f => f t = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ : ℝ) := by
  classical
  let Leaf (k : Set.Icc 2 n) := {v : Fin k // v ∉ C k}
  let X := FleetLeafTokens.AtHost Leaf host u
  let Y := {y : Fin n // y ∈ D u}
  let label : X → Set.Icc 2 n := fun t => t.val.1
  let R : X → Y → Prop := fun x y => y.val ∈ A (label x)
  let R' : X → Y → Prop := fun x y =>
    y.val ∈ A (label x) ∧ y.val ∉ used (label x)
  let w (v : Fin n) (k : Set.Icc 2 n) :=
    Nat.card {x : {a : Fin k // a ∉ C k} // host k x = v}
  let m : ℝ := p * (n : ℝ) / 2
  let W : ℝ := d * (n : ℝ) / Real.log (n : ℝ)
  obtain ⟨balance, nearSize, fiberCap, nearRow, nearColumn, nearCodegree⟩ := hsource

  have hnNat : 0 < n := lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hm : 0 < m := by dsimp [m]; positivity
  have hpOne : p < 1 := by nlinarith only [hpSmall, hμOne]
  have tokenData := FleetLeafTokens.h2_token_fibers n C host
  have sourceFibers := FleetAllowedIncidence.h2_host_fiber_counts_and_positive n C host
  have fiberCount (k : Set.Icc 2 n) :
      ((Finset.univ : Finset X).filter fun x => label x = k).card = w u k :=
    sourceFibers.1 u k
  have tokenPositive (x : X) : 0 < w u (label x) := sourceFibers.2 u x

  have hXcard : Fintype.card X = (D u).card := by
    have htotal : Nat.card X = (D u).card := (tokenData.1 u).trans (balance u)
    simpa only [Nat.card_eq_fintype_card] using htotal
  have hYcard : Fintype.card Y = (D u).card := by
    have hcard : (Finset.univ : Finset Y).card = (D u).card := by
      apply Finset.card_bij (fun y _ => y.val)
      · intro y hy
        exact y.property
      · intro y hy y' hy' heq
        exact Subtype.ext heq
      · intro y hy
        exact ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
    simpa only [Finset.card_univ] using hcard
  have bal : Fintype.card X = Fintype.card Y := hXcard.trans hYcard.symm
  have hcardBounds : (1 - p) * m ≤ (Fintype.card Y : ℝ) ∧
      (Fintype.card Y : ℝ) ≤ (1 + p) * m := by
    have hnear : |((D u).card : ℝ) - m| ≤ p * m := nearSize u
    have hb := abs_le.mp hnear
    rw [hYcard]
    constructor <;> nlinarith only [hb.1, hb.2]

  -- The nonnegative increment scale follows from the actual fiber cap.
  -- No additional sign assumption on d or log n is introduced here.
  have hYpos : 0 < (Fintype.card Y : ℝ) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hpOne) hm) hcardBounds.1
  have hXpos : 0 < Fintype.card X := by
    rw [bal]
    exact_mod_cast hYpos
  have hUniv : 0 < (Finset.univ : Finset X).card := by
    simpa only [Finset.card_univ] using hXpos
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hUniv
  have hW : 0 ≤ W :=
    (Nat.cast_nonneg (w u (label x0))).trans (fiberCap u (label x0))
  have hcap : ∀ k, (((Finset.univ : Finset X).filter
      fun x => label x = k).card : ℝ) ≤ W := by
    intro k
    rw [fiberCount k]
    exact fiberCap u k

  have rowBounds (x : X) : (1 - p) * μ * m ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) ∧
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) ≤
        (1 + p) * μ * m := by
    have hnear : |((D u ∩ A (label x)).card : ℝ) - μ * m| ≤ p * (μ * m) :=
      nearRow u (label x) (tokenPositive x)
    have hb := abs_le.mp hnear
    have heq : ((Finset.univ : Finset Y).filter fun y => R x y).card =
        (D u ∩ A (label x)).card := by
      convert FleetAllowedIncidence.row_card_eq_intersection label (D u) A x using 1 <;>
        apply congrArg Finset.card <;>
        ext z <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Finset.mem_inter]
    rw [heq]
    constructor <;> nlinarith only [hb.1, hb.2]

  have columnCount (y : Y) :
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ) =
        ∑ k, if y.val ∈ A k then (w u k : ℝ) else 0 := by
    calc
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ) =
          ∑ k, if y.val ∈ A k then
            (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
        convert FleetAllowedIncidence.column_card_eq_sum_label_fibers label (D u) A y using 1
        all_goals
          first
          | (apply Finset.sum_congr (by ext k; simp only [Finset.mem_univ])
             intro k hk
             by_cases hA : y.val ∈ A k <;>
               simp only [hA, if_true, if_false] <;>
               congr 2 <;>
               ext z <;>
               simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          | (congr 2 <;>
             ext z <;>
             simp only [Finset.mem_filter, Finset.mem_univ, true_and, R])
      _ = ∑ k, if y.val ∈ A k then (w u k : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [fiberCount k]
  have columnBound (y : Y) : (1 - p) * μ * m ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ) := by
    have hnear : |(∑ k, if y.val ∈ A k then (w u k : ℝ) else 0) - μ * m| ≤
        p * (μ * m) := nearColumn u y.val y.property
    have hb := abs_le.mp hnear
    rw [columnCount y]
    nlinarith only [hb.1]

  have codegreeBound (x x' : X) (hne : label x ≠ label x') :
      (((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (1 + p) * μ ^ 2 * m := by
    have hnear : |((D u ∩ A (label x) ∩ A (label x')).card : ℝ) - μ ^ 2 * m| ≤
        p * (μ ^ 2 * m) :=
      nearCodegree u (label x) (label x') hne (tokenPositive x) (tokenPositive x')
    have hb := abs_le.mp hnear
    have heq :
        ((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card =
          (D u ∩ A (label x) ∩ A (label x')).card := by
      convert FleetAllowedIncidence.codegree_card_eq_intersection label (D u) A x x' using 1 <;>
        apply congrArg Finset.card <;>
        ext z <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Finset.mem_inter]
    rw [heq]
    nlinarith only [hb.2]

  have rowLoss (x : X) : (((Finset.univ : Finset Y).filter
      fun y => R x y ∧ ¬ R' x y).card : ℝ) ≤ μ ^ 2 * m / 128 := by
    have heq : ((Finset.univ : Finset Y).filter
        fun y => R x y ∧ ¬ R' x y).card =
          (D u ∩ A (label x) ∩ used (label x)).card := by
      convert FleetAllowedIncidence.lost_row_card_eq_intersection label (D u) A used x using 1 <;>
        apply congrArg Finset.card <;>
        ext z <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R', Finset.mem_inter]
    rw [heq]
    exact hrowLoss (label x)
  have columnLoss (y : Y) : (((Finset.univ : Finset X).filter
      fun x => R x y ∧ ¬ R' x y).card : ℝ) ≤ μ ^ 2 * m / 128 := by
    calc
      (((Finset.univ : Finset X).filter fun x => R x y ∧ ¬ R' x y).card : ℝ) =
          ∑ k, if y.val ∈ A k ∧ y.val ∈ used k then
            (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
        convert FleetAllowedIncidence.lost_column_card_eq_sum_label_fibers
          label (D u) A used y using 1
        all_goals
          first
          | (apply Finset.sum_congr (by ext k; simp only [Finset.mem_univ])
             intro k hk
             by_cases hmask : y.val ∈ A k ∧ y.val ∈ used k <;>
               simp only [hmask, if_true, if_false] <;>
               congr 2 <;>
               ext z <;>
               simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          | (congr 2 <;>
             ext z <;>
             simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'])
      _ = ∑ k, if y.val ∈ A k ∧ y.val ∈ used k then (w u k : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [fiberCount k]
      _ ≤ μ ^ 2 * m / 128 := hcolLoss y.val y.property

  obtain ⟨P, hPcard, hPne, hlegal, hsparse, hfrequency⟩ :=
    FleetResidualPool.exists_matching_pool_of_labelled_residual_bounds
      label R R' μ p m W hμ hμOne hp.le hm hW hpSmall hWsmall hsize
      bal hcardBounds
      (by
        intro k
        convert hcap k using 1 <;>
          apply congrArg (fun c : ℕ => (c : ℝ)) <;>
          apply congrArg Finset.card <;>
          ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (by
        intro x
        constructor
        · convert (rowBounds x).1 using 1 <;>
            apply congrArg (fun c : ℕ => (c : ℝ)) <;>
            apply congrArg Finset.card <;>
            ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · convert (rowBounds x).2 using 1 <;>
            apply congrArg (fun c : ℕ => (c : ℝ)) <;>
            apply congrArg Finset.card <;>
            ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (by
        intro y
        convert columnBound y using 1 <;>
          apply congrArg (fun c : ℕ => (c : ℝ)) <;>
          apply congrArg Finset.card <;>
          ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (by
        intro x x' hne
        convert codegreeBound x x' hne using 1 <;>
          apply congrArg (fun c : ℕ => (c : ℝ)) <;>
          apply congrArg Finset.card <;>
          ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun x y h => h.1)
      (by
        intro x
        convert rowLoss x using 1 <;>
          apply congrArg (fun c : ℕ => (c : ℝ)) <;>
          apply congrArg Finset.card <;>
          ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (by
        intro y
        convert columnLoss y using 1 <;>
          apply congrArg (fun c : ℕ => (c : ℝ)) <;>
          apply congrArg Finset.card <;>
          ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  refine ⟨P, hPcard, hPne, ?_, ?_, ?_⟩
  · intro f hf t
    exact hlegal f hf t
  · intro t y
    convert hsparse t y using 1 <;>
      apply congrArg Finset.card <;>
      ext f <;> simp only [Finset.mem_filter]
  · intro t y
    convert hfrequency t y using 1 <;>
      apply congrArg (fun c : ℕ => (c : ℝ) / (P.card : ℝ)) <;>
      apply congrArg Finset.card <;>
      ext f <;> simp only [Finset.mem_filter]

end FleetH2LocalPool

end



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


/-!
UNCOMPILED actual-domain statistics for a local H2 bijection pool.
The two public statements use the original omitted-leaf Sigma type and
Nat.card weights. They do not assume a completed history or schedule.
Chronological and prospective-host masks belong to the outer accounting.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2LocalStatistics

private theorem pool_card_and_reciprocal {Z : Type*}
    (P : Finset Z) (n : ℕ) (μ p : ℝ)
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hcard : P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊) :
    P.Nonempty ∧ 0 ≤ 4 / (μ * p * (n : ℝ)) ∧
      1 / (P.card : ℝ) ≤ 4 / (μ * p * (n : ℝ)) := by
  have hb := FleetH2Parameters.natural_ceil_pool_bounds
    μ (p * (n : ℝ) / 2) hsize
  have hpos : 0 < P.card := by
    rw [hcard]
    exact hb.1
  have hposReal : 0 < (P.card : ℝ) := by exact_mod_cast hpos
  have hden : 0 < μ * p * (n : ℝ) := by nlinarith only [hsize]
  have hlo : μ * (p * (n : ℝ) / 2) / 2 ≤ (P.card : ℝ) := by
    rw [hcard]
    exact hb.2.1
  refine ⟨Finset.card_pos.mp hpos, div_nonneg (by norm_num) hden.le, ?_⟩
  apply (div_le_div_iff₀ hposReal hden).2
  nlinarith only [hlo]

private theorem actual_label_fiber_card (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (u : Fin n) (k : Set.Icc 2 n) :
    ((Finset.univ : Finset
      {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
        host t.1 t.2 = u}).filter fun t => t.val.1 = k).card =
      Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u} := by
  calc
    _ = Nat.card
        {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host token.1 token.2 = u} // t.val.1 = k} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.filter_congr_decidable]
    _ = _ := (FleetLeafTokens.h2_token_fibers n C host).2.1 u k

/-- Actual guest-row token damage is bounded by the original fiber cap;
its pool average has exactly the overlap-credit coefficient used by H2. -/
theorem row_pool_statistics (n : ℕ) (μ p W : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u v : Fin n) (k : Set.Icc 2 n)
    (P : Finset
      ({t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u} ≃ {y : Fin n // y ∈ D u}))
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hcard : P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊)
    (hsparse : ∀ t y, (P.filter fun f => f t = y).card ≤ 1)
    (hcap : ∀ (a : Fin n) (l : Set.Icc 2 n),
      (Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a} : ℝ) ≤ W) :
    (∀ f ∈ P,
      0 ≤ (((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u}).filter
            fun t => t.val.1 = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ∧
      (((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u}).filter
            fun t => t.val.1 = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤ W) ∧
    (∑ f ∈ P, (((Finset.univ : Finset
      {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host t.1 t.2 = u}).filter
          fun t => t.val.1 = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ)) ≤
      (P.card : ℝ) * ((4 / (μ * p * (n : ℝ))) *
        (Nat.card {x : {z : Fin k // z ∉ C k} // host k x = u} : ℝ) *
        ((D u ∩ D v).card : ℝ)) := by
  let X := {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
    host t.1 t.2 = u}
  let Y := {y : Fin n // y ∈ D u}
  let label : X → Set.Icc 2 n := fun t => t.val.1
  let R : Finset Y := Finset.univ.filter fun y => y.val ∈ D v
  let w : ℕ := Nat.card {x : {z : Fin k // z ∉ C k} // host k x = u}
  let β : ℝ := 4 / (μ * p * (n : ℝ))
  obtain ⟨hP, hβnonneg, hβ⟩ := pool_card_and_reciprocal P n μ p hsize hcard
  have hfiber : ((Finset.univ : Finset X).filter fun t => label t = k).card = w := by
    exact actual_label_fiber_card n C host u k
  have hRcard : R.card = (D u ∩ D v).card := by
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      exact Finset.mem_inter.mpr
        ⟨y.property, (Finset.mem_filter.mp hy).2⟩
    · intro y hy y' hy' heq
      exact Subtype.ext heq
    · intro y hy
      obtain ⟨hyu, hyv⟩ := Finset.mem_inter.mp hy
      exact ⟨⟨y, hyu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩, rfl⟩
  have hpoint (f : X ≃ Y) :
      (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤ W := by
    have hsub :
        (Finset.univ : Finset X).filter
          (fun t => label t = k ∧ (f t).val ∈ D v ∩ A k) ⊆
        (Finset.univ : Finset X).filter (fun t => label t = k) := by
      intro t ht
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
    have hc :
        (((Finset.univ : Finset X).filter
          fun t => label t = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤
          (((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [hfiber] at hc
    exact hc.trans (hcap u k)
  have hrowCompare (f : X ≃ Y) :
      (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤
      (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ f t ∈ R).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro t ht
    obtain ⟨htU, hlabel, hmem⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htU, hlabel,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hmem).1⟩⟩
  have hmean :
      (∑ f ∈ P, (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ f t ∈ R).card : ℝ)) ≤
        (P.card : ℝ) * (β *
          ((((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) *
            (R.card : ℝ))) := by
    simpa only [Finset.filter_congr_decidable] using
      FleetMatchingDamage.row_damage_credit_bound
        P hP (Finset.univ : Finset X) label k R β
        (by
          intro t y
          simpa only [Finset.filter_congr_decidable] using hsparse t y) hβ
  rw [hfiber, hRcard] at hmean
  refine ⟨?_, ?_⟩
  · intro f hf
    exact ⟨Nat.cast_nonneg _, hpoint f⟩
  · calc
      _ ≤ ∑ f ∈ P, (((Finset.univ : Finset X).filter
          fun t => label t = k ∧ f t ∈ R).card : ℝ) :=
        Finset.sum_le_sum (fun f hf => hrowCompare f)
      _ ≤ _ := by simpa only [β, w, mul_assoc] using hmean

/-- The actual weighted-column increment is the weight of at most one
token. Legality preserves the A(k) mask in its finite-pool mean credit. -/
theorem column_pool_statistics (n : ℕ) (μ p W : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u v : Fin n) (y : Fin n)
    (P : Finset
      ({t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u} ≃ {z : Fin n // z ∈ D u}))
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hcard : P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊)
    (hsparse : ∀ t z, (P.filter fun f => f t = z).card ≤ 1)
    (hlegal : ∀ f ∈ P, ∀ t, (f t).val ∈ A t.val.1)
    (hW : 0 ≤ W)
    (hcap : ∀ (a : Fin n) (l : Set.Icc 2 n),
      (Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a} : ℝ) ≤ W) :
    let w (a : Fin n) (l : Set.Icc 2 n) :=
      Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a}
    (∀ f ∈ P,
      0 ≤ (∑ t : {token : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host token.1 token.2 = u},
          if (f t).val = y then (w v t.val.1 : ℝ) else 0) ∧
      (∑ t : {token : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host token.1 token.2 = u},
          if (f t).val = y then (w v t.val.1 : ℝ) else 0) ≤ W) ∧
    (∑ f ∈ P, ∑ t :
      {token : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host token.1 token.2 = u},
          if (f t).val = y then (w v t.val.1 : ℝ) else 0) ≤
      (P.card : ℝ) *
        (if y ∈ D u then (4 / (μ * p * (n : ℝ))) *
          (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
        else 0) := by
  let X := {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
    host t.1 t.2 = u}
  let Y := {z : Fin n // z ∈ D u}
  let label : X → Set.Icc 2 n := fun t => t.val.1
  let w (a : Fin n) (l : Set.Icc 2 n) :=
    Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a}
  let weight : Set.Icc 2 n → ℝ := fun k => (w v k : ℝ)
  let β : ℝ := 4 / (μ * p * (n : ℝ))
  change
    (∀ f ∈ P,
      0 ≤ (∑ t : X, if (f t).val = y then weight (label t) else 0) ∧
      (∑ t : X, if (f t).val = y then weight (label t) else 0) ≤ W) ∧
    (∑ f ∈ P, ∑ t : X, if (f t).val = y then weight (label t) else 0) ≤
      (P.card : ℝ) * (if y ∈ D u then β *
        (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
      else 0)
  obtain ⟨hP, hβnonneg, hβ⟩ := pool_card_and_reciprocal P n μ p hsize hcard
  have hfiber (k : Set.Icc 2 n) :
      ((Finset.univ : Finset X).filter fun t => label t = k).card = w u k := by
    exact actual_label_fiber_card n C host u k
  by_cases hy : y ∈ D u
  · let z : Y := ⟨y, hy⟩
    have hcolumn (f : X ≃ Y) :
        (∑ t : X, if (f t).val = y then weight (label t) else 0) =
        (∑ t : X, if f t = z then weight (label t) else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases he : (f t).val = y
      · have he' : f t = z := Subtype.ext he
        simp only [if_pos he, if_pos he']
      · have he' : f t ≠ z := fun h => he (congrArg Subtype.val h)
        simp only [if_neg he, if_neg he']
    have hpoint (f : X ≃ Y) :
        (∑ t : X, if (f t).val = y then weight (label t) else 0) =
          weight (label (f.symm z)) := by
      rw [hcolumn]
      convert FleetMatchingDamage.column_damage_eq_preimage_weight f label weight z using 1
      all_goals
        first
        | rfl
        | (apply Finset.sum_congr rfl
           intro t ht
           by_cases he : f t = z
           · simp only [if_pos he]
           · simp only [if_neg he])
    have hgroup :
        (∑ k : Set.Icc 2 n, if y ∈ A k then
          (((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) *
            weight k else 0) =
        ∑ k : Set.Icc 2 n, if y ∈ A k then
          (w v k : ℝ) * (w u k : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hfiber k]
      by_cases hkA : y ∈ A k
      · simp only [if_pos hkA, weight]
        exact mul_comm _ _
      · simp only [if_neg hkA]
    have hmean :
        (∑ f ∈ P, ∑ t : X, if f t = z then weight (label t) else 0) ≤
          (P.card : ℝ) * (β *
            (∑ k : Set.Icc 2 n, if y ∈ A k then
              (((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) *
                weight k else 0)) := by
      convert
        FleetMatchingDamage.eligible_weighted_column_credit_bound
          P hP (Finset.univ : Finset X) (Finset.univ : Finset (Set.Icc 2 n))
          label weight (fun k => y ∈ A k) z β
          (by
            intro t a
            simpa only [Finset.filter_congr_decidable] using hsparse t a)
          (fun k => Nat.cast_nonneg _) (fun t ht => Finset.mem_univ _)
          (by
            intro f hf t ht he
            have hval : (f t).val = y := congrArg Subtype.val he
            exact hval ▸ hlegal f hf t) hβ using 1
      all_goals
        first
        | rfl
        | (apply Finset.sum_congr rfl
           intro f hf
           apply Finset.sum_congr rfl
           intro t ht
           by_cases he : f t = z
           · simp only [if_pos he]
           · simp only [if_neg he])
        | (apply congrArg (fun a : ℝ => (P.card : ℝ) * (β * a))
           apply Finset.sum_congr rfl
           intro k hk
           by_cases hkA : y ∈ A k
           · simp only [if_pos hkA]
             apply congrArg (fun a : ℕ => (a : ℝ) * weight k)
             apply congrArg Finset.card
             apply Finset.filter_congr_decidable
           · simp only [if_neg hkA])
    rw [hgroup] at hmean
    refine ⟨?_, ?_⟩
    · intro f hf
      constructor
      · rw [hpoint]
        exact Nat.cast_nonneg _
      · rw [hpoint]
        exact hcap v (label (f.symm z))
    · calc
        _ = ∑ f ∈ P, ∑ t : X, if f t = z then weight (label t) else 0 :=
          Finset.sum_congr rfl (fun f hf => hcolumn f)
        _ ≤ _ := by simpa only [if_pos hy] using hmean
  · have hzero (f : X ≃ Y) :
        (∑ t : X, if (f t).val = y then weight (label t) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have hne : (f t).val ≠ y := fun he => hy (he ▸ (f t).property)
      exact if_neg hne
    refine ⟨?_, ?_⟩
    · intro f hf
      constructor
      · simpa only [hzero] using (le_refl (0 : ℝ))
      · rw [hzero]
        exact hW
    · simp only [hzero, Finset.sum_const_zero, if_neg hy, mul_zero, le_refl]

end FleetH2LocalStatistics

end



/-!
An isolated research candidate for the finite exponential-potential choice step
in the Erdos743 H2 argument. This repaired version awaits its next compiler check.
It is not an exact-target proof and makes no kernel-verification claim.

The option set and the test set are arbitrary finite sets. Graph construction,
history legality, matching-pool existence, and stage-credit estimates are
deliberately inputs to the later application, not claims of this file.
-/

noncomputable section
open scoped BigOperators

namespace FleetPotential

/-- Exponential potential with coefficient two on cumulative credit. -/
def potential {τ : Type*} (T : Finset τ) (W : ℝ)
    (load credit : τ → ℝ) : ℝ :=
  ∑ t ∈ T, Real.exp ((load t - 2 * credit t) / W)

/-- The chord bound used when one increment is at most the scale. -/
private theorem exp_le_one_add_two_mul {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp z ≤ 1 + 2 * z := by
  have hchord : Real.exp z ≤ (1 - z) + z * Real.exp 1 := by
    have h := _root_.convexOn_exp.2
      (show (0 : ℝ) ∈ Set.univ from Set.mem_univ _)
      (show (1 : ℝ) ∈ Set.univ from Set.mem_univ _)
      (sub_nonneg.mpr hz1) hz0 (by ring)
    simpa [smul_eq_mul] using h
  have he : Real.exp 1 ≤ 3 := by
    linarith [Real.exp_one_lt_d9]
  calc
    Real.exp z ≤ (1 - z) + z * Real.exp 1 := hchord
    _ ≤ (1 - z) + z * 3 :=
      add_le_add (le_refl (1 - z)) (mul_le_mul_of_nonneg_left he hz0)
    _ = 1 + 2 * z := by ring

/-- One test, summed over all options. No probability space is needed. -/
theorem sum_exp_centered_le_card {ι : Type*}
    (P : Finset ι) (W : ℝ) (hW : 0 < W)
    (allowance : ℝ) (_hallowance : 0 ≤ allowance)
    (increment : ι → ℝ)
    (hincrement : ∀ p ∈ P, 0 ≤ increment p ∧ increment p ≤ W)
    (hmean : (∑ p ∈ P, increment p) ≤ (P.card : ℝ) * allowance) :
    (∑ p ∈ P, Real.exp ((increment p - 2 * allowance) / W)) ≤
      (P.card : ℝ) := by
  classical
  have hscale : 0 ≤ 2 / W := by positivity
  have hcard : 0 ≤ (P.card : ℝ) := by positivity
  have hsum : (∑ p ∈ P, Real.exp (increment p / W)) ≤
      (P.card : ℝ) * (1 + 2 * allowance / W) := by
    calc
      (∑ p ∈ P, Real.exp (increment p / W)) ≤
          ∑ p ∈ P, (1 + 2 * (increment p / W)) := by
        apply Finset.sum_le_sum
        intro p hp
        exact exp_le_one_add_two_mul
          (div_nonneg (hincrement p hp).1 hW.le)
          ((div_le_one hW).mpr (hincrement p hp).2)
      _ = (P.card : ℝ) + (2 / W) * (∑ p ∈ P, increment p) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ ≤ (P.card : ℝ) + (2 / W) * ((P.card : ℝ) * allowance) :=
        add_le_add (le_refl (P.card : ℝ)) (mul_le_mul_of_nonneg_left hmean hscale)
      _ = (P.card : ℝ) * (1 + 2 * allowance / W) := by ring
  have hcancel : (1 + 2 * allowance / W) *
      Real.exp (-(2 * allowance / W)) ≤ 1 := by
    have hlin : 1 + 2 * allowance / W ≤ Real.exp (2 * allowance / W) := by
      simpa only [add_comm] using Real.add_one_le_exp (2 * allowance / W)
    calc
      (1 + 2 * allowance / W) * Real.exp (-(2 * allowance / W)) ≤
          Real.exp (2 * allowance / W) * Real.exp (-(2 * allowance / W)) :=
        mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  calc
    (∑ p ∈ P, Real.exp ((increment p - 2 * allowance) / W)) =
        (∑ p ∈ P, Real.exp (increment p / W)) *
          Real.exp (-(2 * allowance / W)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ ((P.card : ℝ) * (1 + 2 * allowance / W)) *
        Real.exp (-(2 * allowance / W)) :=
      mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
    _ = (P.card : ℝ) * ((1 + 2 * allowance / W) *
        Real.exp (-(2 * allowance / W))) := by ring
    _ ≤ (P.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hcancel hcard
    _ = (P.card : ℝ) := mul_one _

/-- Summing the one-test estimate preserves the total potential on average. -/
theorem sum_potential_updates_le {ι τ : Type*}
    (P : Finset ι) (T : Finset τ) (W : ℝ) (hW : 0 < W)
    (load credit allowance : τ → ℝ) (increment : ι → τ → ℝ)
    (hallowance : ∀ t ∈ T, 0 ≤ allowance t)
    (hincrement : ∀ p ∈ P, ∀ t ∈ T,
      0 ≤ increment p t ∧ increment p t ≤ W)
    (hmean : ∀ t ∈ T,
      (∑ p ∈ P, increment p t) ≤ (P.card : ℝ) * allowance t) :
    (∑ p ∈ P,
      potential T W (fun t => load t + increment p t)
        (fun t => credit t + allowance t)) ≤
      (P.card : ℝ) * potential T W load credit := by
  classical
  have hfactor (p : ι) (t : τ) :
      Real.exp ((load t + increment p t - 2 * (credit t + allowance t)) / W) =
        Real.exp ((load t - 2 * credit t) / W) *
          Real.exp ((increment p t - 2 * allowance t) / W) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold potential
  simp_rw [hfactor]
  rw [Finset.sum_comm]
  calc
    (∑ t ∈ T, ∑ p ∈ P,
      Real.exp ((load t - 2 * credit t) / W) *
        Real.exp ((increment p t - 2 * allowance t) / W)) =
        ∑ t ∈ T, Real.exp ((load t - 2 * credit t) / W) *
          (∑ p ∈ P, Real.exp ((increment p t - 2 * allowance t) / W)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mul_sum]
    _ ≤ ∑ t ∈ T, Real.exp ((load t - 2 * credit t) / W) * (P.card : ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact sum_exp_centered_le_card P W hW (allowance t) (hallowance t ht)
        (fun p => increment p t) (fun p hp => hincrement p hp t ht) (hmean t ht)
    _ = (P.card : ℝ) * (∑ t ∈ T, Real.exp ((load t - 2 * credit t) / W)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      exact mul_comm _ _

/-- A finite nonempty pool contains an option with nonincreasing potential. -/
theorem exists_nonincreasing_choice {ι τ : Type*}
    (P : Finset ι) (T : Finset τ) (hP : P.Nonempty)
    (W : ℝ) (hW : 0 < W)
    (load credit allowance : τ → ℝ) (increment : ι → τ → ℝ)
    (hallowance : ∀ t ∈ T, 0 ≤ allowance t)
    (hincrement : ∀ p ∈ P, ∀ t ∈ T,
      0 ≤ increment p t ∧ increment p t ≤ W)
    (hmean : ∀ t ∈ T,
      (∑ p ∈ P, increment p t) ≤ (P.card : ℝ) * allowance t) :
    ∃ p ∈ P,
      potential T W (fun t => load t + increment p t)
        (fun t => credit t + allowance t) ≤ potential T W load credit := by
  classical
  have havg := sum_potential_updates_le P T W hW load credit allowance increment
    hallowance hincrement hmean
  by_contra hnone
  have hstrict : ∀ p ∈ P,
      potential T W load credit <
        potential T W (fun t => load t + increment p t)
          (fun t => credit t + allowance t) := by
    intro p hp
    exact lt_of_not_ge (fun hle => hnone ⟨p, hp, hle⟩)
  obtain ⟨p₀, hp₀⟩ := hP
  have hsumstrict : (∑ _p ∈ P, potential T W load credit) <
      ∑ p ∈ P, potential T W (fun t => load t + increment p t)
        (fun t => credit t + allowance t) :=
    Finset.sum_lt_sum (fun p hp => (hstrict p hp).le)
      ⟨p₀, hp₀, hstrict p₀ hp₀⟩
  have hconstant : (∑ _p ∈ P, potential T W load credit) =
      (P.card : ℝ) * potential T W load credit := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hconstant] at hsumstrict
  exact (not_lt_of_ge havg) hsumstrict

end FleetPotential



/-!
A finite-horizon adaptive schedule from an invariant-preserving choice.
This is a generic helper for the reviewed H2 scheduling argument.
The pool and update may depend on the entire current state.
-/

namespace FleetPotentialSchedule

universe u v

/--
Build a complete finite schedule. The one-step premise is required only at
stage-valid states whose potential is bounded by its initial value. Availability
outside these hypotheses is not required. The stage predicate can encode legal
histories, so the potential bound need not certify their validity on its own.
After the requested horizon the state is held fixed.
-/
theorem exists_adaptive_schedule
    {State : Type u} {Choice : Type v}
    (horizon : ℕ) (initial : State)
    (potential : State → ℝ)
    (valid : ℕ → State → Prop) (hinitial : valid 0 initial)
    (pool : ℕ → State → Finset Choice)
    (update : ℕ → State → Choice → State)
    (hstep : ∀ t, t < horizon → ∀ state,
      valid t state →
      potential state ≤ potential initial →
      ∃ choice ∈ pool t state,
        valid (t + 1) (update t state choice) ∧
          potential (update t state choice) ≤ potential state) :
    ∃ path : ℕ → State,
      path 0 = initial ∧
      (∀ t, potential (path t) ≤ potential initial) ∧
      (∀ t, t ≤ horizon → valid t (path t)) ∧
      (∀ t, t < horizon →
        ∃ choice ∈ pool t (path t),
          path (t + 1) = update t (path t) choice) := by
  classical
  let Good (t : ℕ) := {state : State //
    potential state ≤ potential initial ∧ (t ≤ horizon → valid t state)}
  let advance (t : ℕ) (state : Good t) : Good (t + 1) :=
    if ht : t < horizon then
      let hc := hstep t ht state.val
        (state.property.2 (Nat.le_of_lt ht)) state.property.1
      ⟨update t state.val (Classical.choose hc),
        le_trans (Classical.choose_spec hc).2.2 state.property.1,
        fun _ => (Classical.choose_spec hc).2.1⟩
    else
      ⟨state.val, state.property.1, fun hnext => False.elim (ht (by omega))⟩
  let path : (t : ℕ) → Good t :=
    Nat.rec (motive := Good) ⟨initial, le_refl (potential initial), fun _ => hinitial⟩
      (fun t state => advance t state)
  refine ⟨fun t => (path t).val, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro t
    exact (path t).property.1
  · intro t ht
    exact (path t).property.2 ht
  · intro t ht
    let hc := hstep t ht (path t).val
      ((path t).property.2 (Nat.le_of_lt ht)) (path t).property.1
    refine ⟨Classical.choose hc, (Classical.choose_spec hc).1, ?_⟩
    change (advance t (path t)).val =
      update t (path t).val (Classical.choose hc)
    simp only [advance, dif_pos ht]

end FleetPotentialSchedule




/-! The explicit load bound obtained from an exponential potential. -/

namespace FleetPotentialSchedule

/--
An individual load is bounded by twice its accumulated credit plus the
logarithm of the total potential, multiplied by the increment scale.
-/
theorem load_le_of_potential_bound
    {Test : Type*} (tests : Finset Test) (test : Test) (htest : test ∈ tests)
    (W C : ℝ) (hW : 0 < W) (hC : 0 < C)
    (load credit : Test → ℝ)
    (hpotential :
      (∑ t ∈ tests, Real.exp ((load t - 2 * credit t) / W)) ≤ C) :
    load test ≤ 2 * credit test + W * Real.log C := by
  have hsingle :
      Real.exp ((load test - 2 * credit test) / W) ≤
        ∑ t ∈ tests, Real.exp ((load t - 2 * credit t) / W) := by
    exact Finset.single_le_sum
      (fun t _ => le_of_lt (Real.exp_pos ((load t - 2 * credit t) / W)))
      htest
  have hexp :
      Real.exp ((load test - 2 * credit test) / W) ≤
        Real.exp (Real.log C) := by
    simpa only [Real.exp_log hC] using le_trans hsingle hpotential
  have hargument :
      (load test - 2 * credit test) / W ≤ Real.log C :=
    Real.exp_le_exp.mp hexp
  have hscaled : load test - 2 * credit test ≤ Real.log C * W :=
    (div_le_iff₀ hW).mp hargument
  nlinarith

end FleetPotentialSchedule



/-!
This extension is concatenated after FinitePotentialChoice.lean and
FinitePotentialSchedule.lean in the generated standalone audit.
-/

namespace FleetPotentialSchedule

/--
The one-step analytic estimate yields an entire adaptive schedule. The
availability premises are required only for stage-valid states within the
initial potential bound. Every option's update preserves the stage invariant.
-/
theorem exists_adaptive_potential_schedule
    {State Choice Test : Type*}
    (horizon : ℕ) (initial : State)
    (tests : Finset Test) (W : ℝ) (hW : 0 < W)
    (load credit : State → Test → ℝ)
    (valid : ℕ → State → Prop) (hinitial : valid 0 initial)
    (pool : ℕ → State → Finset Choice)
    (update : ℕ → State → Choice → State)
    (allowance : ℕ → State → Test → ℝ)
    (increment : ℕ → State → Choice → Test → ℝ)
    (havailable : ∀ t, t < horizon → ∀ state,
      valid t state →
      FleetPotential.potential tests W (load state) (credit state) ≤
        FleetPotential.potential tests W (load initial) (credit initial) →
      (pool t state).Nonempty ∧
      (∀ i ∈ tests, 0 ≤ allowance t state i) ∧
      (∀ choice ∈ pool t state, ∀ i ∈ tests,
        0 ≤ increment t state choice i ∧ increment t state choice i ≤ W) ∧
      (∀ i ∈ tests,
        (∑ choice ∈ pool t state, increment t state choice i) ≤
          ((pool t state).card : ℝ) * allowance t state i))
    (hupdate : ∀ t, t < horizon → ∀ state,
      valid t state → ∀ choice ∈ pool t state,
      valid (t + 1) (update t state choice) ∧
      (∀ i ∈ tests,
        load (update t state choice) i =
          load state i + increment t state choice i) ∧
      (∀ i ∈ tests,
        credit (update t state choice) i =
          credit state i + allowance t state i)) :
    ∃ path : ℕ → State,
      path 0 = initial ∧
      (∀ t,
        FleetPotential.potential tests W (load (path t)) (credit (path t)) ≤
          FleetPotential.potential tests W (load initial) (credit initial)) ∧
      (∀ t, t ≤ horizon → valid t (path t)) ∧
      (∀ t, t < horizon →
        ∃ choice ∈ pool t (path t),
          path (t + 1) = update t (path t) choice) := by
  apply exists_adaptive_schedule horizon initial
    (fun state => FleetPotential.potential tests W (load state) (credit state))
    valid hinitial pool update
  intro t ht state hvalid hpotential
  obtain ⟨hpool, hallowance, hincrement, hmean⟩ :=
    havailable t ht state hvalid hpotential
  obtain ⟨choice, hchoice, hchosen⟩ :=
    FleetPotential.exists_nonincreasing_choice
      (pool t state) tests hpool W hW (load state) (credit state)
      (allowance t state) (increment t state)
      hallowance hincrement hmean
  obtain ⟨hvalidNext, hload, hcredit⟩ :=
    hupdate t ht state hvalid choice hchoice
  refine ⟨choice, hchoice, hvalidNext, ?_⟩
  calc
    FleetPotential.potential tests W
        (load (update t state choice)) (credit (update t state choice)) =
      FleetPotential.potential tests W
        (fun i => load state i + increment t state choice i)
        (fun i => credit state i + allowance t state i) := by
      unfold FleetPotential.potential
      apply Finset.sum_congr rfl
      intro i hi
      rw [hload i hi, hcredit i hi]
    _ ≤ FleetPotential.potential tests W (load state) (credit state) := hchosen

end FleetPotentialSchedule






/-!
Concrete host-by-host history updates for the H2 matching application.
This candidate is uncompiled. The choice is a partial destination function;
only entries at the current host are installed. Public guards expand the
history and used-destination definitions. No successful schedule is assumed.
-/

noncomputable section
open scoped Classical

namespace FleetHostHistory

def assignHost {Token Host Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (u : Host)
    (old choice : Token → Option Destination) (x : Token) : Option Destination :=
  if host x = u then choice x else old x

def usedDestinations {Token Guest Destination : Type*} [Fintype Destination]
    (label : Token → Guest) (history : Token → Option Destination) (k : Guest) :
    Finset Destination := by
  classical
  exact Finset.univ.filter fun y => ∃ x, label x = k ∧ history x = some y

def chosenDestinations {Token Host Guest Destination : Type*} [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (choice : Token → Option Destination) (k : Guest) : Finset Destination := by
  classical
  exact Finset.univ.filter fun y =>
    ∃ x, label x = k ∧ host x = u ∧ choice x = some y

theorem assigned_domain_after_step {Token Host Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (u : Host) (done : Host → Prop)
    (old choice : Token → Option Destination)
    (hold : ∀ x, (∃ y, old x = some y) ↔ done (host x))
    (hchoice : ∀ x, host x = u → ∃ y, choice x = some y) :
    ∀ x, (∃ y, assignHost host u old choice x = some y) ↔
      done (host x) ∨ host x = u := by
  intro x
  by_cases hx : host x = u
  · simp only [assignHost, if_pos hx]
    exact ⟨fun _ => Or.inr hx, fun _ => hchoice x hx⟩
  · simp only [assignHost, if_neg hx]
    constructor
    · intro h
      exact Or.inl ((hold x).mp h)
    · intro h
      rcases h with hdone | heq
      · exact (hold x).mpr hdone
      · exact (hx heq).elim

theorem legality_and_injectivity_after_step
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (label : Token → Guest)
    (admissible : Token → Destination → Prop) (u : Host)
    (old choice : Token → Option Destination)
    (hold_legal : ∀ x y, old x = some y → admissible x y)
    (hold_guest : ∀ x x' y, label x = label x' →
      old x = some y → old x' = some y → x = x')
    (hold_host : ∀ x x' y, host x = host x' →
      old x = some y → old x' = some y → x = x')
    (hchoice_legal : ∀ x y, host x = u → choice x = some y → admissible x y)
    (hchoice_inj : ∀ x x' y, host x = u → host x' = u →
      choice x = some y → choice x' = some y → x = x')
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    (∀ x y, assignHost host u old choice x = some y → admissible x y) ∧
    (∀ x x' y, label x = label x' →
      assignHost host u old choice x = some y →
      assignHost host u old choice x' = some y → x = x') ∧
    (∀ x x' y, host x = host x' →
      assignHost host u old choice x = some y →
      assignHost host u old choice x' = some y → x = x') := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : host x = u
    · exact hchoice_legal x y hx (by simpa only [assignHost, if_pos hx] using hxy)
    · exact hold_legal x y (by simpa only [assignHost, if_neg hx] using hxy)
  · intro x x' y hlabel hxy hx'y
    by_cases hx : host x = u
    · by_cases hx' : host x' = u
      · exact hchoice_inj x x' y hx hx'
          (by simpa only [assignHost, if_pos hx] using hxy)
          (by simpa only [assignHost, if_pos hx'] using hx'y)
      · exact (hfresh x x' y hx hlabel
          (by simpa only [assignHost, if_pos hx] using hxy)
          (by simpa only [assignHost, if_neg hx'] using hx'y)).elim
    · by_cases hx' : host x' = u
      · exact (hfresh x' x y hx' hlabel.symm
          (by simpa only [assignHost, if_pos hx'] using hx'y)
          (by simpa only [assignHost, if_neg hx] using hxy)).elim
      · exact hold_guest x x' y hlabel
          (by simpa only [assignHost, if_neg hx] using hxy)
          (by simpa only [assignHost, if_neg hx'] using hx'y)
  · intro x x' y hhost hxy hx'y
    by_cases hx : host x = u
    · have hx' : host x' = u := hhost.symm.trans hx
      exact hchoice_inj x x' y hx hx'
        (by simpa only [assignHost, if_pos hx] using hxy)
        (by simpa only [assignHost, if_pos hx'] using hx'y)
    · have hx' : host x' ≠ u := fun h => hx (hhost.trans h)
      exact hold_host x x' y hhost
        (by simpa only [assignHost, if_neg hx] using hxy)
        (by simpa only [assignHost, if_neg hx'] using hx'y)

theorem used_destinations_after_step
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest)
    (hunassigned : ∀ x, host x = u → old x = none) :
    usedDestinations label (assignHost host u old choice) k =
      usedDestinations label old k ∪ chosenDestinations host label u choice k := by
  classical
  ext y
  simp only [usedDestinations, chosenDestinations, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨x, hxk, hxy⟩
    by_cases hx : host x = u
    · exact Or.inr ⟨x, hxk, hx, by simpa only [assignHost, if_pos hx] using hxy⟩
    · exact Or.inl ⟨x, hxk, by simpa only [assignHost, if_neg hx] using hxy⟩
  · rintro (⟨x, hxk, hxy⟩ | ⟨x, hxk, hx, hxy⟩)
    · have hx : host x ≠ u := by
        intro h
        rw [hunassigned x h] at hxy
        cases hxy
      exact ⟨x, hxk, by simpa only [assignHost, if_neg hx] using hxy⟩
    · exact ⟨x, hxk, by simpa only [assignHost, if_pos hx] using hxy⟩

theorem used_and_chosen_disjoint
    {Token Host Guest Destination : Type*} [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    Disjoint (usedDestinations label old k) (chosenDestinations host label u choice k) := by
  classical
  apply Finset.disjoint_left.mpr
  intro y hyold hychoice
  obtain ⟨x', hx'k, hx'y⟩ := (Finset.mem_filter.mp hyold).2
  obtain ⟨x, hxk, hx, hxy⟩ := (Finset.mem_filter.mp hychoice).2
  exact hfresh x x' y hx (hxk.trans hx'k.symm) hxy hx'y

theorem restricted_card_increment
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest) (R : Finset Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ((usedDestinations label (assignHost host u old choice) k) ∩ R).card =
      ((usedDestinations label old k) ∩ R).card +
      ((chosenDestinations host label u choice k) ∩ R).card := by
  classical
  rw [used_destinations_after_step host label u old choice k hunassigned,
    Finset.union_inter_distrib_right]
  apply Finset.card_union_of_disjoint
  exact (used_and_chosen_disjoint host label u old choice k hfresh).mono
    Finset.inter_subset_left Finset.inter_subset_left

end FleetHostHistory


/-!
Concrete host histories from the adaptive finite-potential schedule theorem.

This append retains a counter in the state so stage-dependent load and credit
functions are genuine functions of that state. It derives the assigned
domain, legality, and both injectivity invariants from local choices. The
conclusion includes an actual total destination function, not an assumed
completed assignment. Availability, local choice correctness, and exact
accounting remain explicit interfaces for the H2 application.

This candidate has not been compiled.
-/

namespace FleetConcreteHistorySchedule

open FleetHostHistory
open scoped BigOperators Classical

def ValidHistory {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (t : ℕ) (old : Token → Option Destination) : Prop :=
  (∀ x, (∃ y, old x = some y) ↔ (host x).val < t) ∧
  (∀ x y, old x = some y → admissible x y) ∧
  (∀ x x' y, label x = label x' →
    old x = some y → old x' = some y → x = x') ∧
  (∀ x x' y, host x = host x' →
    old x = some y → old x' = some y → x = x')

theorem valid_history_initial {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop) :
    ValidHistory host label admissible 0 (fun _ => none) := by
  unfold ValidHistory
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x y hxy
    cases hxy
  · intro x x' y hlabel hxy hx'y
    cases hxy
  · intro x x' y hhost hxy hx'y
    cases hxy

theorem valid_history_after_step {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (t : ℕ) (ht : t < n) (old choice : Token → Option Destination)
    (hvalid : ValidHistory host label admissible t old)
    (hcover : ∀ x, host x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y)
    (hlegal : ∀ x y, host x = (⟨t, ht⟩ : Fin n) →
      choice x = some y → admissible x y)
    (hinj : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) →
      host x' = (⟨t, ht⟩ : Fin n) →
      choice x = some y → choice x' = some y → x = x')
    (hfresh : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ValidHistory host label admissible (t + 1)
      (assignHost host (⟨t, ht⟩ : Fin n) old choice) := by
  rcases hvalid with ⟨hdomain, holdLegal, holdGuest, holdHost⟩
  have hnewDomain := assigned_domain_after_step host (⟨t, ht⟩ : Fin n)
    (fun u : Fin n => u.val < t) old choice hdomain hcover
  have hnewInvariant := legality_and_injectivity_after_step
    host label admissible (⟨t, ht⟩ : Fin n) old choice
    holdLegal holdGuest holdHost hlegal hinj hfresh
  refine ⟨?_, hnewInvariant.1, hnewInvariant.2.1, hnewInvariant.2.2⟩
  intro x
  apply (hnewDomain x).trans
  constructor
  · rintro (hbefore | heq)
    · omega
    · have hval : (host x).val = t := congrArg (fun u : Fin n => u.val) heq
      omega
  · intro hnext
    by_cases hbefore : (host x).val < t
    · exact Or.inl hbefore
    · apply Or.inr
      apply Fin.ext
      change (host x).val = t
      omega

theorem total_destinations_of_valid_history
    {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (history : Token → Option Destination)
    (hvalid : ValidHistory host label admissible n history) :
    ∃ dest : Token → Destination,
      (∀ x, history x = some (dest x)) ∧
      (∀ x, admissible x (dest x)) ∧
      (∀ x x', label x = label x' → dest x = dest x' → x = x') ∧
      (∀ x x', host x = host x' → dest x = dest x' → x = x') := by
  rcases hvalid with ⟨hdomain, hlegal, hguest, hhost⟩
  have hassigned : ∀ x, ∃ y, history x = some y :=
    fun x => (hdomain x).mpr (host x).isLt
  let dest : Token → Destination := fun x => Classical.choose (hassigned x)
  have hdest : ∀ x, history x = some (dest x) :=
    fun x => Classical.choose_spec (hassigned x)
  refine ⟨dest, hdest, ?_, ?_, ?_⟩
  · intro x
    exact hlegal x (dest x) (hdest x)
  · intro x x' hlabel heq
    exact hguest x x' (dest x) hlabel (hdest x)
      ((hdest x').trans (congrArg some heq.symm))
  · intro x x' hsameHost heq
    exact hhost x x' (dest x) hsameHost (hdest x)
      ((hdest x').trans (congrArg some heq.symm))

theorem exists_concrete_history_schedule
    {Token Guest Destination Test : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (tests : Finset Test) (W : ℝ) (hW : 0 < W)
    (load credit : ℕ → (Token → Option Destination) → Test → ℝ)
    (pool : ℕ → (Token → Option Destination) → Finset (Token → Option Destination))
    (allowance : ℕ → (Token → Option Destination) → Test → ℝ)
    (increment : ℕ → (Token → Option Destination) →
      (Token → Option Destination) → Test → ℝ)
    (havailable : ∀ t, t < n → ∀ old,
      ValidHistory host label admissible t old →
      FleetPotential.potential tests W (load t old) (credit t old) ≤
        FleetPotential.potential tests W
          (load 0 (fun _ => none)) (credit 0 (fun _ => none)) →
      (pool t old).Nonempty ∧
      (∀ i ∈ tests, 0 ≤ allowance t old i) ∧
      (∀ choice ∈ pool t old, ∀ i ∈ tests,
        0 ≤ increment t old choice i ∧ increment t old choice i ≤ W) ∧
      (∀ i ∈ tests,
        (∑ choice ∈ pool t old, increment t old choice i) ≤
          ((pool t old).card : ℝ) * allowance t old i))
    (hchoices : ∀ t (ht : t < n) old,
      ValidHistory host label admissible t old → ∀ choice ∈ pool t old,
      (∀ x, host x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y) ∧
      (∀ x y, host x = (⟨t, ht⟩ : Fin n) →
        choice x = some y → admissible x y) ∧
      (∀ x x' y, host x = (⟨t, ht⟩ : Fin n) →
        host x' = (⟨t, ht⟩ : Fin n) →
        choice x = some y → choice x' = some y → x = x') ∧
      (∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
        choice x = some y → old x' = some y → False))
    (haccount : ∀ t (ht : t < n) old,
      ValidHistory host label admissible t old → ∀ choice ∈ pool t old,
      (∀ i ∈ tests,
        load (t + 1) (assignHost host (⟨t, ht⟩ : Fin n) old choice) i =
          load t old i + increment t old choice i) ∧
      (∀ i ∈ tests,
        credit (t + 1) (assignHost host (⟨t, ht⟩ : Fin n) old choice) i =
          credit t old i + allowance t old i)) :
    ∃ histories : ℕ → (Token → Option Destination), ∃ dest : Token → Destination,
      histories 0 = (fun _ => none) ∧
      (∀ t, t ≤ n → ValidHistory host label admissible t (histories t)) ∧
      (∀ t, t ≤ n →
        FleetPotential.potential tests W (load t (histories t)) (credit t (histories t)) ≤
          FleetPotential.potential tests W
            (load 0 (fun _ => none)) (credit 0 (fun _ => none))) ∧
      (∀ t (ht : t < n), ∃ choice ∈ pool t (histories t),
        histories (t + 1) = assignHost host (⟨t, ht⟩ : Fin n) (histories t) choice) ∧
      (∀ x, histories n x = some (dest x)) ∧
      (∀ x, admissible x (dest x)) ∧
      (∀ x x', label x = label x' → dest x = dest x' → x = x') ∧
      (∀ x x', host x = host x' → dest x = dest x' → x = x') := by
  let initial : ℕ × (Token → Option Destination) := (0, fun _ => none)
  let valid : ℕ → (ℕ × (Token → Option Destination)) → Prop :=
    fun t state => state.1 = t ∧ ValidHistory host label admissible t state.2
  let update : ℕ → (ℕ × (Token → Option Destination)) →
      (Token → Option Destination) → (ℕ × (Token → Option Destination)) :=
    fun t state choice =>
      (t + 1, if ht : t < n then assignHost host (⟨t, ht⟩ : Fin n) state.2 choice
        else state.2)
  obtain ⟨path, hzero, hpotential, hvalid, hpath⟩ :=
    FleetPotentialSchedule.exists_adaptive_potential_schedule
      n initial tests W hW
      (fun state : ℕ × (Token → Option Destination) => load state.1 state.2)
      (fun state : ℕ × (Token → Option Destination) => credit state.1 state.2)
      valid
      (show valid 0 initial from ⟨rfl, valid_history_initial host label admissible⟩)
      (fun t state => pool t state.2)
      update
      (fun t state => allowance t state.2)
      (fun t state choice => increment t state.2 choice)
      (by
        intro t ht state hstate hpotential
        rcases hstate with ⟨hclock, hold⟩
        exact havailable t ht state.2 hold
          (by simpa only [initial, hclock] using hpotential))
      (by
        intro t ht state hstate choice hchoice
        rcases hstate with ⟨hclock, hold⟩
        obtain ⟨hcover, hlegal, hinj, hfresh⟩ :=
          hchoices t ht state.2 hold choice hchoice
        have hnext := valid_history_after_step host label admissible
          t ht state.2 choice hold hcover hlegal hinj hfresh
        obtain ⟨hload, hcredit⟩ := haccount t ht state.2 hold choice hchoice
        refine ⟨?_, ?_, ?_⟩
        · change (update t state choice).1 = t + 1 ∧
            ValidHistory host label admissible (t + 1) (update t state choice).2
          refine ⟨rfl, ?_⟩
          simpa only [update, dif_pos ht] using hnext
        · intro i hi
          simpa only [update, dif_pos ht, hclock] using hload i hi
        · intro i hi
          simpa only [update, dif_pos ht, hclock] using hcredit i hi)
  have hfinal : ValidHistory host label admissible n (path n).2 :=
    (hvalid n le_rfl).2
  obtain ⟨dest, hdest, hlegal, hguest, hhost⟩ :=
    total_destinations_of_valid_history host label admissible (path n).2 hfinal
  refine ⟨fun t => (path t).2, dest, ?_, ?_, ?_, ?_, hdest, hlegal, hguest, hhost⟩
  · have hproject := congrArg
      (fun state : ℕ × (Token → Option Destination) => state.2) hzero
    simpa only [initial] using hproject
  · intro t ht
    exact (hvalid t ht).2
  · intro t ht
    have hclock : (path t).1 = t := (hvalid t ht).1
    simpa only [initial, hclock] using hpotential t
  · intro t ht
    obtain ⟨choice, hchoice, hstep⟩ := hpath t ht
    refine ⟨choice, hchoice, ?_⟩
    have hproject := congrArg
      (fun state : ℕ × (Token → Option Destination) => state.2) hstep
    simpa only [update, dif_pos ht] using hproject

end FleetConcreteHistorySchedule


/-!
Frozen-test semantics for concrete host-by-host partial histories.

This is a separate append to the frozen HostHistory candidate. A test at host
v sees exactly the assignments at hosts strictly below v. Updating host u
therefore changes this test only when u < v. The identities below do not
assume that a full schedule exists. The weighted identity permits arbitrary
real weights, including eligibility masks, and counts distinct destinations.

This candidate has not been compiled.
-/

namespace FleetFrozenTests

open FleetHostHistory
open scoped BigOperators

def restrictBefore {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (v : Host)
    (history : Token → Option Destination) (x : Token) : Option Destination :=
  if host x < v then history x else none

theorem restrict_before_unchanged_of_not_lt
    {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (u v : Host)
    (old choice : Token → Option Destination) (huv : ¬ u < v) :
    restrictBefore host v (assignHost host u old choice) =
      restrictBefore host v old := by
  funext x
  by_cases hxv : host x < v
  · have hxu : host x ≠ u := by
      intro hxu
      apply huv
      simpa only [hxu] using hxv
    simp only [restrictBefore, if_pos hxv, assignHost, if_neg hxu]
  · simp only [restrictBefore, if_neg hxv]

theorem restrict_before_assign_of_lt
    {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (u v : Host)
    (old choice : Token → Option Destination) (huv : u < v) :
    restrictBefore host v (assignHost host u old choice) =
      assignHost host u (restrictBefore host v old) choice := by
  funext x
  by_cases hxu : host x = u
  · have hxv : host x < v := by simpa only [hxu] using huv
    simp only [restrictBefore, assignHost, if_pos hxu, if_pos hxv]
  · simp only [restrictBefore, assignHost, if_neg hxu]

private theorem restrict_before_eq_some_iff
    {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (v : Host) (history : Token → Option Destination)
    (x : Token) (y : Destination) :
    restrictBefore host v history x = some y ↔
      host x < v ∧ history x = some y := by
  by_cases hxv : host x < v <;> simp [restrictBefore, hxv]

theorem frozen_row_card_increment
    {Token Host Guest Destination : Type*} [LinearOrder Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u v : Host)
    (old choice : Token → Option Destination) (k : Guest) (R : Finset Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    (usedDestinations label
      (restrictBefore host v (assignHost host u old choice)) k ∩ R).card =
      (usedDestinations label (restrictBefore host v old) k ∩ R).card +
      (if u < v then (chosenDestinations host label u choice k ∩ R).card else 0) := by
  classical
  by_cases huv : u < v
  · rw [restrict_before_assign_of_lt host u v old choice huv, if_pos huv]
    apply restricted_card_increment host label u
      (restrictBefore host v old) choice k R
    · intro x hx
      simp only [restrictBefore, hunassigned x hx, ite_self]
    · intro x x' y hx hlabel hchoice hold
      exact hfresh x x' y hx hlabel hchoice
        ((restrict_before_eq_some_iff host v old x' y).mp hold).2
  · rw [restrict_before_unchanged_of_not_lt host u v old choice huv,
      if_neg huv, Nat.add_zero]

theorem frozen_column_weight_increment
    {Token Host Guest Destination : Type*} [LinearOrder Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u v : Host)
    (old choice : Token → Option Destination) (K : Finset Guest)
    (weight : Guest → ℝ) (y : Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' z, host x = u → label x = label x' →
      choice x = some z → old x' = some z → False) :
    (∑ k ∈ K, weight k *
      (if y ∈ usedDestinations label
        (restrictBefore host v (assignHost host u old choice)) k then (1 : ℝ) else 0)) =
      (∑ k ∈ K, weight k *
        (if y ∈ usedDestinations label (restrictBefore host v old) k then (1 : ℝ) else 0)) +
      (if u < v then
        ∑ k ∈ K, weight k *
          (if y ∈ chosenDestinations host label u choice k then (1 : ℝ) else 0)
      else 0) := by
  classical
  by_cases huv : u < v
  · have hunassigned' : ∀ x, host x = u → restrictBefore host v old x = none := by
      intro x hx
      simp only [restrictBefore, hunassigned x hx, ite_self]
    have hfresh' : ∀ x x' z, host x = u → label x = label x' →
        choice x = some z → restrictBefore host v old x' = some z → False := by
      intro x x' z hx hlabel hchoice hold
      exact hfresh x x' z hx hlabel hchoice
        ((restrict_before_eq_some_iff host v old x' z).mp hold).2
    rw [restrict_before_assign_of_lt host u v old choice huv,
      if_pos huv, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [used_destinations_after_step host label u
      (restrictBefore host v old) choice k hunassigned']
    have hdisjoint := used_and_chosen_disjoint host label u
      (restrictBefore host v old) choice k hfresh'
    by_cases hyold : y ∈ usedDestinations label (restrictBefore host v old) k
    · have hynew : y ∉ chosenDestinations host label u choice k := by
        intro hynew
        exact (Finset.disjoint_left.mp hdisjoint) hyold hynew
      simp [hyold, hynew]
    · by_cases hynew : y ∈ chosenDestinations host label u choice k
      · simp [hyold, hynew]
      · simp [hyold, hynew]
  · rw [restrict_before_unchanged_of_not_lt host u v old choice huv,
      if_neg huv, add_zero]

end FleetFrozenTests


/-!
Concrete H2 frozen-history accounting. These are uncompiled proof attempts.
The public statements use the literal finite sets and optional assignments.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2HistoryLoads

private theorem frozen_used_literal {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (v : Fin n) (old : Token → Option (Fin n)) (k : Set.Icc 2 n) :
    FleetHostHistory.usedDestinations label (FleetFrozenTests.restrictBefore host v old) k =
      (Finset.univ.filter fun y => ∃ x, label x = k ∧
        (if host x < v then old x else none) = some y) := by
  apply Finset.ext
  intro y
  simp only [FleetHostHistory.usedDestinations, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    by_cases hv : host x < v <;>
      simpa only [FleetFrozenTests.restrictBefore, hv, if_true, if_false] using hxy
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    by_cases hv : host x < v <;>
      simpa only [FleetFrozenTests.restrictBefore, hv, if_true, if_false] using hxy

private theorem chosen_literal {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (k : Set.Icc 2 n) :
    FleetHostHistory.chosenDestinations host label u choice k =
      (Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y) := by
  apply Finset.ext
  intro y
  simp only [FleetHostHistory.chosenDestinations, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem assign_literal {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (u : Fin n) (old choice : Token → Option (Fin n)) :
    FleetHostHistory.assignHost host u old choice =
      (fun x => if host x = u then choice x else old x) := by
  funext x
  by_cases hx : host x = u <;>
    simp only [FleetHostHistory.assignHost, hx, if_true, if_false]

private theorem rotate_intersection {n : ℕ} (R S U : Finset (Fin n)) :
    U ∩ (R ∩ S) = R ∩ S ∩ U := by
  ext y
  simp only [Finset.mem_inter]
  tauto

/-- At the next chronological host, freezing the valid previous history does
not change it, and all tokens at that host are still unassigned. -/
theorem current_history_is_frozen {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (u : Fin n) (old : Token → Option (Fin n))
    (hdomain : ∀ x, (∃ y, old x = some y) ↔ host x < u) :
    (fun x => if host x < u then old x else none) = old ∧
      ∀ x, host x = u → old x = none := by
  constructor
  · funext x
    by_cases hx : host x < u
    · simp only [if_pos hx]
    · simp only [if_neg hx]
      cases he : old x with
      | none => rfl
      | some y => exact (hx ((hdomain x).mp ⟨y, he⟩)).elim
  · intro x hx
    cases he : old x with
    | none => rfl
    | some y =>
      have hlt := (hdomain x).mp ⟨y, he⟩
      have huu : u < u := by simpa only [hx] using hlt
      exact (lt_irrefl u huu).elim

/-- Every frozen used set of the empty initial history is empty. -/
theorem empty_frozen_used {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (v : Fin n) (k : Set.Icc 2 n) :
    (Finset.univ.filter fun y : Fin n => ∃ x, label x = k ∧
      (if host x < v then (none : Option (Fin n)) else none) = some y) = ∅ := by
  ext y
  simp

/-- The exact literal row loss changes by the selected destinations in its
allowed row, and its increment is zero from the test host onward. -/
theorem row_loss_increment {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n) (u v : Fin n)
    (old choice : Token → Option (Fin n)) (k : Set.Icc 2 n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x, label x = k ∧
      (if host x < v then (if host x = u then choice x else old x) else none) = some y)).card : ℝ) =
      ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x, label x = k ∧
        (if host x < v then old x else none) = some y)).card : ℝ) +
      (if u < v then
        ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x, label x = k ∧
          host x = u ∧ choice x = some y)).card : ℝ) else 0) := by
  have h := FleetFrozenTests.frozen_row_card_increment
    host label u v old choice k (D v ∩ A k) hunassigned hfresh
  rw [assign_literal] at h
  simp only [frozen_used_literal, chosen_literal, rotate_intersection] at h
  by_cases huv : u < v
  · simp only [if_pos huv] at h ⊢
    exact_mod_cast h
  · simp only [if_neg huv, Nat.add_zero, add_zero] at h ⊢
    exact_mod_cast h

/-- The exact literal eligible weighted column loss has the frozen increment
used by the potential argument. No eligibility factor is dropped. -/
theorem column_loss_increment {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n) (u v y : Fin n)
    (old choice : Token → Option (Fin n))
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' z, host x = u → label x = label x' →
      choice x = some z → old x' = some z → False) :
    (if y ∈ D v then
      ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
        (if host x < v then (if host x = u then choice x else old x) else none) = some z)
        then (w v k : ℝ) else 0
    else 0) =
      (if y ∈ D v then
        ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
          (if host x < v then old x else none) = some z)
          then (w v k : ℝ) else 0
      else 0) +
      (if u < v ∧ y ∈ D v then
        ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
          host x = u ∧ choice x = some z)
          then (w v k : ℝ) else 0
      else 0) := by
  have h := FleetFrozenTests.frozen_column_weight_increment
    host label u v old choice (Finset.univ : Finset (Set.Icc 2 n))
    (fun k => if y ∈ A k then (w v k : ℝ) else 0) y hunassigned hfresh
  rw [assign_literal] at h
  simp only [frozen_used_literal, chosen_literal] at h
  have hmask (S : Set.Icc 2 n → Finset (Fin n)) :
      (∑ k : Set.Icc 2 n,
        (if y ∈ A k then (w v k : ℝ) else 0) * (if y ∈ S k then (1 : ℝ) else 0)) =
        ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ S k then (w v k : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hA : y ∈ A k <;> by_cases hS : y ∈ S k <;> simp only [hA, hS,
      if_true, if_false, true_and, false_and, and_true, and_false, mul_one, mul_zero, zero_mul]
  simp only [hmask] at h
  by_cases hy : y ∈ D v
  · simpa only [hy, if_true, and_true] using h
  · simp only [hy, if_false, and_false, zero_add]

end FleetH2HistoryLoads

end


/-!
UNCOMPILED matching-to-history-choice transport. Append after FleetHostHistory.
A local matching assigns exactly its host's actual global tokens and returns
none elsewhere. Cardinalities and sums are transported exactly, not averaged
by assumption. No complete history or schedule is assumed.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetMatchingLift

def liftChoice {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (t : Token) : Option Destination :=
  if h : host t = u then some (f ⟨t, h⟩).val else none

/-- The lifted option is some y exactly when t is a current-host token and
its local matching image is y. -/
theorem liftChoice_eq_some_iff {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (t : Token) (y : Destination) :
    liftChoice host u D f t = some y ↔
      ∃ h : host t = u, (f ⟨t, h⟩).val = y := by
  classical
  by_cases ht : host t = u
  · constructor
    · intro h
      refine ⟨ht, ?_⟩
      simpa [liftChoice, ht] using h
    · rintro ⟨ht', hy⟩
      simpa [liftChoice, ht] using hy
  · simp [liftChoice, ht]

/-- Distinct local matchings give distinct global optional choices. -/
theorem liftChoice_injective {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination) :
    Function.Injective (liftChoice host u D) := by
  classical
  intro f g hfg
  apply Equiv.ext
  intro x
  apply Subtype.ext
  have h := congrFun hfg x.val
  simpa [liftChoice, x.property] using h

/-- Domain, off-host value, destination membership and injection on assigned
tokens. The destination-membership field is independent of label eligibility. -/
theorem liftChoice_structure {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D}) :
    (∀ t, (∃ y, liftChoice host u D f t = some y) ↔ host t = u) ∧
    (∀ t, host t ≠ u → liftChoice host u D f t = none) ∧
    (∀ t y, liftChoice host u D f t = some y → y ∈ D) ∧
    (∀ t t' y, liftChoice host u D f t = some y →
      liftChoice host u D f t' = some y → t = t') := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨y, hy⟩
      exact ((liftChoice_eq_some_iff host u D f t y).mp hy).choose
    · intro ht
      refine ⟨(f ⟨t, ht⟩).val, ?_⟩
      exact (liftChoice_eq_some_iff host u D f t _).mpr ⟨ht, rfl⟩
  · intro t ht
    simp [liftChoice, ht]
  · intro t y hy
    obtain ⟨ht, himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hy
    rw [← himage]
    exact (f ⟨t, ht⟩).property
  · intro t t' y hy hy'
    obtain ⟨ht, himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hy
    obtain ⟨ht', himage'⟩ := (liftChoice_eq_some_iff host u D f t' y).mp hy'
    have hsame : f ⟨t, ht⟩ = f ⟨t', ht'⟩ :=
      Subtype.ext (himage.trans himage'.symm)
    exact congrArg Subtype.val (f.injective hsame)

/-- Actual allowed and unused images remain allowed and unused after lifting. -/
theorem liftChoice_allowed_fresh {Token Host Guest Destination : Type*}
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination) (A used : Guest → Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (hlegal : ∀ x, (f x).val ∈ A (label x.val) ∧
      (f x).val ∉ used (label x.val)) :
    ∀ t y, liftChoice host u D f t = some y →
      y ∈ A (label t) ∧ y ∉ used (label t) := by
  classical
  intro t y hy
  obtain ⟨ht, himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hy
  rw [← himage]
  exact hlegal ⟨t, ht⟩

/-- Passing to the image pool preserves its exact cardinality, nonemptiness,
and every real finite test sum. -/
theorem lift_pool_card_sum {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (P : Finset ({t : Token // host t = u} ≃ {y : Destination // y ∈ D})) :
    (P.image (liftChoice host u D)).card = P.card ∧
    ((P.image (liftChoice host u D)).Nonempty ↔ P.Nonempty) ∧
    ∀ test : (Token → Option Destination) → ℝ,
      (∑ choice ∈ P.image (liftChoice host u D), test choice) =
        ∑ f ∈ P, test (liftChoice host u D f) := by
  classical
  have hinj := liftChoice_injective host u D
  refine ⟨Finset.card_image_of_injective P hinj, ?_, ?_⟩
  · constructor
    · rintro ⟨choice, hchoice⟩
      obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp hchoice
      exact ⟨f, hf⟩
    · rintro ⟨f, hf⟩
      exact ⟨liftChoice host u D f, Finset.mem_image.mpr ⟨f, hf, rfl⟩⟩
  · intro test
    exact Finset.sum_image hinj.injOn

/-- Concrete chosenDestinations membership is an actual local-token image. -/
theorem mem_chosen_destinations_iff
    {Token Host Guest Destination : Type*} [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (k : Guest) (y : Destination) :
    y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k ↔
      ∃ x : {t : Token // host t = u}, label x.val = k ∧ (f x).val = y := by
  classical
  constructor
  · intro hy
    obtain ⟨t, hk, ht, hchoice⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨ht', himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hchoice
    exact ⟨⟨t, ht⟩, hk, himage⟩
  · rintro ⟨x, hk, himage⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.val, hk, x.property,
      (liftChoice_eq_some_iff host u D f x.val y).mpr ⟨x.property, himage⟩⟩

/-- For every destination test set R, chosen-set cardinality is exactly the
number of local tokens carrying the label and landing in R. -/
theorem chosen_intersection_card_eq_local_count
    {Token Host Guest Destination : Type*} [Fintype Token] [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (k : Guest) (R : Finset Destination) :
    ((FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k) ∩ R).card =
      ((Finset.univ : Finset {t : Token // host t = u}).filter
        fun x => label x.val = k ∧ (f x).val ∈ R).card := by
  classical
  symm
  apply Finset.card_bij (fun x _ => (f x).val)
  · intro x hx
    obtain ⟨hk, hR⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_inter.mpr
      ⟨(mem_chosen_destinations_iff host label u D f k _).mpr ⟨x, hk, rfl⟩, hR⟩
  · intro x hx x' hx' heq
    exact f.injective (Subtype.ext heq)
  · intro y hy
    obtain ⟨hchosen, hR⟩ := Finset.mem_inter.mp hy
    obtain ⟨x, hk, himage⟩ :=
      (mem_chosen_destinations_iff host label u D f k y).mp hchosen
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, ?_⟩, himage⟩
    simpa only [himage] using hR

/-- Eligible chosen-destination weight is exactly local-token weight. Eligibility
is required only for tokens whose actual matching image is the fixed y; the
weight may be any real number. In H2, use eligible k := y ∈ A k. -/
theorem weighted_chosen_indicator_eq_local_sum
    {Token Host Guest Destination : Type*}
    [Fintype Token] [Fintype Guest] [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (y : Destination) (weight : Guest → ℝ)
    (eligible : Guest → Prop) [DecidablePred eligible]
    (hlegal : ∀ x, (f x).val = y → eligible (label x.val)) :
    (∑ k, if eligible k ∧
      y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k
      then weight k else 0) =
    ∑ x : {t : Token // host t = u}, if (f x).val = y then weight (label x.val) else 0 := by
  classical
  by_cases hyD : y ∈ D
  · let x0 : {t : Token // host t = u} := f.symm ⟨y, hyD⟩
    have himage0 : (f x0).val = y := by
      exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hyD⟩)
    have hunique : ∀ x, (f x).val = y → x = x0 := by
      intro x hxy
      exact f.injective (Subtype.ext (hxy.trans himage0.symm))
    have hchosen0 : y ∈ FleetHostHistory.chosenDestinations
        host label u (liftChoice host u D f) (label x0.val) :=
      (mem_chosen_destinations_iff host label u D f (label x0.val) y).mpr
        ⟨x0, rfl, himage0⟩
    have hleft : (∑ k, if eligible k ∧
        y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k
        then weight k else 0) = weight (label x0.val) := by
      calc
        _ = (if eligible (label x0.val) ∧
            y ∈ FleetHostHistory.chosenDestinations host label u
              (liftChoice host u D f) (label x0.val)
            then weight (label x0.val) else 0) := by
          apply Finset.sum_eq_single_of_mem (label x0.val) (Finset.mem_univ _)
          intro k hk hne
          apply if_neg
          rintro ⟨helig, hchosen⟩
          obtain ⟨x, hlabel, hxy⟩ :=
            (mem_chosen_destinations_iff host label u D f k y).mp hchosen
          have hxx0 := hunique x hxy
          subst x
          exact hne hlabel.symm
        _ = weight (label x0.val) := if_pos ⟨hlegal x0 himage0, hchosen0⟩
    have hright : (∑ x : {t : Token // host t = u},
        if (f x).val = y then weight (label x.val) else 0) =
        weight (label x0.val) := by
      calc
        _ = (if (f x0).val = y then weight (label x0.val) else 0) := by
          apply Finset.sum_eq_single_of_mem x0 (Finset.mem_univ _)
          intro x hx hne
          exact if_neg (fun hxy => hne (hunique x hxy))
        _ = weight (label x0.val) := if_pos himage0
    exact hleft.trans hright.symm
  · have hnotimage : ∀ x, (f x).val ≠ y := by
      intro x hxy
      exact hyD (hxy ▸ (f x).property)
    have hleft : (∑ k, if eligible k ∧
        y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k
        then weight k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      apply if_neg
      rintro ⟨helig, hchosen⟩
      obtain ⟨x, hlabel, hxy⟩ :=
        (mem_chosen_destinations_iff host label u D f k y).mp hchosen
      exact hnotimage x hxy
    have hright : (∑ x : {t : Token // host t = u},
        if (f x).val = y then weight (label x.val) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact if_neg (hnotimage x)
    exact hleft.trans hright.symm

set_option maxHeartbeats 800000 in
/-- Direct original-H2-domain adapter. The input is only a pool of legal local
matchings; no schedule, completed embedding, or averaged count is assumed.
Its exact image pool has the same size and every real test sum, while each
lifted option assigns exactly the original omitted-leaf tokens at host u. -/
theorem h2_lift_pool_operations (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A used : Set.Icc 2 n → Finset (Fin n))
    (u : Fin n)
    (P : Finset
      ({t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u} ≃
        {y : Fin n // y ∈ D u}))
    (hlegal : ∀ f ∈ P, ∀ x,
      (f x).val ∈ A x.val.1 ∧ (f x).val ∉ used x.val.1) :
    (P.image (liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u))).card = P.card ∧
    ((P.image (liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u))).Nonempty ↔ P.Nonempty) ∧
    (∀ choice ∈ P.image (liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u)),
      (∀ t, (∃ y, choice t = some y) ↔ host t.1 t.2 = u) ∧
      (∀ t, host t.1 t.2 ≠ u → choice t = none) ∧
      (∀ t y, choice t = some y → y ∈ D u ∧ y ∈ A t.1 ∧ y ∉ used t.1) ∧
      (∀ t t' y, choice t = some y → choice t' = some y → t = t')) ∧
    ∀ test : ((Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Option (Fin n)) → ℝ,
      (∑ choice ∈ P.image (liftChoice
        (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
        u (D u)), test choice) =
      ∑ f ∈ P, test (liftChoice
        (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
        u (D u) f) := by
  classical
  let h : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n :=
    fun t => host t.1 t.2
  let label : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Set.Icc 2 n :=
    fun t => t.1
  have hpool := lift_pool_card_sum h u (D u) P
  refine ⟨hpool.1, hpool.2.1, ?_, hpool.2.2⟩
  intro choice hchoice
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hchoice
  have hstructure := liftChoice_structure h u (D u) f
  have hfresh := liftChoice_allowed_fresh h label u (D u) A used f (hlegal f hf)
  refine ⟨hstructure.1, hstructure.2.1, ?_, hstructure.2.2.2⟩
  intro t y hty
  exact ⟨hstructure.2.2.1 t y hty, hfresh t y hty⟩

end FleetMatchingLift

end



/-!
Exact numerical load-budget bridge for section 6(B) of H2_MATH_PROOF_AUDIT.md.

The constants are q = mu^4/65536, d = mu^2*p/4096, and
B = mu^2*p*n/256. This source is an isolated UNCOMPILED candidate.
It supplies a strict numerical margin, not a graph schedule or H2 proof.
No sign assumption on credit or scaleLog and no upper bound on mu is needed.
-/

namespace FleetH2Budget

/-- The credit and logarithmic allowances together use strictly less than
49/128 of the deletion budget. All constants are stated explicitly. -/
theorem scalar_load_budget_margin {μ p n credit scaleLog : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hpq : p < μ^4 / 65536)
    (hcredit : credit ≤ 25 * p^2 * n / μ^2)
    (hscale : scaleLog ≤ 3 * μ^2 * p * n / 4096) :
    2 * credit + scaleLog < (49 / 128 : ℝ) * (μ^2 * p * n / 256) ∧
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) < μ^2 * p * n / 256 := by
  have hμ2 : 0 < μ^2 := by positivity
  have hsmall : p * 65536 < μ^4 :=
    (lt_div_iff₀ (show (0 : ℝ) < 65536 by norm_num)).mp hpq
  have hscaled : (p * 65536) * (25 * p * n) < μ^4 * (25 * p * n) :=
    mul_lt_mul_of_pos_right hsmall (by positivity)
  have hcreditBound : 25 * p^2 * n / μ^2 < 25 * μ^2 * p * n / 65536 := by
    apply (div_lt_iff₀ hμ2).2
    nlinarith only [hscaled]
  have hcreditStrict : credit < 25 * μ^2 * p * n / 65536 :=
    hcredit.trans_lt hcreditBound
  have hbudget : 0 < μ^2 * p * n / 256 := by positivity
  constructor
  · nlinarith only [hcreditStrict, hscale]
  · nlinarith only [hbudget]

/-- The logarithmic test-count allowance for every real n at least two. -/
theorem log_two_mul_sq_le_three_log (n : ℝ) (hn : 2 ≤ n) :
    Real.log (2 * n^2) ≤ 3 * Real.log n := by
  have hnpos : 0 < n := by linarith
  have hargpos : 0 < 2 * n^2 := by positivity
  have hcube : 2 * n^2 ≤ n^3 := by
    have h := mul_le_mul_of_nonneg_right hn (sq_nonneg n)
    nlinarith only [h]
  calc
    Real.log (2 * n^2) ≤ Real.log (n^3) := Real.log_le_log hargpos hcube
    _ = 3 * Real.log n := by rw [Real.log_pow] <;> norm_num

/-- Substituting d = mu^2*p/4096 and W = d*n/log n gives a positive scale
and the exact logarithmic allowance used by the scalar budget bridge. -/
theorem logarithmic_scale_bound {μ p n : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (hn : 2 ≤ n) :
    0 < (μ^2 * p / 4096) * n / Real.log n ∧
      ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) ≤
        3 * μ^2 * p * n / 4096 := by
  have hnpos : 0 < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hW : 0 < (μ^2 * p / 4096) * n / Real.log n := by positivity
  refine ⟨hW, ?_⟩
  calc
    ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) ≤
        ((μ^2 * p / 4096) * n / Real.log n) * (3 * Real.log n) :=
      mul_le_mul_of_nonneg_left (log_two_mul_sq_le_three_log n hn) (le_of_lt hW)
    _ = 3 * μ^2 * p * n / 4096 := by
      field_simp [ne_of_gt hlog] <;> ring

/-- The complete strict budget margin after the actual H2 scale substitution.
This is the numerical implication needed before selecting the next local pool. -/
theorem load_budget_margin_of_logarithmic_scale {μ p n credit : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (hn : 2 ≤ n)
    (hpq : p < μ^4 / 65536)
    (hcredit : credit ≤ 25 * p^2 * n / μ^2) :
    2 * credit +
        ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) <
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) ∧
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) < μ^2 * p * n / 256 := by
  exact scalar_load_budget_margin hμ hp (by linarith) hpq hcredit
    (logarithmic_scale_bound hμ hp hn).2

end FleetH2Budget


/-!
Actual finite H2 row/column test space and the potential-to-loss implication.
The dependencies are the already kernel-checked potential load bound and the
explicit logarithmic budget. This append is an uncompiled proof attempt.
-/

open scoped BigOperators Classical

namespace FleetH2TestBudget

abbrev Test (n : ℕ) := (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)

/-- The row tests and column tests together have at most two n-squared entries. -/
theorem test_card_le (n : ℕ) : Fintype.card (Test n) ≤ 2 * n ^ 2 := by
  let guestIndex : Set.Icc 2 n → Fin n := fun k =>
    ⟨k.val - 1, by
      have hkLower : 2 ≤ k.val := k.property.1
      have hkUpper : k.val ≤ n := k.property.2
      omega⟩
  have hinj : Function.Injective guestIndex := by
    intro k l h
    apply Subtype.ext
    have heq := congrArg (fun x : Fin n => x.val) h
    change k.val - 1 = l.val - 1 at heq
    have hkLower : 2 ≤ k.val := k.property.1
    have hlLower : 2 ≤ l.val := l.property.1
    omega
  have hguest : Fintype.card (Set.Icc 2 n) ≤ n := by
    calc
      Fintype.card (Set.Icc 2 n) ≤ Fintype.card (Fin n) :=
        Fintype.card_le_of_injective guestIndex hinj
      _ = n := Fintype.card_fin n
  calc
    Fintype.card (Test n) = n * Fintype.card (Set.Icc 2 n) + n * n := by
      simp only [Test, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    _ ≤ n * n + n * n := Nat.add_le_add_right (Nat.mul_le_mul_left n hguest) _
    _ = 2 * n ^ 2 := by ring

/-- The concrete finite test count turns the potential invariant into a
strict load bound, with the original H2 constants and no additional slack. -/
theorem loads_below_deletion_budget (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hp : 0 < p)
    (hpq : p < μ ^ 4 / 65536)
    (load credit : Test n → ℝ)
    (hcredit : ∀ i, credit i ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2)
    (hpotential :
      (∑ i : Test n,
        Real.exp ((load i - 2 * credit i) /
          ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)))) ≤
        (Fintype.card (Test n) : ℝ)) :
    ∀ i, load i < μ ^ 2 * (p * (n : ℝ) / 2) / 128 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith only [hnR]
  have hC : 0 < 2 * (n : ℝ) ^ 2 := by positivity
  have hcard : (Fintype.card (Test n) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    exact_mod_cast test_card_le n
  have hW := (FleetH2Budget.logarithmic_scale_bound hμ hp hnR).1
  intro i
  have hbound := FleetPotentialSchedule.load_le_of_potential_bound
    (Finset.univ : Finset (Test n)) i (Finset.mem_univ i)
    ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ))
    (2 * (n : ℝ) ^ 2) hW hC load credit (hpotential.trans hcard)
  have hbudget := FleetH2Budget.load_budget_margin_of_logarithmic_scale
    hμ hp hnR hpq (hcredit i)
  have hstrict : load i < μ ^ 2 * p * (n : ℝ) / 256 :=
    hbound.trans_lt (hbudget.1.trans hbudget.2)
  convert hstrict using 1 <;> ring

/-- Applied to the literal row intersections and eligible weighted columns,
the potential invariant gives precisely the two local-pool loss premises.
The used set may be frozen separately at each prospective host. -/
theorem row_column_losses_below_budget (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hp : 0 < p)
    (hpq : p < μ ^ 4 / 65536)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (used : Fin n → Set.Icc 2 n → Finset (Fin n))
    (credit : Test n → ℝ)
    (hcredit : ∀ i, credit i ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2)
    (hpotential :
      (∑ i : Test n,
        Real.exp (((match i with
          | Sum.inl (u, k) => ((D u ∩ A k ∩ used u k).card : ℝ)
          | Sum.inr (u, y) => if y ∈ D u then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0
            else 0) - 2 * credit i) /
          ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)))) ≤
        (Fintype.card (Test n) : ℝ)) :
    ∀ u,
      (∀ k, ((D u ∩ A k ∩ used u k).card : ℝ) <
        μ ^ 2 * (p * (n : ℝ) / 2) / 128) ∧
      (∀ y ∈ D u,
        (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0) <
          μ ^ 2 * (p * (n : ℝ) / 2) / 128) := by
  let load : Test n → ℝ := fun i => match i with
    | Sum.inl (u, k) => ((D u ∩ A k ∩ used u k).card : ℝ)
    | Sum.inr (u, y) => if y ∈ D u then
        ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0
      else 0
  have hload := loads_below_deletion_budget n μ p hn hμ hp hpq
    load credit hcredit hpotential
  intro u
  constructor
  · intro k
    exact hload (Sum.inl (u, k))
  · intro y hy
    simpa only [load, if_pos hy] using hload (Sum.inr (u, y))

end FleetH2TestBudget



/-!
UNCOMPILED across-host deterministic credit totals for the H2 potential.
The literal summands freeze at u >= v. Column credit is also zero outside
D v and D u, and eligibility y in A k is retained before invoking H9.
This file does not construct a legal schedule or prove the full H2 target.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2Credits

/-- Frozen row credits have total at most 8*p^2*n/mu^2. The overlap estimate
is only used for distinct hosts, because active credits require u < v. -/
theorem row_credit_total_le {U K Y : Type*} [Fintype U] [LinearOrder U]
    (D : U → Finset Y) (w : U → K → ℝ) (μ p n : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hw : ∀ u k, 0 ≤ w u k)
    (hoverlap : ∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * n)
    (hmass : ∀ k, (∑ u, w u k) ≤ p * n / μ)
    (v : U) (k : K) :
    (∑ u, if u < v then
      (4 / (μ * p * n)) * w u k * ((D u ∩ D v).card : ℝ) else 0) ≤
      8 * p ^ 2 * n / μ ^ 2 := by
  classical
  let β : ℝ := 4 / (μ * p * n)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hcoefficient : 0 ≤ β * (2 * p ^ 2 * n) := by positivity
  change (∑ u, if u < v then β * w u k * ((D u ∩ D v).card : ℝ) else 0) ≤
    8 * p ^ 2 * n / μ ^ 2
  calc
    (∑ u, if u < v then β * w u k * ((D u ∩ D v).card : ℝ) else 0) ≤
        ∑ u, β * w u k * (2 * p ^ 2 * n) := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases huv : u < v
      · simp only [if_pos huv]
        exact mul_le_mul_of_nonneg_left (hoverlap u v (ne_of_lt huv))
          (mul_nonneg hβ (hw u k))
      · simp only [if_neg huv]
        exact mul_nonneg (mul_nonneg hβ (hw u k)) (by positivity)
    _ = (β * (2 * p ^ 2 * n)) * (∑ u, w u k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ ≤ (β * (2 * p ^ 2 * n)) * (p * n / μ) :=
      mul_le_mul_of_nonneg_left (hmass k) hcoefficient
    _ = 8 * p ^ 2 * n / μ ^ 2 := by
      dsimp [β]
      field_simp [ne_of_gt hμ, ne_of_gt hp, ne_of_gt hn] <;> ring

/-- Frozen weighted column credits total at most 25*p^2*n/mu^2.
H9 remains conditional on y in A k, and the right-degree estimate remains
conditional on y in D v. The conclusion holds for every y, with zero credit
when y is outside D v. -/
theorem column_credit_total_le {U K Y : Type*}
    [Fintype U] [LinearOrder U] [Fintype K]
    (D : U → Finset Y) (A : K → Finset Y) (w : U → K → ℝ)
    (μ p n : ℝ) (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hμOne : μ ≤ 1) (hpQuarter : p ≤ 1 / 4)
    (hw : ∀ u k, 0 ≤ w u k)
    (hincoming : ∀ k, ∀ y ∈ A k,
      (∑ u, if y ∈ D u then w u k else 0) ≤ 10 * p ^ 2 * n / μ)
    (hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k, if y ∈ A k then w v k else 0) ≤
        (1 + p) * μ * (p * n / 2))
    (v : U) (y : Y) :
    (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * n)) *
        (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
      25 * p ^ 2 * n / μ ^ 2 := by
  classical
  let β : ℝ := 4 / (μ * p * n)
  let C : ℝ := 10 * p ^ 2 * n / μ
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
    β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
      25 * p ^ 2 * n / μ ^ 2
  by_cases hy : y ∈ D v
  · have hterm_nonneg (u : U) :
        0 ≤ ∑ k, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0 := by
      apply Finset.sum_nonneg
      intro k hk
      by_cases hA : y ∈ A k
      · simp only [if_pos hA]
        apply mul_nonneg (hw v k)
        by_cases hD : y ∈ D u
        · simpa only [if_pos hD] using hw u k
        · simp only [if_neg hD, le_refl]
      · simp only [if_neg hA, le_refl]
    have hremove (u : U) :
        (if u < v ∧ y ∈ D v ∧ y ∈ D u then
          β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
        β * (∑ k, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) := by
      by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
      · simp only [if_pos hactive, if_pos hactive.2.2, le_refl]
      · simp only [if_neg hactive]
        exact mul_nonneg hβ (hterm_nonneg u)
    have hgroup (k : K) :
        (∑ u, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) =
        if y ∈ A k then
          w v k * (∑ u, if y ∈ D u then w u k else 0) else 0 := by
      by_cases hA : y ∈ A k
      · simp only [if_pos hA, Finset.mul_sum]
      · simp only [if_neg hA, Finset.sum_const_zero]
    have hincoming_scaled :
        (∑ k, if y ∈ A k then
          w v k * (∑ u, if y ∈ D u then w u k else 0) else 0) ≤
        ∑ k, if y ∈ A k then w v k * C else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hA : y ∈ A k
      · simp only [if_pos hA]
        exact mul_le_mul_of_nonneg_left (hincoming k y hA) (hw v k)
      · simp only [if_neg hA, le_refl]
    have hlabels : (∑ k, if y ∈ A k then w v k * C else 0) =
        C * (∑ k, if y ∈ A k then w v k else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hA : y ∈ A k
      · simp only [if_pos hA]
        exact mul_comm _ _
      · simp only [if_neg hA, mul_zero]
    have hfactor : 20 * (1 + p) ≤ 25 := by linarith only [hpQuarter]
    have hmuFactor := mul_le_mul_of_nonneg_left hμOne
      (show 0 ≤ 20 * (1 + p) by positivity)
    have hcoef : 20 * (1 + p) * μ ≤ 25 := by
      nlinarith only [hfactor, hmuFactor]
    have hscaled := mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ p ^ 2 * n by positivity)
    have hfinal : 20 * (1 + p) * p ^ 2 * n / μ ≤
        25 * p ^ 2 * n / μ ^ 2 := by
      apply (le_div_iff₀ (show 0 < μ ^ 2 by positivity)).2
      calc
        (20 * (1 + p) * p ^ 2 * n / μ) * μ ^ 2 =
            20 * (1 + p) * μ * p ^ 2 * n := by
          field_simp [ne_of_gt hμ] <;> ring
        _ ≤ 25 * p ^ 2 * n := by nlinarith only [hscaled]
    calc
      (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
        β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
          ∑ u, β * (∑ k, if y ∈ A k then
            w v k * (if y ∈ D u then w u k else 0) else 0) :=
        Finset.sum_le_sum (fun u hu => hremove u)
      _ = β * (∑ u, ∑ k, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) := by
        rw [Finset.mul_sum]
      _ = β * (∑ k, ∑ u, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) := by
        rw [Finset.sum_comm]
      _ = β * (∑ k, if y ∈ A k then
          w v k * (∑ u, if y ∈ D u then w u k else 0) else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        exact hgroup k
      _ ≤ β * (∑ k, if y ∈ A k then w v k * C else 0) :=
        mul_le_mul_of_nonneg_left hincoming_scaled hβ
      _ = β * (C * (∑ k, if y ∈ A k then w v k else 0)) := by rw [hlabels]
      _ ≤ β * (C * ((1 + p) * μ * (p * n / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hdegree v y hy) hC) hβ
      _ = 20 * (1 + p) * p ^ 2 * n / μ := by
        dsimp [β, C]
        field_simp [ne_of_gt hμ, ne_of_gt hp, ne_of_gt hn] <;> ring
      _ ≤ 25 * p ^ 2 * n / μ ^ 2 := hfinal
  · calc
      (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
        β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        exact if_neg (fun hactive => hy hactive.2.1)
      _ ≤ 25 * p ^ 2 * n / μ ^ 2 := by positivity

end FleetH2Credits

end


/-!
Concrete finite prefixes of the checked H2 row and column allowances.

The prefix is indexed by the actual host value, starts at zero, and adds
the current host's frozen allowance at each stage. Both concrete bundles
include allowance nonnegativity, a uniform bound on every prefix, and exact
freezing at and after the prospective host, including beyond the horizon.
No history schedule or completed assignment is assumed.

This append has not been compiled.
-/

noncomputable section

namespace FleetCreditPrefixes

open scoped BigOperators Classical

def creditPrefix {n : ℕ} (allowance : Fin n → ℝ) (t : ℕ) : ℝ :=
  ∑ u : Fin n, if u.val < t then allowance u else 0

def rowAllowance {K Y : Type*} {n : ℕ}
    (D : Fin n → Finset Y) (w : Fin n → K → ℝ) (μ p : ℝ)
    (v : Fin n) (k : K) (u : Fin n) : ℝ :=
  if u < v then
    (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ)
  else 0

def columnAllowance {K Y : Type*} [Fintype K] {n : ℕ}
    (D : Fin n → Finset Y) (A : K → Finset Y) (w : Fin n → K → ℝ)
    (μ p : ℝ) (v : Fin n) (y : Y) (u : Fin n) : ℝ :=
  if u < v ∧ y ∈ D v ∧ y ∈ D u then
    (4 / (μ * p * (n : ℝ))) *
      (∑ k, if y ∈ A k then w v k * w u k else 0)
  else 0

theorem credit_prefix_zero {n : ℕ} (allowance : Fin n → ℝ) :
    creditPrefix allowance 0 = 0 := by
  simp [creditPrefix]

theorem credit_prefix_step {n : ℕ} (allowance : Fin n → ℝ)
    (t : ℕ) (ht : t < n) :
    creditPrefix allowance (t + 1) =
      creditPrefix allowance t + allowance (⟨t, ht⟩ : Fin n) := by
  let current : Fin n := ⟨t, ht⟩
  have hsplit (u : Fin n) :
      (if u.val < t + 1 then allowance u else 0) =
        (if u.val < t then allowance u else 0) +
        (if u = current then allowance u else 0) := by
    by_cases hu : u = current
    · subst u
      simp [current]
    · have hval : u.val ≠ t := by
        intro hval
        apply hu
        apply Fin.ext
        exact hval
      have hiff : u.val < t + 1 ↔ u.val < t := by omega
      simp only [hiff, if_neg hu, add_zero]
  unfold creditPrefix
  calc
    (∑ u : Fin n, if u.val < t + 1 then allowance u else 0) =
        ∑ u : Fin n, ((if u.val < t then allowance u else 0) +
          (if u = current then allowance u else 0)) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact hsplit u
    _ = (∑ u : Fin n, if u.val < t then allowance u else 0) +
        ∑ u : Fin n, if u = current then allowance u else 0 :=
      Finset.sum_add_distrib
    _ = (∑ u : Fin n, if u.val < t then allowance u else 0) +
        allowance (⟨t, ht⟩ : Fin n) := by
      simp [current]

theorem credit_prefix_bounds {n : ℕ} (allowance : Fin n → ℝ)
    (hnonneg : ∀ u, 0 ≤ allowance u) (t : ℕ) :
    0 ≤ creditPrefix allowance t ∧
      creditPrefix allowance t ≤ ∑ u, allowance u := by
  unfold creditPrefix
  constructor
  · apply Finset.sum_nonneg
    intro u hu
    by_cases hut : u.val < t
    · simpa only [if_pos hut] using hnonneg u
    · simp only [if_neg hut, le_refl]
  · apply Finset.sum_le_sum
    intro u hu
    by_cases hut : u.val < t
    · simp only [if_pos hut, le_refl]
    · simpa only [if_neg hut] using hnonneg u

theorem row_credit_prefix_bundle {K Y : Type*} {n : ℕ}
    (D : Fin n → Finset Y) (w : Fin n → K → ℝ) (μ p : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hw : ∀ u k, 0 ≤ w u k)
    (hoverlap : ∀ u v, u ≠ v →
      ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ))
    (hmass : ∀ k, (∑ u, w u k) ≤ p * (n : ℝ) / μ)
    (v : Fin n) (k : K) :
    (∀ u, 0 ≤ rowAllowance D w μ p v k u) ∧
    creditPrefix (rowAllowance D w μ p v k) 0 = 0 ∧
    (∀ t, 0 ≤ creditPrefix (rowAllowance D w μ p v k) t ∧
      creditPrefix (rowAllowance D w μ p v k) t ≤
        8 * p ^ 2 * (n : ℝ) / μ ^ 2) ∧
    (∀ t (ht : t < n),
      creditPrefix (rowAllowance D w μ p v k) (t + 1) =
        creditPrefix (rowAllowance D w μ p v k) t +
          rowAllowance D w μ p v k (⟨t, ht⟩ : Fin n)) ∧
    (∀ t, v.val ≤ t →
      creditPrefix (rowAllowance D w μ p v k) (t + 1) =
        creditPrefix (rowAllowance D w μ p v k) t) := by
  let allowance : Fin n → ℝ := rowAllowance D w μ p v k
  have hβ : 0 ≤ 4 / (μ * p * (n : ℝ)) := by positivity
  have hnonneg : ∀ u, 0 ≤ allowance u := by
    intro u
    by_cases huv : u < v
    · simpa only [allowance, rowAllowance, if_pos huv] using
        mul_nonneg (mul_nonneg hβ (hw u k))
          (show 0 ≤ ((D u ∩ D v).card : ℝ) by positivity)
    · simp only [allowance, rowAllowance, if_neg huv, le_refl]
  have htotal : (∑ u, allowance u) ≤ 8 * p ^ 2 * (n : ℝ) / μ ^ 2 :=
    FleetH2Credits.row_credit_total_le D w μ p (n : ℝ)
      hμ hp hn hw hoverlap hmass v k
  refine ⟨hnonneg, credit_prefix_zero allowance, ?_, ?_, ?_⟩
  · intro t
    have hprefix := credit_prefix_bounds allowance hnonneg t
    exact ⟨hprefix.1, hprefix.2.trans htotal⟩
  · intro t ht
    exact credit_prefix_step allowance t ht
  · intro t hvt
    change creditPrefix allowance (t + 1) = creditPrefix allowance t
    unfold creditPrefix
    apply Finset.sum_congr rfl
    intro u hu
    by_cases huv : u < v
    · have huv' : u.val < v.val := huv
      have hut : u.val < t := lt_of_lt_of_le huv' hvt
      have hutNext : u.val < t + 1 := by omega
      simp only [if_pos hut, if_pos hutNext]
    · simp only [allowance, rowAllowance, if_neg huv, ite_self]

theorem column_credit_prefix_bundle {K Y : Type*} [Fintype K] {n : ℕ}
    (D : Fin n → Finset Y) (A : K → Finset Y) (w : Fin n → K → ℝ)
    (μ p : ℝ) (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hμOne : μ ≤ 1) (hpQuarter : p ≤ 1 / 4)
    (hw : ∀ u k, 0 ≤ w u k)
    (hincoming : ∀ k, ∀ y ∈ A k,
      (∑ u, if y ∈ D u then w u k else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ)
    (hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k, if y ∈ A k then w v k else 0) ≤
        (1 + p) * μ * (p * (n : ℝ) / 2))
    (v : Fin n) (y : Y) :
    (∀ u, 0 ≤ columnAllowance D A w μ p v y u) ∧
    creditPrefix (columnAllowance D A w μ p v y) 0 = 0 ∧
    (∀ t, 0 ≤ creditPrefix (columnAllowance D A w μ p v y) t ∧
      creditPrefix (columnAllowance D A w μ p v y) t ≤
        25 * p ^ 2 * (n : ℝ) / μ ^ 2) ∧
    (∀ t (ht : t < n),
      creditPrefix (columnAllowance D A w μ p v y) (t + 1) =
        creditPrefix (columnAllowance D A w μ p v y) t +
          columnAllowance D A w μ p v y (⟨t, ht⟩ : Fin n)) ∧
    (∀ t, v.val ≤ t →
      creditPrefix (columnAllowance D A w μ p v y) (t + 1) =
        creditPrefix (columnAllowance D A w μ p v y) t) := by
  let allowance : Fin n → ℝ := columnAllowance D A w μ p v y
  have hβ : 0 ≤ 4 / (μ * p * (n : ℝ)) := by positivity
  have hnonneg : ∀ u, 0 ≤ allowance u := by
    intro u
    by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
    · simp only [allowance, columnAllowance, if_pos hactive]
      apply mul_nonneg hβ
      apply Finset.sum_nonneg
      intro k hk
      by_cases hA : y ∈ A k
      · simpa only [if_pos hA] using mul_nonneg (hw v k) (hw u k)
      · simp only [if_neg hA, le_refl]
    · simp only [allowance, columnAllowance, if_neg hactive, le_refl]
  have htotal : (∑ u, allowance u) ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2 :=
    FleetH2Credits.column_credit_total_le D A w μ p (n : ℝ)
      hμ hp hn hμOne hpQuarter hw hincoming hdegree v y
  refine ⟨hnonneg, credit_prefix_zero allowance, ?_, ?_, ?_⟩
  · intro t
    have hprefix := credit_prefix_bounds allowance hnonneg t
    exact ⟨hprefix.1, hprefix.2.trans htotal⟩
  · intro t ht
    exact credit_prefix_step allowance t ht
  · intro t hvt
    change creditPrefix allowance (t + 1) = creditPrefix allowance t
    unfold creditPrefix
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
    · have huv' : u.val < v.val := hactive.1
      have hut : u.val < t := lt_of_lt_of_le huv' hvt
      have hutNext : u.val < t + 1 := by omega
      simp only [if_pos hut, if_pos hutNext]
    · simp only [allowance, columnAllowance, if_neg hactive, ite_self]

end FleetCreditPrefixes

end


/-!
Actual H2 test loads and deterministic credit accounting.
The optional history and selected choice remain concrete token maps. These
definitions do not assume a full schedule or a completed embedding.
This append contains complete proof attempts and has not been compiled.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2Construction

abbrev Test (n : ℕ) := FleetH2TestBudget.Test n

def usedAt {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (old : Token → Option (Fin n)) (v : Fin n) (k : Set.Icc 2 n) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∃ x, label x = k ∧
    (if host x < v then old x else none) = some y

def chosenAt {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (k : Set.Icc 2 n) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y

def load {Token : Type*} {n : ℕ}
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (old : Token → Option (Fin n)) (test : Test n) : ℝ :=
  match test with
  | Sum.inl (v, k) => ((D v ∩ A k ∩ usedAt host label old v k).card : ℝ)
  | Sum.inr (v, y) => if y ∈ D v then
      ∑ k : Set.Icc 2 n,
        if y ∈ A k ∧ y ∈ usedAt host label old v k then (w v k : ℝ) else 0
    else 0

def allowance {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (u : Fin n) (test : Test n) : ℝ :=
  match test with
  | Sum.inl (v, k) => if u < v then
      (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * ((D u ∩ D v).card : ℝ)
    else 0
  | Sum.inr (v, y) => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
    else 0

def credit {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (t : ℕ) (test : Test n) : ℝ :=
  ∑ u : Fin n, if u.val < t then allowance μ p D A w u test else 0

def increment {Token : Type*} {n : ℕ}
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (test : Test n) : ℝ :=
  match test with
  | Sum.inl (v, k) => if u < v then
      ((D v ∩ A k ∩ chosenAt host label u choice k).card : ℝ)
    else 0
  | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
      ∑ k : Set.Icc 2 n,
        if y ∈ A k ∧ y ∈ chosenAt host label u choice k then (w v k : ℝ) else 0
    else 0

private theorem row_allowance_eq {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (u v : Fin n) (k : Set.Icc 2 n) :
    allowance μ p D A w u (Sum.inl (v, k)) =
      FleetCreditPrefixes.rowAllowance D (fun u k => (w u k : ℝ)) μ p v k u := by
  by_cases huv : u < v
  · simp only [allowance, FleetCreditPrefixes.rowAllowance, if_pos huv] <;>
      (apply congrArg (fun c : ℕ => (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * (c : ℝ))
       apply congrArg Finset.card
       apply Finset.ext
       intro z
       simp only [Finset.mem_inter])
  · simp only [allowance, FleetCreditPrefixes.rowAllowance, if_neg huv]

private theorem column_allowance_eq {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (u v y : Fin n) :
    allowance μ p D A w u (Sum.inr (v, y)) =
      FleetCreditPrefixes.columnAllowance D A (fun u k => (w u k : ℝ)) μ p v y u := by
  by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
  · simp only [allowance, FleetCreditPrefixes.columnAllowance, if_pos hactive] <;>
      (apply congrArg (fun r : ℝ => (4 / (μ * p * (n : ℝ))) * r)
       apply Finset.sum_congr rfl
       intro k hk
       by_cases hA : y ∈ A k
       · simp only [if_pos hA]
       · simp only [if_neg hA])
  · simp only [allowance, FleetCreditPrefixes.columnAllowance, if_neg hactive]

private theorem row_credit_eq {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (v : Fin n) (k : Set.Icc 2 n) (t : ℕ) :
    credit μ p D A w t (Sum.inl (v, k)) =
      FleetCreditPrefixes.creditPrefix
        (FleetCreditPrefixes.rowAllowance D (fun u k => (w u k : ℝ)) μ p v k) t := by
  unfold credit FleetCreditPrefixes.creditPrefix
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hut : u.val < t
  · simp only [if_pos hut]
    exact row_allowance_eq μ p D A w u v k
  · simp only [if_neg hut]

private theorem column_credit_eq {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (v y : Fin n) (t : ℕ) :
    credit μ p D A w t (Sum.inr (v, y)) =
      FleetCreditPrefixes.creditPrefix
        (FleetCreditPrefixes.columnAllowance D A (fun u k => (w u k : ℝ)) μ p v y) t := by
  unfold credit FleetCreditPrefixes.creditPrefix
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hut : u.val < t
  · simp only [if_pos hut]
    exact column_allowance_eq μ p D A w u v y
  · simp only [if_neg hut]

theorem initial_accounting {Token : Type*} {n : ℕ} (μ p W : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n) :
    (∀ test, load D A w host label (fun _ => none) test = 0) ∧
    (∀ test, credit μ p D A w 0 test = 0) ∧
    FleetPotential.potential (Finset.univ : Finset (Test n)) W
      (load D A w host label (fun _ => none)) (credit μ p D A w 0) =
        (Fintype.card (Test n) : ℝ) := by
  have hempty (v : Fin n) (k : Set.Icc 2 n) :
      usedAt host label (fun _ => none) v k = ∅ := by
    simpa only [usedAt, ite_self] using
      (FleetH2HistoryLoads.empty_frozen_used host label v k)
  have hload : ∀ test, load D A w host label (fun _ => none) test = 0 := by
    intro test
    cases test with
    | inl pair =>
      rcases pair with ⟨v, k⟩
      simp only [load, hempty, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
    | inr pair =>
      rcases pair with ⟨v, y⟩
      by_cases hy : y ∈ D v
      · simp only [load, if_pos hy]
        apply Finset.sum_eq_zero
        intro k hk
        simp only [hempty, Finset.not_mem_empty, and_false, if_false]
      · simp only [load, if_neg hy]
  have hcredit : ∀ test, credit μ p D A w 0 test = 0 := by
    intro test
    simp [credit]
  refine ⟨hload, hcredit, ?_⟩
  simp [FleetPotential.potential, hload, hcredit]

theorem load_accounting_step {Token : Type*} {n : ℕ}
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (admissible : Token → Fin n → Prop) (t : ℕ) (ht : t < n)
    (old choice : Token → Option (Fin n))
    (hvalid : FleetConcreteHistorySchedule.ValidHistory host label admissible t old)
    (hfresh : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ∀ test,
      load D A w host label (FleetHostHistory.assignHost host (⟨t, ht⟩ : Fin n) old choice) test =
        load D A w host label old test +
          increment D A w host label (⟨t, ht⟩ : Fin n) choice test := by
  have hdomain : ∀ x, (∃ y, old x = some y) ↔ host x < (⟨t, ht⟩ : Fin n) := by
    intro x
    exact hvalid.1 x
  have hunassigned :=
    (FleetH2HistoryLoads.current_history_is_frozen host (⟨t, ht⟩ : Fin n) old hdomain).2
  have hassign : FleetHostHistory.assignHost host (⟨t, ht⟩ : Fin n) old choice =
      (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) := by
    funext x
    by_cases hx : host x = (⟨t, ht⟩ : Fin n)
    · simp only [FleetHostHistory.assignHost, if_pos hx]
    · simp only [FleetHostHistory.assignHost, if_neg hx]
  intro test
  rw [hassign]
  cases test with
  | inl pair =>
    rcases pair with ⟨v, k⟩
    simpa only [load, increment, usedAt, chosenAt] using
      (FleetH2HistoryLoads.row_loss_increment
        host label (⟨t, ht⟩ : Fin n) v old choice k D A hunassigned hfresh)
  | inr pair =>
    rcases pair with ⟨v, y⟩
    simpa only [load, increment, usedAt, chosenAt] using
      (FleetH2HistoryLoads.column_loss_increment
        host label (⟨t, ht⟩ : Fin n) v y old choice D A w hunassigned hfresh)

theorem credit_accounting_step {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (t : ℕ) (ht : t < n) :
    ∀ test, credit μ p D A w (t + 1) test =
      credit μ p D A w t test + allowance μ p D A w (⟨t, ht⟩ : Fin n) test := by
  intro test
  simpa only [credit, FleetCreditPrefixes.creditPrefix] using
    (FleetCreditPrefixes.credit_prefix_step
      (fun u => allowance μ p D A w u test) t ht)

theorem credit_allowance_bounds {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hμOne : μ ≤ 1) (hpQuarter : p ≤ 1 / 4)
    (hoverlap : ∀ u v, u ≠ v →
      ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ))
    (hmass : ∀ k, (∑ u, (w u k : ℝ)) ≤ p * (n : ℝ) / μ)
    (hincoming : ∀ k, ∀ y ∈ A k,
      (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ)
    (hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) else 0) ≤
        (1 + p) * μ * (p * (n : ℝ) / 2)) :
    (∀ u test, 0 ≤ allowance μ p D A w u test) ∧
    (∀ t test, 0 ≤ credit μ p D A w t test ∧
      credit μ p D A w t test ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2) := by
  let wR : Fin n → Set.Icc 2 n → ℝ := fun u k => (w u k : ℝ)
  have hwR : ∀ u k, 0 ≤ wR u k := by
    intro u k
    dsimp [wR]
    positivity
  have hrow (v : Fin n) (k : Set.Icc 2 n) :=
    FleetCreditPrefixes.row_credit_prefix_bundle
      D wR μ p hμ hp hn hwR
      (by
        intro u v huv
        convert hoverlap u v huv using 1 <;>
          (apply congrArg (fun c : ℕ => (c : ℝ))
           apply congrArg Finset.card
           apply Finset.ext
           intro y
           simp only [Finset.mem_inter]))
      hmass v k
  have hcolumn (v y : Fin n) :=
    FleetCreditPrefixes.column_credit_prefix_bundle
      D A wR μ p hμ hp hn hμOne hpQuarter hwR
      (by
        intro k y hy
        convert hincoming k y hy using 1 <;>
          (apply Finset.sum_congr rfl
           intro u hu
           by_cases hD : y ∈ D u
           · simp only [wR, if_pos hD]
           · simp only [if_neg hD]))
      (by
        intro v y hy
        convert hdegree v y hy using 1 <;>
          (apply Finset.sum_congr rfl
           intro k hk
           by_cases hA : y ∈ A k
           · simp only [wR, if_pos hA]
           · simp only [if_neg hA]))
      v y
  have hEightTwentyFive : 8 * p ^ 2 * (n : ℝ) / μ ^ 2 ≤
      25 * p ^ 2 * (n : ℝ) / μ ^ 2 := by
    have hnonneg : 0 ≤ p ^ 2 * (n : ℝ) / μ ^ 2 := by positivity
    nlinarith only [hnonneg]
  constructor
  · intro u test
    cases test with
    | inl pair =>
      rcases pair with ⟨v, k⟩
      rw [row_allowance_eq]
      exact (hrow v k).1 u
    | inr pair =>
      rcases pair with ⟨v, y⟩
      rw [column_allowance_eq]
      exact (hcolumn v y).1 u
  · intro t test
    cases test with
    | inl pair =>
      rcases pair with ⟨v, k⟩
      rw [row_credit_eq]
      have hbound := (hrow v k).2.2.1 t
      exact ⟨hbound.1, hbound.2.trans hEightTwentyFive⟩
    | inr pair =>
      rcases pair with ⟨v, y⟩
      rw [column_credit_eq]
      exact (hcolumn v y).2.2.1 t

end FleetH2Construction

end


/-!
UNCOMPILED optional-pool availability composition for the actual H2 tokens.
Only the local matching-pool theorem, exact matching lift, actual pool statistics,
and concrete accountant definitions are used. No successful schedule is assumed.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2OptionalPool

private theorem chosen_at_eq_history {Token : Type*} {n : ℕ}
    (tokHost : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (k : Set.Icc 2 n) :
    FleetH2Construction.chosenAt tokHost label u choice k =
      FleetHostHistory.chosenDestinations tokHost label u choice k := by
  ext y
  simp only [FleetH2Construction.chosenAt, FleetHostHistory.chosenDestinations,
    Finset.mem_filter, Finset.mem_univ, true_and]

private theorem lifted_row_count {Token : Type*} [Fintype Token] {n : ℕ}
    (tokHost : Token → Fin n) (label : Token → Set.Icc 2 n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u v : Fin n) (k : Set.Icc 2 n)
    (f : {t : Token // tokHost t = u} ≃ {y : Fin n // y ∈ D u}) :
    ((D v ∩ A k ∩ FleetH2Construction.chosenAt tokHost label u
      (FleetMatchingLift.liftChoice tokHost u (D u) f) k).card : ℝ) =
      (((Finset.univ : Finset {t : Token // tokHost t = u}).filter
        fun t => label t.val = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) := by
  classical
  have h := FleetMatchingLift.chosen_intersection_card_eq_local_count
    tokHost label u (D u) f k (D v ∩ A k)
  have hnat : (D v ∩ A k ∩ FleetH2Construction.chosenAt tokHost label u
      (FleetMatchingLift.liftChoice tokHost u (D u) f) k).card =
      ((Finset.univ : Finset {t : Token // tokHost t = u}).filter
        fun t => label t.val = k ∧ (f t).val ∈ D v ∩ A k).card := by
    convert h using 1 <;>
      apply congrArg Finset.card <;>
      ext z <;>
      simp only [chosen_at_eq_history, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and] <;>
      tauto
  exact_mod_cast hnat

private theorem lifted_column_sum {Token : Type*} [Fintype Token] {n : ℕ}
    (tokHost : Token → Fin n) (label : Token → Set.Icc 2 n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u : Fin n) (y : Fin n) (weight : Set.Icc 2 n → ℝ)
    (f : {t : Token // tokHost t = u} ≃ {z : Fin n // z ∈ D u})
    (hlegal : ∀ t, (f t).val ∈ A (label t.val)) :
    (∑ k : Set.Icc 2 n, if y ∈ A k ∧
      y ∈ FleetH2Construction.chosenAt tokHost label u
        (FleetMatchingLift.liftChoice tokHost u (D u) f) k
      then weight k else 0) =
    ∑ t : {token : Token // tokHost token = u},
      if (f t).val = y then weight (label t.val) else 0 := by
  classical
  have h := FleetMatchingLift.weighted_chosen_indicator_eq_local_sum
    tokHost label u (D u) f y weight (fun k => y ∈ A k)
    (by
      intro t hty
      simpa only [hty] using hlegal t)
  simp only [chosen_at_eq_history]
  convert h using 1 <;>
    apply Finset.sum_congr rfl <;>
    intro z hz <;>
    split_ifs <;> rfl


theorem exists_optional_pool (n : ℕ) (μ p d : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (hμ : 0 < μ) (hμOne : μ ≤ 1) (hp : 0 < p)
    (hpSmall : p ≤ μ / 4096)
    (hW : 0 ≤ d * (n : ℝ) / Real.log (n : ℝ))
    (hWsmall : d * (n : ℝ) / Real.log (n : ℝ) ≤
      μ ^ 3 * (p * (n : ℝ) / 2) / 16384)
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hsource :
      let w (u : Fin n) (k : Set.Icc 2 n) :=
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
      let m := p * (n : ℝ) / 2
      let near (x y : ℝ) := |x - y| ≤ p * y
      (∀ u, ∑ k, w u k = (D u).card) ∧
      (∀ u, near (D u).card m) ∧
      (∀ u k, (w u k : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ)) ∧
      (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
      (∀ u, ∀ y ∈ D u,
        near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
      (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
        near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)))
    (u : Fin n) (used : Set.Icc 2 n → Finset (Fin n))
    (old : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Option (Fin n))
    (holdused : ∀ x y, old x = some y → y ∈ used x.1)
    (hrowLoss : ∀ k, ((D u ∩ A k ∩ used k).card : ℝ) ≤
      μ ^ 2 * (p * (n : ℝ) / 2) / 128)
    (hcolLoss : ∀ y ∈ D u,
      (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used k then
        (Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u} : ℝ) else 0) ≤
      μ ^ 2 * (p * (n : ℝ) / 2) / 128) :
    let w (v : Fin n) (k : Set.Icc 2 n) :=
      Nat.card {x : {z : Fin k // z ∉ C k} // host k x = v}
    let tokHost : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n :=
      fun t => host t.1 t.2
    let label : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Set.Icc 2 n :=
      fun t => t.1
    ∃ Q : Finset ((Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Option (Fin n)),
      Q.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ ∧ Q.Nonempty ∧
      (∀ choice ∈ Q,
        (∀ t, (∃ y, choice t = some y) ↔ tokHost t = u) ∧
        (∀ t, tokHost t ≠ u → choice t = none) ∧
        (∀ t y, choice t = some y → y ∈ D (tokHost t) ∩ A (label t)) ∧
        (∀ t t' y, choice t = some y → choice t' = some y → t = t') ∧
        (∀ t t' y, tokHost t = u → label t = label t' →
          choice t = some y → old t' = some y → False)) ∧
      (∀ choice ∈ Q, ∀ test : (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n),
        0 ≤ FleetH2Construction.increment D A w tokHost label u choice test ∧
        FleetH2Construction.increment D A w tokHost label u choice test ≤
          d * (n : ℝ) / Real.log (n : ℝ)) ∧
      ∀ test : (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n),
        (∑ choice ∈ Q, FleetH2Construction.increment D A w tokHost label u choice test) ≤
          (Q.card : ℝ) * FleetH2Construction.allowance μ p D A w u test := by
  dsimp only
  let Token := Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}
  let tokHost : Token → Fin n := fun t => host t.1 t.2
  let label : Token → Set.Icc 2 n := fun t => t.1
  let X := {t : Token // tokHost t = u}
  let Y := {y : Fin n // y ∈ D u}
  let w (v : Fin n) (k : Set.Icc 2 n) :=
    Nat.card {x : {z : Fin k // z ∉ C k} // host k x = v}
  let W : ℝ := d * (n : ℝ) / Real.log (n : ℝ)
  have hcap : ∀ (a : Fin n) (k : Set.Icc 2 n),
      (Nat.card {x : {z : Fin k // z ∉ C k} // host k x = a} : ℝ) ≤ W :=
    hsource.2.2.1
  obtain ⟨P, hPcard, hPne, hlegal, hsparse, hfrequency⟩ :=
    FleetH2LocalPool.local_host_pool n μ p d C host D A
      hμ hμOne hp hpSmall hWsmall hsize hsource u used hrowLoss hcolLoss
  let lift : (X ≃ Y) → Token → Option (Fin n) :=
    FleetMatchingLift.liftChoice tokHost u (D u)
  let Q : Finset (Token → Option (Fin n)) := P.image lift
  have hops := FleetMatchingLift.h2_lift_pool_operations n C host D A used u P hlegal
  have hQcard : Q.card = P.card := hops.1
  have hQne : Q.Nonempty := hops.2.1.mpr hPne
  have hlegalOnly : ∀ f ∈ P, ∀ t, (f t).val ∈ A t.val.1 := by
    intro f hf t
    exact (hlegal f hf t).1

  have hrow (f : X ≃ Y) (v : Fin n) (k : Set.Icc 2 n) :
      FleetH2Construction.increment D A w tokHost label u (lift f) (Sum.inl (v, k)) =
        if u < v then
          (((Finset.univ : Finset X).filter
            fun t => label t.val = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ)
        else 0 := by
    by_cases huv : u < v
    · simpa only [FleetH2Construction.increment, if_pos huv, lift] using
        lifted_row_count tokHost label D A u v k f
    · simp only [FleetH2Construction.increment, if_neg huv]
  have hcolumn (f : X ≃ Y) (hf : f ∈ P) (v y : Fin n) :
      FleetH2Construction.increment D A w tokHost label u (lift f) (Sum.inr (v, y)) =
        if u < v ∧ y ∈ D v then
          (∑ t : X, if (f t).val = y then (w v (label t.val) : ℝ) else 0)
        else 0 := by
    by_cases hmask : u < v ∧ y ∈ D v
    · simpa only [FleetH2Construction.increment, if_pos hmask, lift] using
        lifted_column_sum tokHost label D A u y (fun k => (w v k : ℝ)) f
          (hlegalOnly f hf)
    · simp only [FleetH2Construction.increment, if_neg hmask]
  have htransport (test : (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)) :
      (∑ choice ∈ Q, FleetH2Construction.increment D A w tokHost label u choice test) =
        ∑ f ∈ P, FleetH2Construction.increment D A w tokHost label u (lift f) test :=
    hops.2.2.2 (fun choice =>
      FleetH2Construction.increment D A w tokHost label u choice test)

  refine ⟨Q, hQcard.trans hPcard, hQne, ?_, ?_, ?_⟩
  · intro choice hchoice
    have hc := hops.2.2.1 choice hchoice
    refine ⟨hc.1, hc.2.1, ?_, hc.2.2.2, ?_⟩
    · intro t y hty
      have ht : tokHost t = u := (hc.1 t).mp ⟨y, hty⟩
      have hy := hc.2.2.1 t y hty
      apply Finset.mem_inter.mpr
      exact ⟨by simpa only [ht] using hy.1, hy.2.1⟩
    · intro t t' y htu hlabel hty hold
      have hnot : y ∉ used (label t) := (hc.2.2.1 t y hty).2.2
      have hyused : y ∈ used (label t') := holdused t' y hold
      rw [← hlabel] at hyused
      exact hnot hyused
  · intro choice hchoice test
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hchoice
    cases test with
    | inl vk =>
      rcases vk with ⟨v, k⟩
      have hr := FleetH2LocalStatistics.row_pool_statistics
        n μ p W C host D A u v k P hsize hPcard hsparse hcap
      by_cases huv : u < v
      · simpa only [hrow f v k, if_pos huv, Finset.filter_congr_decidable] using hr.1 f hf
      · constructor
        · simp only [hrow f v k, if_neg huv, le_refl]
        · simpa only [hrow f v k, if_neg huv] using hW
    | inr vy =>
      rcases vy with ⟨v, y⟩
      have hc := FleetH2LocalStatistics.column_pool_statistics
        n μ p W C host D A u v y P hsize hPcard hsparse hlegalOnly hW hcap
      by_cases hmask : u < v ∧ y ∈ D v
      · simpa only [hcolumn f hf v y, if_pos hmask] using hc.1 f hf
      · constructor
        · simp only [hcolumn f hf v y, if_neg hmask, le_refl]
        · simpa only [hcolumn f hf v y, if_neg hmask] using hW
  · intro test
    rw [htransport test, hQcard]
    cases test with
    | inl vk =>
      rcases vk with ⟨v, k⟩
      have hr := FleetH2LocalStatistics.row_pool_statistics
        n μ p W C host D A u v k P hsize hPcard hsparse hcap
      have hsum :
          (∑ f ∈ P, FleetH2Construction.increment D A w tokHost label u
            (lift f) (Sum.inl (v, k))) =
          ∑ f ∈ P, (if u < v then
            (((Finset.univ : Finset X).filter
              fun t => label t.val = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ)
            else 0) := by
        apply Finset.sum_congr rfl
        intro f hf
        exact hrow f v k
      rw [hsum]
      by_cases huv : u < v
      · simpa only [if_pos huv, FleetH2Construction.allowance,
          Finset.filter_congr_decidable] using hr.2
      · simp only [if_neg huv, Finset.sum_const_zero,
          FleetH2Construction.allowance, mul_zero, le_refl]
    | inr vy =>
      rcases vy with ⟨v, y⟩
      have hc := FleetH2LocalStatistics.column_pool_statistics
        n μ p W C host D A u v y P hsize hPcard hsparse hlegalOnly hW hcap
      have hsum :
          (∑ f ∈ P, FleetH2Construction.increment D A w tokHost label u
            (lift f) (Sum.inr (v, y))) =
          ∑ f ∈ P, (if u < v ∧ y ∈ D v then
            (∑ t : X, if (f t).val = y then (w v (label t.val) : ℝ) else 0)
            else 0) := by
        apply Finset.sum_congr rfl
        intro f hf
        exact hcolumn f hf v y
      rw [hsum]
      by_cases hmask : u < v ∧ y ∈ D v
      · simpa only [if_pos hmask, FleetH2Construction.allowance,
          hmask.1, hmask.2, true_and] using hc.2
      · have hmask' : ¬ (u < v ∧ y ∈ D v ∧ y ∈ D u) := by
          intro h
          exact hmask ⟨h.1, h.2.1⟩
        simp only [if_neg hmask, Finset.sum_const_zero,
          FleetH2Construction.allowance, if_neg hmask', mul_zero, le_refl]

end FleetH2OptionalPool

end


/-!
End-to-end H2 construction on the original omitted-leaf domains.
This is a complete proof attempt, pending independent review and compilation.
The local pools are constructed from bounded partial histories; no completed
assignment or availability conclusion is assumed in either public theorem.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Classical

namespace FleetH2Completion

/-- The finite H2 conclusion with explicit numerical choices. All nine
combinatorial premises are the original premises on the actual leaf fibers. -/
theorem finite_h2 (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hμOne : μ ≤ 1)
    (hp : p ∈ Set.Ioo 0 (μ ^ 4 / 65536))
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hlog : 8 / μ ≤ Real.log (n : ℝ))
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (hsource :
      let w (u : Fin n) (k : Set.Icc 2 n) :=
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
      let m := p * (n : ℝ) / 2
      let near (x y : ℝ) := |x - y| ≤ p * y
      (∀ u, ∑ k, w u k = (D u).card) ∧
      (∀ u, near (D u).card m) ∧
      (∀ u k, (w u k : ℝ) ≤ (μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)) ∧
      (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
      (∀ u, ∀ y ∈ D u,
        near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
      (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
        near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)) ∧
      (∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ)) ∧
      (∀ k, (∑ u, (w u k : ℝ)) ≤ p * (n : ℝ) / μ) ∧
      (∀ k, ∀ y ∈ A k,
        (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ)) :
    ∃ g : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  classical
  let Token := Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}
  let History := Token → Option (Fin n)
  let tokHost : Token → Fin n := fun x => host x.1 x.2
  let label : Token → Set.Icc 2 n := fun x => x.1
  let w (u : Fin n) (k : Set.Icc 2 n) :=
    Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
  let admissible : Token → Fin n → Prop := fun x y => y ∈ D (tokHost x) ∩ A (label x)
  let W : ℝ := (μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)
  let Test := FleetH2Construction.Test n
  let L : History → Test → ℝ := FleetH2Construction.load D A w tokHost label
  let Cr : ℕ → Test → ℝ := FleetH2Construction.credit μ p D A w
  obtain ⟨hbalance, hD, hcap, hrow, hcolumn, hcodegree, hoverlap, hmass, hincoming⟩ := hsource
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hparameters := (FleetH2Parameters.parameter_choices μ hμ hμOne).2 p hp
  have hWbounds := FleetH2Parameters.increment_scale_bounds μ p (n : ℝ) hμ hp.1 hnR hlog
  have hW : 0 < W := hWbounds.1
  have hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) else 0) ≤
        (1 + p) * μ * (p * (n : ℝ) / 2) := by
    intro v y hy
    have hh := (abs_le.mp (hcolumn v y hy)).2
    change (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) else 0) -
      μ * (p * (n : ℝ) / 2) ≤ p * (μ * (p * (n : ℝ) / 2)) at hh
    nlinarith only [hh]
  have hcredit := FleetH2Construction.credit_allowance_bounds μ p D A w
    hμ hp.1 hnR hμOne hparameters.2.2.2 hoverlap hmass hincoming hdegree
  have hinit : FleetPotential.potential (univ : Finset Test) W
      (L (fun _ => none)) (Cr 0) = (Fintype.card Test : ℝ) :=
    (FleetH2Construction.initial_accounting μ p W D A w tokHost label).2.2
  let Good (t : ℕ) (old : History) : Prop :=
    FleetConcreteHistorySchedule.ValidHistory tokHost label admissible t old ∧
      FleetPotential.potential (univ : Finset Test) W (L old) (Cr t) ≤
        (Fintype.card Test : ℝ)
  let PoolGood (u : Fin n) (old : History) (Q : Finset History) : Prop :=
    Q.Nonempty ∧
    (∀ choice ∈ Q,
      (∀ x, (∃ y, choice x = some y) ↔ tokHost x = u) ∧
      (∀ x, tokHost x ≠ u → choice x = none) ∧
      (∀ x y, choice x = some y → admissible x y) ∧
      (∀ x x' y, choice x = some y → choice x' = some y → x = x') ∧
      (∀ x x' y, tokHost x = u → label x = label x' →
        choice x = some y → old x' = some y → False)) ∧
    (∀ choice ∈ Q, ∀ test : Test,
      0 ≤ FleetH2Construction.increment D A w tokHost label u choice test ∧
        FleetH2Construction.increment D A w tokHost label u choice test ≤ W) ∧
    (∀ test : Test,
      (∑ choice ∈ Q, FleetH2Construction.increment D A w tokHost label u choice test) ≤
        (Q.card : ℝ) * FleetH2Construction.allowance μ p D A w u test)
  have hexists : ∀ t (ht : t < n) (old : History), Good t old →
      ∃ Q : Finset History, PoolGood (⟨t, ht⟩ : Fin n) old Q := by
    intro t ht old hgood
    let u : Fin n := ⟨t, ht⟩
    let used : Set.Icc 2 n → Finset (Fin n) :=
      FleetH2Construction.usedAt tokHost label old u
    have holdused : ∀ x y, old x = some y → y ∈ used (label x) := by
      intro x y hxy
      have hbefore : tokHost x < u := (hgood.1.1 x).mp ⟨y, hxy⟩
      change y ∈ univ.filter (fun z => ∃ x', label x' = label x ∧
        (if tokHost x' < u then old x' else none) = some z)
      exact mem_filter.mpr ⟨mem_univ _, x, rfl, by simpa only [if_pos hbefore] using hxy⟩
    have hloads := FleetH2TestBudget.loads_below_deletion_budget n μ p hn hμ hp.1 hp.2
      (L old) (Cr t) (fun test => (hcredit.2 t test).2)
      (by simpa only [FleetPotential.potential, W] using hgood.2)
    have hrowLoss : ∀ k, ((D u ∩ A k ∩ used k).card : ℝ) ≤
        μ ^ 2 * (p * (n : ℝ) / 2) / 128 := by
      intro k
      exact (hloads (Sum.inl (u, k))).le
    have hcolLoss : ∀ y ∈ D u,
        (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used k then (w u k : ℝ) else 0) ≤
          μ ^ 2 * (p * (n : ℝ) / 2) / 128 := by
      intro y hy
      simpa only [L, FleetH2Construction.load, if_pos hy] using
        (hloads (Sum.inr (u, y))).le
    obtain ⟨Q, hQcard, hQne, hQchoices, hQcap, hQmean⟩ :=
      FleetH2OptionalPool.exists_optional_pool n μ p (μ ^ 2 * p / 4096)
        C host D A hμ hμOne hp.1 hparameters.2.1 hW.le hWbounds.2 hsize
        ⟨hbalance, hD, hcap, hrow, hcolumn, hcodegree⟩ u used old holdused hrowLoss hcolLoss
    exact ⟨Q, hQne, hQchoices, hQcap, hQmean⟩
  let pool : ℕ → History → Finset History := fun t old =>
    if ht : t < n then
      if hg : Good t old then Classical.choose (hexists t ht old hg) else ∅
    else ∅
  have hselected : ∀ t (ht : t < n) (old : History), Good t old →
      PoolGood (⟨t, ht⟩ : Fin n) old (pool t old) := by
    intro t ht old hg
    simpa only [pool, dif_pos ht, dif_pos hg] using
      (Classical.choose_spec (hexists t ht old hg))
  let allowance : ℕ → History → Test → ℝ := fun t _ test =>
    if ht : t < n then FleetH2Construction.allowance μ p D A w (⟨t, ht⟩ : Fin n) test
      else 0
  let increment : ℕ → History → History → Test → ℝ := fun t _ choice test =>
    if ht : t < n then
      FleetH2Construction.increment D A w tokHost label (⟨t, ht⟩ : Fin n) choice test
    else 0
  have hchoices : ∀ t (ht : t < n) (old : History),
      FleetConcreteHistorySchedule.ValidHistory tokHost label admissible t old →
      ∀ choice ∈ pool t old,
      (∀ x, tokHost x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y) ∧
      (∀ x y, tokHost x = (⟨t, ht⟩ : Fin n) → choice x = some y → admissible x y) ∧
      (∀ x x' y, tokHost x = (⟨t, ht⟩ : Fin n) → tokHost x' = (⟨t, ht⟩ : Fin n) →
        choice x = some y → choice x' = some y → x = x') ∧
      (∀ x x' y, tokHost x = (⟨t, ht⟩ : Fin n) → label x = label x' →
        choice x = some y → old x' = some y → False) := by
    intro t ht old hvalid choice hchoice
    have hg : Good t old := by
      by_contra hnot
      have hempty : pool t old = ∅ := by simp only [pool, dif_pos ht, dif_neg hnot]
      rw [hempty] at hchoice
      exact not_mem_empty choice hchoice
    obtain ⟨hcover, hoff, hlegal, hinj, hfresh⟩ := (hselected t ht old hg).2.1 choice hchoice
    exact ⟨fun x hx => (hcover x).mpr hx,
      fun x y _ hxy => hlegal x y hxy,
      fun x x' y _ _ hxy hx'y => hinj x x' y hxy hx'y,
      hfresh⟩
  obtain ⟨histories, dest, hzero, hvalid, hpotential, hsteps, hterminal,
      hlegal, hguest, hhost⟩ :=
    FleetConcreteHistorySchedule.exists_concrete_history_schedule
      tokHost label admissible (univ : Finset Test) W hW
      (fun _ old => L old) (fun t _ => Cr t) pool allowance increment
      (by
        intro t ht old hold hpotential
        have hg : Good t old := ⟨hold, hpotential.trans_eq hinit⟩
        have hs := hselected t ht old hg
        refine ⟨hs.1, ?_, ?_, ?_⟩
        · intro test htest
          simpa only [allowance, dif_pos ht] using hcredit.1 (⟨t, ht⟩ : Fin n) test
        · intro choice hchoice test htest
          simpa only [increment, dif_pos ht] using hs.2.2.1 choice hchoice test
        · intro test htest
          simpa only [increment, allowance, dif_pos ht] using hs.2.2.2 test)
      hchoices
      (by
        intro t ht old hold choice hchoice
        have hfresh := (hchoices t ht old hold choice hchoice).2.2.2
        constructor
        · intro test htest
          simpa only [L, increment, dif_pos ht] using
            (FleetH2Construction.load_accounting_step D A w tokHost label
              admissible t ht old choice hold hfresh test)
        · intro test htest
          simpa only [Cr, allowance, dif_pos ht] using
            (FleetH2Construction.credit_accounting_step μ p D A w t ht test))
  apply FleetLeafTokens.h2_output_of_legal_schedule n C host D A dest
  · intro u x y hxy
    apply Subtype.ext
    exact hhost x.val y.val (x.property.trans y.property.symm) hxy
  · intro k x
    exact hlegal ⟨k, x⟩
  · intro k x y hbefore hxy
    have htokens : (⟨k, x⟩ : Token) = ⟨k, y⟩ := hguest ⟨k, x⟩ ⟨k, y⟩ rfl hxy
    have heq : host k x = host k y := congrArg tokHost htokens
    exact (ne_of_lt hbefore) heq

/-- The original H2 quantifiers, including one q for μ, one d for p, and
one eventual threshold before all actual choices of C, host, D and A. -/
theorem h2_matching_exists :
    ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∃ q > (0 : ℝ), ∀ p ∈ Set.Ioo 0 q,
    ∃ d > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    let S := Set.Icc 2 n
    ∀ (C : (k : S) → Set (Fin k)) (host : (k : S) → {v : Fin k // v ∉ C k} → Fin n)
      (D : Fin n → Finset (Fin n)) (A : S → Finset (Fin n)),
      let w (u : Fin n) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
      (let m := p * n / 2
       let near (x y : ℝ) := |x - y| ≤ p * y
       (∀ u, ∑ k, w u k = (D u).card) ∧
       (∀ u, near (D u).card m) ∧
       (∀ u k, (w u k : ℝ) ≤ d * n / Real.log n) ∧
       (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
       (∀ u, ∀ y ∈ D u, near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
       (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
         near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)) ∧
       (∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * n) ∧
       (∀ k, (∑ u, (w u k : ℝ)) ≤ p * n / μ) ∧
       (∀ k, ∀ y ∈ A k,
         (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * n / μ)) →
      ∃ g : (k : S) → {v : Fin k // v ∉ C k} ↪ Fin n,
        (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
        ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  intro μ hμ hμOne
  have hparameters := FleetH2Parameters.parameter_choices μ hμ hμOne
  refine ⟨μ ^ 4 / 65536, hparameters.1, ?_⟩
  intro p hp
  refine ⟨μ ^ 2 * p / 4096, (hparameters.2 p hp).1, ?_⟩
  filter_upwards [FleetH2Parameters.eventually_size_and_log_bounds μ p hμ hp.1] with n hn
  dsimp only
  intro C host D A hsource
  exact finite_h2 n μ p hn.1 hμ hμOne hp
    (by nlinarith only [hn.2.1]) hn.2.2 C host D A hsource

end FleetH2Completion
end


/-! UNCOMPILED original-domain guard. Every increment/allowance and chosen-set
definition is expanded literally; the original Nat.card weights remain explicit. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2OptionalPoolGuard

theorem exists_optional_pool_guard (n : ℕ) (μ p d : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (hμ : 0 < μ) (hμOne : μ ≤ 1) (hp : 0 < p)
    (hpSmall : p ≤ μ / 4096)
    (hW : 0 ≤ d * (n : ℝ) / Real.log (n : ℝ))
    (hWsmall : d * (n : ℝ) / Real.log (n : ℝ) ≤
      μ ^ 3 * (p * (n : ℝ) / 2) / 16384)
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hsource :
      let w (u : Fin n) (k : Set.Icc 2 n) :=
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
      let m := p * (n : ℝ) / 2
      let near (x y : ℝ) := |x - y| ≤ p * y
      (∀ u, ∑ k, w u k = (D u).card) ∧
      (∀ u, near (D u).card m) ∧
      (∀ u k, (w u k : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ)) ∧
      (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
      (∀ u, ∀ y ∈ D u,
        near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
      (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
        near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)))
    (u : Fin n) (used : Set.Icc 2 n → Finset (Fin n))
    (old : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Option (Fin n))
    (holdused : ∀ x y, old x = some y → y ∈ used x.1)
    (hrowLoss : ∀ k, ((D u ∩ A k ∩ used k).card : ℝ) ≤
      μ ^ 2 * (p * (n : ℝ) / 2) / 128)
    (hcolLoss : ∀ y ∈ D u,
      (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used k then
        (Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u} : ℝ) else 0) ≤
      μ ^ 2 * (p * (n : ℝ) / 2) / 128) :
    let w (v : Fin n) (k : Set.Icc 2 n) :=
      Nat.card {x : {z : Fin k // z ∉ C k} // host k x = v}
    let tokHost : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n :=
      fun t => host t.1 t.2
    let label : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Set.Icc 2 n :=
      fun t => t.1
    ∃ Q : Finset ((Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Option (Fin n)),
      Q.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ ∧ Q.Nonempty ∧
      (∀ choice ∈ Q,
        (∀ t, (∃ y, choice t = some y) ↔ tokHost t = u) ∧
        (∀ t, tokHost t ≠ u → choice t = none) ∧
        (∀ t y, choice t = some y → y ∈ D (tokHost t) ∩ A (label t)) ∧
        (∀ t t' y, choice t = some y → choice t' = some y → t = t') ∧
        (∀ t t' y, tokHost t = u → label t = label t' →
          choice t = some y → old t' = some y → False)) ∧
      (∀ choice ∈ Q, ∀ test : (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n),
        0 ≤ (match test with
          | Sum.inl (v, k) => if u < v then
              ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x,
                label x = k ∧ tokHost x = u ∧ choice x = some y)).card : ℝ)
            else 0
          | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧
                y ∈ (Finset.univ.filter fun z => ∃ x,
                  label x = k ∧ tokHost x = u ∧ choice x = some z)
                then (w v k : ℝ) else 0
            else 0) ∧
        (match test with
          | Sum.inl (v, k) => if u < v then
              ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x,
                label x = k ∧ tokHost x = u ∧ choice x = some y)).card : ℝ)
            else 0
          | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧
                y ∈ (Finset.univ.filter fun z => ∃ x,
                  label x = k ∧ tokHost x = u ∧ choice x = some z)
                then (w v k : ℝ) else 0
            else 0) ≤
          d * (n : ℝ) / Real.log (n : ℝ)) ∧
      ∀ test : (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n),
        (∑ choice ∈ Q, (match test with
          | Sum.inl (v, k) => if u < v then
              ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x,
                label x = k ∧ tokHost x = u ∧ choice x = some y)).card : ℝ)
            else 0
          | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧
                y ∈ (Finset.univ.filter fun z => ∃ x,
                  label x = k ∧ tokHost x = u ∧ choice x = some z)
                then (w v k : ℝ) else 0
            else 0)) ≤
          (Q.card : ℝ) * (match test with
            | Sum.inl (v, k) => if u < v then
                (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * ((D u ∩ D v).card : ℝ)
              else 0
            | Sum.inr (v, y) => if u < v ∧ y ∈ D v ∧ y ∈ D u then
                (4 / (μ * p * (n : ℝ))) *
                  (∑ k : Set.Icc 2 n,
                    if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
              else 0) := by
  have h := _root_.FleetH2OptionalPool.exists_optional_pool
    n μ p d C host D A hμ hμOne hp hpSmall hW hWsmall hsize hsource
    u used old holdused hrowLoss hcolLoss
  simpa only [FleetH2Construction.increment, FleetH2Construction.chosenAt,
    FleetH2Construction.allowance, Finset.filter_congr_decidable] using h

end FleetH2OptionalPoolGuard


end


noncomputable section
open Filter Finset
open scoped BigOperators Classical

namespace FleetH2CompletionGuard

theorem finite_h2_guard (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hμOne : μ ≤ 1)
    (hp : p ∈ Set.Ioo 0 (μ ^ 4 / 65536))
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hlog : 8 / μ ≤ Real.log (n : ℝ))
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (hsource :
      let w (u : Fin n) (k : Set.Icc 2 n) :=
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
      let m := p * (n : ℝ) / 2
      let near (x y : ℝ) := |x - y| ≤ p * y
      (∀ u, ∑ k, w u k = (D u).card) ∧
      (∀ u, near (D u).card m) ∧
      (∀ u k, (w u k : ℝ) ≤ (μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)) ∧
      (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
      (∀ u, ∀ y ∈ D u,
        near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
      (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
        near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)) ∧
      (∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ)) ∧
      (∀ k, (∑ u, (w u k : ℝ)) ≤ p * (n : ℝ) / μ) ∧
      (∀ k, ∀ y ∈ A k,
        (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ)) :
    ∃ g : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  exact _root_.FleetH2Completion.finite_h2 n μ p hn hμ hμOne hp hsize hlog C host D A hsource

theorem original_h2_guard :
∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∃ q > (0 : ℝ), ∀ p ∈ Set.Ioo 0 q,
  ∃ d > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  let S := Set.Icc 2 n
  ∀ (C : (k : S) → Set (Fin k)) (host : (k : S) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : S → Finset (Fin n)),
    let w (u : Fin n) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
    (let m := p * n / 2
     let near (x y : ℝ) := |x - y| ≤ p * y
     (∀ u, ∑ k, w u k = (D u).card) ∧
     (∀ u, near (D u).card m) ∧
     (∀ u k, (w u k : ℝ) ≤ d * n / Real.log n) ∧
     (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
     (∀ u, ∀ y ∈ D u, near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
     (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
       near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)) ∧
     (∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * n) ∧
     (∀ k, (∑ u, (w u k : ℝ)) ≤ p * n / μ) ∧
     (∀ k, ∀ y ∈ A k, (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * n / μ)) →
    ∃ g : (k : S) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  exact _root_.FleetH2Completion.h2_matching_exists

end FleetH2CompletionGuard
end


#print axioms _root_.FleetH2OptionalPool.exists_optional_pool
#print axioms _root_.FleetH2OptionalPoolGuard.exists_optional_pool_guard
#print axioms _root_.FleetH2Completion.finite_h2
#print axioms _root_.FleetH2CompletionGuard.finite_h2_guard
#print axioms _root_.FleetH2Completion.h2_matching_exists
#print axioms _root_.FleetH2CompletionGuard.original_h2_guard
