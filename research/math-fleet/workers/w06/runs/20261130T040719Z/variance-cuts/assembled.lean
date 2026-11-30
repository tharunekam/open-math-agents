import Mathlib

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
Author-prepared named original-statement guards. These explicit types need
independent review; no compiler or independent verdict is claimed here.
-/

open scoped BigOperators

namespace FleetVarianceCutsGuard

theorem sum_ge_center_sub_error_guard {Y : Type*}
    (T B : Finset Y) (hBT : B ⊆ T) (f : Y → ℝ)
    (center error : ℝ) (herror : 0 ≤ error)
    (hvariance : (∑ y ∈ T, (f y - center) ^ 2) ≤
      error ^ 2 * (B.card : ℝ)) :
    (center - error) * (B.card : ℝ) ≤ ∑ y ∈ B, f y :=
  _root_.FleetVarianceCuts.sum_ge_center_sub_error
    T B hBT f center error herror hvariance

theorem lower_sum_after_deletions_guard {Y : Type*}
    (B : Finset Y) (before after : Y → ℝ) (density deletion : ℝ)
    (hbefore : density * (B.card : ℝ) ≤ ∑ y ∈ B, before y)
    (hdeletion : ∀ y ∈ B, before y - deletion ≤ after y) :
    (density - deletion) * (B.card : ℝ) ≤ ∑ y ∈ B, after y :=
  _root_.FleetVarianceCuts.lower_sum_after_deletions
    B before after density deletion hbefore hdeletion

theorem moment_bound_le_cut_budget_guard
    (μ p m W s t : ℝ) (hμ : 0 ≤ μ) (hp : 0 ≤ p)
    (hm : 0 ≤ m) (hW : 0 ≤ W)
    (hpSmall : p ≤ μ / 4096) (hpOne : p ≤ 1)
    (hWsmall : W ≤ μ ^ 3 * m / 16384)
    (hs : μ * m / 8 ≤ s) (ht : μ * m / 8 ≤ t) :
    4 * p * μ ^ 2 * m * s ^ 2 + (1 + p) * μ * m * W * s ≤
      (μ * s / 8) ^ 2 * t :=
  _root_.FleetVarianceCuts.moment_bound_le_cut_budget
    μ p m W s t hμ hp hm hW hpSmall hpOne hWsmall hs ht

theorem large_cut_lower_bound_guard {Y : Type*}
    (T B : Finset Y) (hBT : B ⊆ T) (before : Y → ℝ)
    (μ p m W s : ℝ) (hμ : 0 ≤ μ) (hp : 0 ≤ p)
    (hm : 0 ≤ m) (hW : 0 ≤ W)
    (hpSmall : p ≤ μ / 4096) (hpOne : p ≤ 1)
    (hWsmall : W ≤ μ ^ 3 * m / 16384)
    (hs : μ * m / 8 ≤ s) (hB : μ * m / 8 ≤ (B.card : ℝ))
    (hvariance : (∑ y ∈ T, (before y - μ * s) ^ 2) ≤
      4 * p * μ ^ 2 * m * s ^ 2 + (1 + p) * μ * m * W * s) :
    (7 * μ / 8) * s * (B.card : ℝ) ≤ ∑ y ∈ B, before y :=
  _root_.FleetVarianceCuts.large_cut_lower_bound
    T B hBT before μ p m W s hμ hp hm hW hpSmall hpOne hWsmall hs hB hvariance

theorem large_cut_after_bounded_deletion_guard {Y : Type*}
    (T B : Finset Y) (hBT : B ⊆ T) (before after : Y → ℝ)
    (μ p m W s : ℝ) (hμ : 0 ≤ μ) (hp : 0 ≤ p)
    (hm : 0 ≤ m) (hW : 0 ≤ W)
    (hpSmall : p ≤ μ / 4096) (hpOne : p ≤ 1)
    (hWsmall : W ≤ μ ^ 3 * m / 16384)
    (hs : μ * m / 8 ≤ s) (hB : μ * m / 8 ≤ (B.card : ℝ))
    (hvariance : (∑ y ∈ T, (before y - μ * s) ^ 2) ≤
      4 * p * μ ^ 2 * m * s ^ 2 + (1 + p) * μ * m * W * s)
    (hdeletion : ∀ y ∈ B, before y - μ ^ 2 * m / 128 ≤ after y) :
    (13 * μ / 16) * s * (B.card : ℝ) ≤ ∑ y ∈ B, after y :=
  _root_.FleetVarianceCuts.large_cut_after_bounded_deletion
    T B hBT before after μ p m W s hμ hp hm hW hpSmall hpOne hWsmall hs hB hvariance hdeletion

end FleetVarianceCutsGuard



#print axioms _root_.FleetVarianceCuts.sum_ge_center_sub_error
#print axioms _root_.FleetVarianceCutsGuard.sum_ge_center_sub_error_guard
#print axioms _root_.FleetVarianceCuts.lower_sum_after_deletions
#print axioms _root_.FleetVarianceCutsGuard.lower_sum_after_deletions_guard
#print axioms _root_.FleetVarianceCuts.moment_bound_le_cut_budget
#print axioms _root_.FleetVarianceCutsGuard.moment_bound_le_cut_budget_guard
#print axioms _root_.FleetVarianceCuts.large_cut_lower_bound
#print axioms _root_.FleetVarianceCutsGuard.large_cut_lower_bound_guard
#print axioms _root_.FleetVarianceCuts.large_cut_after_bounded_deletion
#print axioms _root_.FleetVarianceCutsGuard.large_cut_after_bounded_deletion_guard
