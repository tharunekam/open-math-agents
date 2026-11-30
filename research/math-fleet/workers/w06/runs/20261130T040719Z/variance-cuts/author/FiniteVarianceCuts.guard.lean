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

#print axioms FleetVarianceCuts.sum_ge_center_sub_error
#print axioms FleetVarianceCutsGuard.sum_ge_center_sub_error_guard
#print axioms FleetVarianceCuts.lower_sum_after_deletions
#print axioms FleetVarianceCutsGuard.lower_sum_after_deletions_guard
#print axioms FleetVarianceCuts.moment_bound_le_cut_budget
#print axioms FleetVarianceCutsGuard.moment_bound_le_cut_budget_guard
#print axioms FleetVarianceCuts.large_cut_lower_bound
#print axioms FleetVarianceCutsGuard.large_cut_lower_bound_guard
#print axioms FleetVarianceCuts.large_cut_after_bounded_deletion
#print axioms FleetVarianceCutsGuard.large_cut_after_bounded_deletion_guard
