import Mathlib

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
