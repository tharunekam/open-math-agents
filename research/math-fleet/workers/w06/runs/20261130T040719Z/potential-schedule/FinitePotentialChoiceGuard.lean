/-!
UNCOMPILED named exact-statement guards. Append these bytes after
FinitePotentialChoice.lean in the future isolated compiler input.
The explicit exponential conclusion also guards the `potential` definition.
-/

namespace FleetPotentialGuard

theorem sum_exp_centered_le_card_guard {ι : Type*}
    (P : Finset ι) (W : ℝ) (hW : 0 < W)
    (allowance : ℝ) (hallowance : 0 ≤ allowance)
    (increment : ι → ℝ)
    (hincrement : ∀ p ∈ P, 0 ≤ increment p ∧ increment p ≤ W)
    (hmean : (∑ p ∈ P, increment p) ≤ (P.card : ℝ) * allowance) :
    (∑ p ∈ P, Real.exp ((increment p - 2 * allowance) / W)) ≤
      (P.card : ℝ) := by
  exact _root_.FleetPotential.sum_exp_centered_le_card
    P W hW allowance hallowance increment hincrement hmean

theorem sum_potential_updates_le_guard {ι τ : Type*}
    (P : Finset ι) (T : Finset τ) (W : ℝ) (hW : 0 < W)
    (load credit allowance : τ → ℝ) (increment : ι → τ → ℝ)
    (hallowance : ∀ t ∈ T, 0 ≤ allowance t)
    (hincrement : ∀ p ∈ P, ∀ t ∈ T,
      0 ≤ increment p t ∧ increment p t ≤ W)
    (hmean : ∀ t ∈ T,
      (∑ p ∈ P, increment p t) ≤ (P.card : ℝ) * allowance t) :
    (∑ p ∈ P,
      _root_.FleetPotential.potential T W (fun t => load t + increment p t)
        (fun t => credit t + allowance t)) ≤
      (P.card : ℝ) * _root_.FleetPotential.potential T W load credit := by
  exact _root_.FleetPotential.sum_potential_updates_le
    P T W hW load credit allowance increment hallowance hincrement hmean

theorem exists_nonincreasing_choice_guard {ι τ : Type*}
    (P : Finset ι) (T : Finset τ) (hP : P.Nonempty)
    (W : ℝ) (hW : 0 < W)
    (load credit allowance : τ → ℝ) (increment : ι → τ → ℝ)
    (hallowance : ∀ t ∈ T, 0 ≤ allowance t)
    (hincrement : ∀ p ∈ P, ∀ t ∈ T,
      0 ≤ increment p t ∧ increment p t ≤ W)
    (hmean : ∀ t ∈ T,
      (∑ p ∈ P, increment p t) ≤ (P.card : ℝ) * allowance t) :
    ∃ p ∈ P,
      (∑ t ∈ T,
        Real.exp ((load t + increment p t - 2 * (credit t + allowance t)) / W)) ≤
      ∑ t ∈ T, Real.exp ((load t - 2 * credit t) / W) := by
  exact _root_.FleetPotential.exists_nonincreasing_choice
    P T hP W hW load credit allowance increment hallowance hincrement hmean

end FleetPotentialGuard

#print axioms FleetPotential.sum_exp_centered_le_card
#print axioms FleetPotentialGuard.sum_exp_centered_le_card_guard
#print axioms FleetPotential.sum_potential_updates_le
#print axioms FleetPotentialGuard.sum_potential_updates_le_guard
#print axioms FleetPotential.exists_nonincreasing_choice
#print axioms FleetPotentialGuard.exists_nonincreasing_choice_guard
