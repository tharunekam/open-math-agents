import Mathlib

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

section ExactStatementGuard

theorem FleetPotentialScheduleGuard.load_le_of_potential_bound_guard
    {Test : Type*} (tests : Finset Test) (test : Test) (htest : test ∈ tests)
    (W C : ℝ) (hW : 0 < W) (hC : 0 < C)
    (load credit : Test → ℝ)
    (hpotential :
      (∑ t ∈ tests, Real.exp ((load t - 2 * credit t) / W)) ≤ C) :
    load test ≤ 2 * credit test + W * Real.log C :=
  _root_.FleetPotentialSchedule.load_le_of_potential_bound
    tests test htest W C hW hC load credit hpotential

end ExactStatementGuard

#print axioms FleetPotentialSchedule.load_le_of_potential_bound
#print axioms FleetPotentialScheduleGuard.load_le_of_potential_bound_guard
