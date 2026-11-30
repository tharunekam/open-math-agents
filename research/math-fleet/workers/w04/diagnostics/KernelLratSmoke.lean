import Std.Tactic.BVDecide.LRAT.Checker
import Mathlib

namespace Green14LratProbe

private def cnf : Std.Sat.CNF Nat := ⟨#[[(0, true)], [(0, false)]]⟩

private def certificate : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  #[.addEmpty 3 #[1, 2]]

theorem contradictoryUnits : cnf.Unsat := by
  apply Std.Tactic.BVDecide.LRAT.check_sound certificate cnf
  decide +kernel

#print axioms contradictoryUnits

end Green14LratProbe
