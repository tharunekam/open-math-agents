import OMAReductions.R_oeis_a235334_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace A235334Review

/-- The registered reduction includes u = 1, whose smaller factor is 1. -/
theorem refute_reduction_H1 : ¬ _root_.OMA.R_oeis_a235334_R1.H1 := by
  intro h
  have hall : ∀ a b : ℕ, 0 < a → 0 < b → a * b = 3 → IsSquare (a + b) := by
    intro a b ha hb hab
    have ha3 : a ≤ 3 := calc
      a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * b := Nat.mul_le_mul_left a hb
      _ = 3 := hab
    have hb3 : b ≤ 3 := calc
      b = 1 * b := (Nat.one_mul b).symm
      _ ≤ a * b := Nat.mul_le_mul_right b ha
      _ = 3 := hab
    refine ⟨2, ?_⟩
    interval_cases a <;> interval_cases b <;> norm_num at *
  have hprime : Nat.Prime 1 := h 1 (by decide) hall
  exact (by decide : ¬ Nat.Prime 1) hprime

end A235334Review

#check (_root_.A235334Review.refute_reduction_H1 : ¬ _root_.OMA.R_oeis_a235334_R1.H1)
#print axioms A235334Review.refute_reduction_H1
