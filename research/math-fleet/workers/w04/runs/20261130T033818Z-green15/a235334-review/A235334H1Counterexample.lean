import OMAReductions.R_oeis_a235334_R1

namespace A235334Review

theorem refute_reduction_H1 : ¬ OMA.R_oeis_a235334_R1.H1 := by
  intro h
  have hall : ∀ a b : ℕ, 0 < a → 0 < b → a * b = 3 → IsSquare (a + b) := by
    intro a b ha hb hab
    have ha3 : a ≤ 3 := by nlinarith [Nat.mul_le_mul_left a (show 1 ≤ b by omega)]
    have hb3 : b ≤ 3 := by nlinarith [Nat.mul_le_mul_right b (show 1 ≤ a by omega)]
    refine ⟨2, ?_⟩
    interval_cases a <;> interval_cases b <;> norm_num at *
  have h1 := h 1 (by decide) (by simpa using hall)
  norm_num at h1

end A235334Review
