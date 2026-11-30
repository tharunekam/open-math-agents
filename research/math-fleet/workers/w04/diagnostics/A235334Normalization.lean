import OMAStatements.S_oeis_a235334

namespace A235334Review

/-- Two positive complementary pairs determine the quartic parameter. -/
theorem normalize (n : ℕ) (hn : 3 < n)
    (hall : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) :
    ∃ u : ℕ, 2 ≤ u ∧ n + 1 = 4 * u ^ 4 ∧ n = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) := by
  obtain ⟨s, hs⟩ := hall 1 n (by norm_num) (by omega) (one_mul n)
  have hs3 : 3 ≤ s := by nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hnt : n = t * (t + 2) := by nlinarith
  obtain ⟨r, hr⟩ := hall t (t + 2) (by omega) (by omega) hnt.symm
  have hre : Even (r * r) := ⟨t + 1, by omega⟩
  obtain ⟨u, rfl⟩ : Even r := (Nat.even_mul.mp hre).elim id id
  have hu : t + 1 = 2 * u ^ 2 := by nlinarith
  have hu2 : 2 ≤ u := by
    by_contra! h
    have hz : u = 0 ∨ u = 1 := by omega
    rcases hz with h0 | h1 <;> subst u <;> norm_num at hu <;> omega
  refine ⟨u, hu2, ?_, ?_⟩
  · calc
      n + 1 = 1 + n := Nat.add_comm _ _
      _ = (t + 1) * (t + 1) := hs
      _ = 4 * u ^ 4 := by rw [hu]; ring
  · symm
    rw [hnt]
    congr 1 <;> omega

end A235334Review

#check (_root_.A235334Review.normalize :
  ∀ n : ℕ, 3 < n →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) →
    ∃ u : ℕ, 2 ≤ u ∧ n + 1 = 4 * u ^ 4 ∧ n = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1))
#print axioms A235334Review.normalize
