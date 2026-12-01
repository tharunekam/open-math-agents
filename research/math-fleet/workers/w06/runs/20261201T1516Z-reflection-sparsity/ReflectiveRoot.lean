import OMAReductions.R_oeis_a373611_R1

namespace OMA.W06Research.A373611

open OMA.S_oeis_a373611

/-- The exact natural polygonal definition, transported to integers. -/
theorem twice_polygonal_int (k : ℕ) :
    2 * (polygonal k : ℤ) = (k : ℤ) * (7 * (k : ℤ) - 5) := by
  by_cases hk : k = 0
  · subst k
    norm_num [polygonal]
  · have hs : 5 ≤ 7 * k := by omega
    have hp : (k * (7 * k - 5)) % 2 = 0 := by
      rw [Nat.mul_mod]
      rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h
      · simp [h]
      · have hz : (7 * k - 5) % 2 = 0 := by omega
        simp [hz]
    have ht : 2 * polygonal k = k * (7 * k - 5) := by
      unfold polygonal
      omega
    have hc := congrArg (fun z : ℕ => (z : ℤ)) ht
    push_cast [Nat.cast_sub hs] at hc
    exact hc

/-- Reflection preserves the polygonal value modulo m, including index zero. -/
theorem polygonal_reflection_dvd (k l m : ℕ) (j : ℤ)
    (h : 7 * ((k : ℤ) + (l : ℤ)) - 5 = 2 * (m : ℤ) * j) :
    (m : ℤ) ∣ (polygonal k : ℤ) - (polygonal l : ℤ) := by
  refine ⟨j * ((k : ℤ) - (l : ℤ)), ?_⟩
  have hprod :
      2 * ((polygonal k : ℤ) - (polygonal l : ℤ)) =
        2 * ((m : ℤ) * (j * ((k : ℤ) - (l : ℤ)))) := by
    calc
      _ = (k : ℤ) * (7 * (k : ℤ) - 5) -
          (l : ℤ) * (7 * (l : ℤ) - 5) := by
        rw [mul_sub, twice_polygonal_int k, twice_polygonal_int l]
      _ = ((k : ℤ) - (l : ℤ)) * (7 * ((k : ℤ) + (l : ℤ)) - 5) := by ring
      _ = _ := by rw [h]; ring
  omega

/-- Reflect a residue in the interval of length 2m. -/
theorem reflection_pair (k m s : ℕ) (hk : k < 2 * m) (hs : s < 2 * m) :
    ∃ l : ℕ, l < 2 * m ∧ (k + l = s ∨ k + l = s + 2 * m) := by
  by_cases h : k ≤ s
  · exact ⟨s - k, by omega, Or.inl (by omega)⟩
  · exact ⟨s + 2 * m - k, by omega, Or.inr (by omega)⟩

/-- A smaller representative with the same polygonal value modulo m.
    The application chooses j in {1,2,4} when m is a nonzero square modulo 7. -/
theorem small_reflected_root (k m s j : ℕ)
    (hk : k < 2 * m) (hs : s < 2 * m) (hj : j ≤ 4)
    (he : 7 * s = 5 + 2 * m * j) :
    ∃ l : ℕ, l < 2 * m ∧ 14 * l ≤ 22 * m + 5 ∧
      (m : ℤ) ∣ (polygonal l : ℤ) - (polygonal k : ℤ) := by
  obtain ⟨l, hl, hkl⟩ := reflection_pair k m s hk hs
  have hmul : 2 * m * j ≤ 2 * m * 4 := Nat.mul_le_mul_left (2 * m) hj
  have hmin : 14 * min k l ≤ 22 * m + 5 := by
    have h1 : min k l ≤ k := min_le_left _ _
    have h2 : min k l ≤ l := min_le_right _ _
    rcases hkl with h | h <;> omega
  have heZ : (7 : ℤ) * (s : ℤ) = 5 + 2 * (m : ℤ) * (j : ℤ) := by
    exact_mod_cast he
  have hsum : ∃ w : ℤ, 7 * ((l : ℤ) + (k : ℤ)) - 5 = 2 * (m : ℤ) * w := by
    rcases hkl with h | h
    · refine ⟨(j : ℤ), ?_⟩
      have hz : (k : ℤ) + (l : ℤ) = (s : ℤ) := by exact_mod_cast h
      rw [add_comm (l : ℤ) (k : ℤ), hz, heZ]
      ring
    · refine ⟨(j : ℤ) + 7, ?_⟩
      have hz : (k : ℤ) + (l : ℤ) = (s : ℤ) + 2 * (m : ℤ) := by exact_mod_cast h
      rw [add_comm (l : ℤ) (k : ℤ), hz]
      calc
        _ = 7 * (s : ℤ) - 5 + 14 * (m : ℤ) := by ring
        _ = _ := by rw [heZ]; ring
  obtain ⟨w, hw⟩ := hsum
  have hd := polygonal_reflection_dvd l k m w hw
  by_cases h : k ≤ l
  · rw [min_eq_left h] at hmin
    exact ⟨k, hk, hmin, by simp⟩
  · rw [min_eq_right (by omega : l ≤ k)] at hmin
    exact ⟨l, hl, hmin, hd⟩

end OMA.W06Research.A373611
