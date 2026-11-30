import ParityPairing

/-!
# Exact rational normalization and the odd-weight slice

These lemmas implement the denominator-clearing and parity-reduction steps in
the A086811 formula. The coefficient function is arbitrary and integer-valued;
connecting it with the rational cyclotomic coefficients is a separate obligation.

Status at authoring: not yet run through Lean.
-/

open scoped BigOperators

namespace OMA.Research.A086811

/-- The rational shape of the exact target, with an integer coefficient function. -/
def weightedAverage (M : ℕ) (c : ℕ → ℤ) : ℚ :=
  (M : ℚ) * ∑ d ∈ M.divisors, (c d : ℚ) / (2 * (d : ℚ))

/-- Twice the average is represented by this integer weighted numerator. -/
def weightedNumerator (M : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) * c d

/-- Exact normalization, including the empty divisor sum at `M = 0`.
No truncating rational-to-integer conversion is used. -/
theorem two_mul_weightedAverage (M : ℕ) (c : ℕ → ℤ) :
    2 * weightedAverage M c = (weightedNumerator M c : ℚ) := by
  unfold weightedAverage weightedNumerator
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ M := (Nat.mem_divisors.mp hd).1
  have hM : M ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : d ≠ 0 := by
    intro hz
    have hM0 : M = 0 := by simpa [hz] using hdvd
    exact hM hM0
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hquot : ((M / d : ℕ) : ℚ) * (d : ℚ) = (M : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdvd)
  rw [← hquot]
  field_simp [hdQ] <;> ring

theorem twice_weightedAverage_is_int (M : ℕ) (c : ℕ → ℤ) :
    ∃ z : ℤ, 2 * weightedAverage M c = (z : ℚ) := by
  exact ⟨weightedNumerator M c, two_mul_weightedAverage M c⟩

theorem weightedAverage_is_int_of_even_numerator (M : ℕ) (c : ℕ → ℤ)
    (h : (2 : ℤ) ∣ weightedNumerator M c) :
    ∃ z : ℤ, weightedAverage M c = (z : ℚ) := by
  exact exists_int_of_two_mul_eq_even (two_mul_weightedAverage M c) h

/-- On a set of indices with odd integer weights, replacing each weight by one
preserves the parity of the sum. The oddness hypothesis is written as `2 | w-1`. -/
theorem two_dvd_weighted_sum_of_odd_weights {α : Type*}
    (s : Finset α) (w c : α → ℤ)
    (hodd : ∀ a ∈ s, (2 : ℤ) ∣ w a - 1)
    (hc : (2 : ℤ) ∣ ∑ a ∈ s, c a) :
    (2 : ℤ) ∣ ∑ a ∈ s, w a * c a := by
  have hdiff : (2 : ℤ) ∣ ∑ a ∈ s, (w a - 1) * c a := by
    apply two_dvd_finset_sum
    intro a ha
    obtain ⟨k, hk⟩ := hodd a ha
    refine ⟨k * c a, ?_⟩
    rw [hk]
    ring
  have hsum : (∑ a ∈ s, w a * c a) =
      (∑ a ∈ s, (w a - 1) * c a) + ∑ a ∈ s, c a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hsum]
  exact dvd_add hdiff hc

/-- Reduces the full weighted sum to the unweighted odd-weight slice. -/
theorem two_dvd_weighted_sum_of_odd_slice {α : Type*} [DecidableEq α]
    (s evenPart oddPart : Finset α) (w c : α → ℤ)
    (hcover : s = evenPart ∪ oddPart) (hdisjoint : Disjoint evenPart oddPart)
    (heven : ∀ a ∈ evenPart, (2 : ℤ) ∣ w a)
    (hodd : ∀ a ∈ oddPart, (2 : ℤ) ∣ w a - 1)
    (hc : (2 : ℤ) ∣ ∑ a ∈ oddPart, c a) :
    (2 : ℤ) ∣ ∑ a ∈ s, w a * c a := by
  have hleft : (2 : ℤ) ∣ ∑ a ∈ evenPart, w a * c a := by
    apply two_dvd_finset_sum
    intro a ha
    obtain ⟨k, hk⟩ := heven a ha
    refine ⟨k * c a, ?_⟩
    rw [hk]
    ring
  rw [hcover, Finset.sum_union hdisjoint]
  exact dvd_add hleft (two_dvd_weighted_sum_of_odd_weights oddPart w c hodd hc)

end OMA.Research.A086811
