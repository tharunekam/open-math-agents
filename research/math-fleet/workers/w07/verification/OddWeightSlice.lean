import CyclotomicBridge

/-!
# The literal odd-weight divisor slice of the target

The arithmetic partition and weight congruences are proved here for actual
natural-number divisors, rather than passed as hypotheses.

Status at authoring: pending native Lean verification.
-/

open scoped BigOperators

namespace OMA.Research.A086811

def evenWeightDivisors (M : ℕ) : Finset ℕ :=
  M.divisors.filter (fun d => (M / d) % 2 = 0)

def oddWeightDivisors (M : ℕ) : Finset ℕ :=
  M.divisors.filter (fun d => (M / d) % 2 = 1)

theorem weight_divisor_slices_cover (M : ℕ) :
    M.divisors = evenWeightDivisors M ∪ oddWeightDivisors M := by
  apply Finset.ext
  intro d
  simp only [evenWeightDivisors, oddWeightDivisors, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hd
    have hmod : (M / d) % 2 = 0 ∨ (M / d) % 2 = 1 := by omega
    rcases hmod with h | h
    · exact Or.inl ⟨hd, h⟩
    · exact Or.inr ⟨hd, h⟩
  · rintro (h | h) <;> exact h.1

theorem weight_divisor_slices_disjoint (M : ℕ) :
    Disjoint (evenWeightDivisors M) (oddWeightDivisors M) := by
  apply Finset.disjoint_left.mpr
  intro d he ho
  have he0 : (M / d) % 2 = 0 := (Finset.mem_filter.mp he).2
  have ho1 : (M / d) % 2 = 1 := (Finset.mem_filter.mp ho).2
  omega

theorem even_weight_two_dvd (M d : ℕ) (hd : d ∈ evenWeightDivisors M) :
    (2 : ℤ) ∣ ((M / d : ℕ) : ℤ) := by
  have hmod : (M / d) % 2 = 0 := (Finset.mem_filter.mp hd).2
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  refine ⟨(k : ℤ), ?_⟩
  exact_mod_cast hk

theorem odd_weight_sub_one_two_dvd (M d : ℕ) (hd : d ∈ oddWeightDivisors M) :
    (2 : ℤ) ∣ ((M / d : ℕ) : ℤ) - 1 := by
  have hmod : (M / d) % 2 = 1 := (Finset.mem_filter.mp hd).2
  have hdecomp := Nat.mod_add_div (M / d) 2
  rw [hmod] at hdecomp
  have hZ : (1 : ℤ) + 2 * (((M / d) / 2 : ℕ) : ℤ) = ((M / d : ℕ) : ℤ) := by
    exact_mod_cast hdecomp
  refine ⟨(((M / d) / 2 : ℕ) : ℤ), ?_⟩
  omega

/-- No caller-supplied divisor partition or weight congruence remains. -/
theorem two_dvd_weightedNumerator_of_odd_slice (M : ℕ) (c : ℕ → ℤ)
    (h : (2 : ℤ) ∣ ∑ d ∈ oddWeightDivisors M, c d) :
    (2 : ℤ) ∣ weightedNumerator M c := by
  unfold weightedNumerator
  exact two_dvd_weighted_sum_of_odd_slice M.divisors
    (evenWeightDivisors M) (oddWeightDivisors M)
    (fun d => ((M / d : ℕ) : ℤ)) c
    (weight_divisor_slices_cover M) (weight_divisor_slices_disjoint M)
    (fun d hd => even_weight_two_dvd M d hd)
    (fun d hd => odd_weight_sub_one_two_dvd M d hd) h

noncomputable section

def cyclotomicOddWeightSum (n q : ℕ) : ℤ :=
  ∑ d ∈ oddWeightDivisors (n * primorial n), cyclotomicPair n q d

/-- Exact-formula integrality is reduced to the unweighted coefficient sum on
the actual odd-weight divisor slice. Proving this last parity for every allowed
`n,q` still requires the partition expansion and the arithmetic involution. -/
theorem scaledCyclotomic_is_int_of_odd_slice (n q : ℕ)
    (h : (2 : ℤ) ∣ cyclotomicOddWeightSum n q) :
    ∃ z : ℤ, scaledCyclotomic n q = (z : ℚ) := by
  apply scaledCyclotomic_is_int_of_even_numerator n q
  exact two_dvd_weightedNumerator_of_odd_slice
    (n * primorial n) (cyclotomicPair n q) h

end

end OMA.Research.A086811
