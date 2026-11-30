import WeightedNormalization

/-!
# Connect the exact cyclotomic formula with the integer weighted numerator

`scaledCyclotomic` is the formula of `OMA.S_oeis_a086811.b` with the definition
of `M` expanded. It does not redefine or import the catalogue's unfinished main
theorem. The source statement is pinned in the accompanying verification record.

The first unconditional result is that twice this rational is an integer for
every pair of natural numbers. Full integrality is reduced to an explicit even
integer numerator; nonnegativity is reduced to its sign. Neither remaining
condition is assumed to hold universally by this file.

Status at authoring: pending native Lean verification.
-/

open scoped BigOperators

noncomputable section

namespace OMA.Research.A086811

def cyclotomicPair (n q d : ℕ) : ℤ :=
  (Polynomial.cyclotomic d ℤ).coeff n +
    (Polynomial.cyclotomic (d * q) ℤ).coeff n

def scaledCyclotomic (n q : ℕ) : ℚ :=
  ((n * primorial n : ℕ) : ℚ) * ∑ d ∈ (n * primorial n).divisors,
    ((Polynomial.cyclotomic d ℚ).coeff n +
      (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ))

theorem cyclotomic_coeff_int_cast (n d : ℕ) :
    ((Polynomial.cyclotomic d ℤ).coeff n : ℚ) =
      (Polynomial.cyclotomic d ℚ).coeff n := by
  calc
    ((Polynomial.cyclotomic d ℤ).coeff n : ℚ) =
        ((Polynomial.cyclotomic d ℤ).map (Int.castRingHom ℚ)).coeff n := by
      rw [Polynomial.coeff_map]
      rfl
    _ = (Polynomial.cyclotomic d ℚ).coeff n := by
      rw [Polynomial.map_cyclotomic_int]

theorem scaledCyclotomic_eq_weightedAverage (n q : ℕ) :
    scaledCyclotomic n q =
      weightedAverage (n * primorial n) (cyclotomicPair n q) := by
  simp only [scaledCyclotomic, weightedAverage, cyclotomicPair,
    Int.cast_add, cyclotomic_coeff_int_cast]

theorem two_mul_scaledCyclotomic (n q : ℕ) :
    2 * scaledCyclotomic n q =
      (weightedNumerator (n * primorial n) (cyclotomicPair n q) : ℚ) := by
  rw [scaledCyclotomic_eq_weightedAverage]
  exact two_mul_weightedAverage _ _

theorem twice_scaledCyclotomic_is_int (n q : ℕ) :
    ∃ z : ℤ, 2 * scaledCyclotomic n q = (z : ℚ) := by
  exact ⟨weightedNumerator (n * primorial n) (cyclotomicPair n q),
    two_mul_scaledCyclotomic n q⟩

theorem scaledCyclotomic_is_int_of_even_numerator (n q : ℕ)
    (h : (2 : ℤ) ∣ weightedNumerator (n * primorial n) (cyclotomicPair n q)) :
    ∃ z : ℤ, scaledCyclotomic n q = (z : ℚ) := by
  exact exists_int_of_two_mul_eq_even (two_mul_scaledCyclotomic n q) h

theorem scaledCyclotomic_is_int_iff_even_numerator (n q : ℕ) :
    (∃ z : ℤ, scaledCyclotomic n q = (z : ℚ)) ↔
      (2 : ℤ) ∣ weightedNumerator (n * primorial n) (cyclotomicPair n q) := by
  constructor
  · rintro ⟨z, hz⟩
    have heq :
        (weightedNumerator (n * primorial n) (cyclotomicPair n q) : ℚ) =
          ((2 * z : ℤ) : ℚ) := by
      rw [← two_mul_scaledCyclotomic, hz]
      norm_cast
    have hZ : weightedNumerator (n * primorial n) (cyclotomicPair n q) = 2 * z := by
      exact_mod_cast heq
    exact ⟨z, hZ⟩
  · exact scaledCyclotomic_is_int_of_even_numerator n q

theorem scaledCyclotomic_nonneg_iff_numerator_nonneg (n q : ℕ) :
    0 ≤ scaledCyclotomic n q ↔
      0 ≤ weightedNumerator (n * primorial n) (cyclotomicPair n q) := by
  have h := two_mul_scaledCyclotomic n q
  constructor
  · intro hb
    have hQ : (0 : ℚ) ≤
        (weightedNumerator (n * primorial n) (cyclotomicPair n q) : ℚ) := by
      linarith
    exact_mod_cast hQ
  · intro hN
    have hQ : (0 : ℚ) ≤
        (weightedNumerator (n * primorial n) (cyclotomicPair n q) : ℚ) := by
      exact_mod_cast hN
    linarith

end OMA.Research.A086811

end
