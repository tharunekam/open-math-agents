import SeriesPrefix
import FinitePartitionExpansion

/-!
# Finite Euler factors agree with the corresponding formal units

The three actual Möbius exponent values are handled directly. For exponent -1
the finite geometric product leaves a single term of degree j*(n+1)>n.
This is a coefficient-prefix argument over the integers, including n=0.

Separate draft, pending native Lean compilation; no cyclotomic identity is
asserted here. Shared SeriesPrefix definitions are supplied by the other
coefficient-bridge module.

Public API references:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Ring/GeomSum.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/BigOperators.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Basic.html
-/

open scoped BigOperators

namespace OMA.Research.A086811

theorem finiteEulerFactor_eq_sum_range (n j : ℕ) (z : ℤ) :
    finiteEulerFactor n j z =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (j * k) (factorCoeff z k) := by
  unfold finiteEulerFactor
  exact Fin.sum_univ_eq_sum_range
    (fun k => Polynomial.monomial (j * k) (factorCoeff z k)) (n + 1)

theorem finiteEulerFactor_at_degree_zero (j : ℕ) (z : ℤ) :
    finiteEulerFactor 0 j z = 1 := by
  simp [finiteEulerFactor, Fin.sum_univ_succ, factorCoeff_at_zero]

theorem finiteEulerFactor_zero_exponent (n j : ℕ) :
    finiteEulerFactor n j 0 = 1 := by
  rw [finiteEulerFactor_eq_sum_range]
  calc
    (∑ k ∈ Finset.range (n + 1), Polynomial.monomial (j * k) (factorCoeff 0 k)) =
        Polynomial.monomial (j * 0) (factorCoeff 0 0) := by
      apply Finset.sum_eq_single 0
      · intro k hk hk0
        rw [factorCoeff_zero_of_pos k (Nat.pos_of_ne_zero hk0)]
        exact Polynomial.monomial_zero_right _
      · intro hnot
        exact False.elim (hnot (by simp))
    _ = 1 := by simp [factorCoeff_at_zero]

theorem finiteEulerFactor_one_exponent (n j : ℕ) (hn : 0 < n) :
    finiteEulerFactor n j 1 = 1 - (Polynomial.X : Polynomial ℤ) ^ j := by
  have hterm : ∀ k : ℕ, Polynomial.monomial (j * k) (factorCoeff 1 k) =
      (if k = 0 then (1 : Polynomial ℤ) else 0) -
        (if k = 1 then (Polynomial.X : Polynomial ℤ) ^ j else 0) := by
    intro k
    by_cases hk0 : k = 0
    · subst k
      simp [factorCoeff]
    · by_cases hk1 : k = 1
      · subst k
        simp [factorCoeff, map_neg, Polynomial.monomial_one_right_eq_X_pow]
      · simp [factorCoeff, hk0, hk1]
  have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := by simp
  have h1 : (1 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [finiteEulerFactor_eq_sum_range]
  simp only [hterm, Finset.sum_sub_distrib]
  simp [h0, h1]

theorem finiteEulerFactor_neg_one_exponent (n j : ℕ) :
    finiteEulerFactor n j (-1) =
      ∑ k ∈ Finset.range (n + 1), ((Polynomial.X : Polynomial ℤ) ^ j) ^ k := by
  simp only [finiteEulerFactor_eq_sum_range, factorCoeff_neg_one,
    Polynomial.monomial_one_right_eq_X_pow, pow_mul]

/-- The geometric remainder lies strictly above the requested degree. -/
theorem finiteEulerFactor_geometric_prefix (n : ℕ) {j : ℕ} (hj : 0 < j) :
    Truncated.CoeffEqThrough n
      ((1 - (Polynomial.X : Polynomial ℤ) ^ j) * finiteEulerFactor n j (-1)) 1 := by
  have hproduct :
      (1 - (Polynomial.X : Polynomial ℤ) ^ j) * finiteEulerFactor n j (-1) =
        1 - (Polynomial.X : Polynomial ℤ) ^ (j * (n + 1)) := by
    rw [finiteEulerFactor_neg_one_exponent, pow_mul]
    exact mul_neg_geom_sum ((Polynomial.X : Polynomial ℤ) ^ j) (n + 1)
  rw [hproduct]
  intro k hk
  have hbound : n + 1 ≤ j * (n + 1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (n + 1) (show 1 ≤ j from hj)
  have hdegree : n < j * (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) hbound
  have hne : j * (n + 1) ≠ k := by omega
  simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hne, Ne.symm hne]

theorem oneSubPowSeriesUnit_inv_coeffEqThrough_finiteEulerFactor
    (n : ℕ) {j : ℕ} (hj : 0 < j) :
    SeriesCoeffEqThrough n
      (((oneSubPowSeriesUnit j)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
      (finiteEulerFactor n j (-1) : PowerSeries ℤ) := by
  have hleft : SeriesCoeffEqThrough n
      ((((oneSubPowSeriesUnit j)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (oneSubPowSeriesUnit j : PowerSeries ℤ)) 1 := by
    apply SeriesCoeffEqThrough.of_eq
    simp
  have hright : SeriesCoeffEqThrough n
      ((oneSubPowSeriesUnit j : PowerSeries ℤ) *
        (finiteEulerFactor n j (-1) : PowerSeries ℤ)) 1 := by
    rw [coe_oneSubPowSeriesUnit hj]
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X] using
      SeriesCoeffEqThrough.of_polynomial (finiteEulerFactor_geometric_prefix n hj)
  exact SeriesCoeffEqThrough.inverse_unique hleft hright

/-- The exact interface for the divisor-to-finite-product cyclotomic bridge. -/
theorem oneSubPowSeriesUnit_pow_coeffEqThrough_finiteEulerFactor
    (n : ℕ) {j : ℕ} (hj : 0 < j) (z : ℤ) (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    SeriesCoeffEqThrough n
      (((oneSubPowSeriesUnit j) ^ z : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
      (finiteEulerFactor n j z : PowerSeries ℤ) := by
  rcases hz with rfl | rfl | rfl
  · apply SeriesCoeffEqThrough.of_eq
    simp [finiteEulerFactor_zero_exponent]
  · simp only [zpow_one]
    by_cases hn : n = 0
    · subst n
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      rw [finiteEulerFactor_at_degree_zero]
      have hj0 : j ≠ 0 := Nat.ne_of_gt hj
      simp [coe_oneSubPowSeriesUnit hj, Polynomial.coe_one,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_one, hj0, Ne.symm hj0]
    · apply SeriesCoeffEqThrough.of_eq
      rw [finiteEulerFactor_one_exponent n j (Nat.pos_of_ne_zero hn)]
      simp only [coe_oneSubPowSeriesUnit hj, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
  · simpa only [zpow_neg_one] using
      oneSubPowSeriesUnit_inv_coeffEqThrough_finiteEulerFactor n hj

end OMA.Research.A086811
