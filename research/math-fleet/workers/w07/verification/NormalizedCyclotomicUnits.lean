import SeriesPrefix

/-!
# Normalized cyclotomic polynomials as products of Euler units

The normalization C_1 = 1-X, C_d = Phi_d for d != 1 makes every constant
coefficient equal to 1. The ordinary divisor product is then 1-X^d, so
multiplicative Mobius inversion applies in the commutative group of units
of the formal power series ring over the integers.

This file proves that exact identity. Identifying each Euler unit power
with a finite factor through a requested degree is a separate component.
In particular no cyclotomic/partition coefficient bridge is assumed here.

Complete draft proof scripts, pending native Lean compilation.
Public API documentation:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Moebius.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Divisors.html
-/

open Polynomial
open scoped BigOperators

noncomputable section NormalizedUnits

namespace OMA.Research.A086811

def normalizedCyclotomic (d : ℕ) : ℤ[X] :=
  if d = 1 then 1 - Polynomial.X else Polynomial.cyclotomic d ℤ

theorem normalizedCyclotomic_coeff_zero (d : ℕ) :
    (normalizedCyclotomic d).coeff 0 = 1 := by
  by_cases h1 : d = 1
  · subst d
    simp [normalizedCyclotomic, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X]
  rw [normalizedCyclotomic, if_neg h1]
  by_cases h0 : d = 0
  · subst d
    simp [Polynomial.coeff_one]
  exact Polynomial.cyclotomic_coeff_zero ℤ (by omega)

/-- Only the normalized degree-zero and degree-one coefficients differ at d=1. -/
theorem normalizedCyclotomic_coeff_eq {d n : ℕ} (hn : 2 ≤ n) :
    (normalizedCyclotomic d).coeff n = (Polynomial.cyclotomic d ℤ).coeff n := by
  by_cases hd : d = 1
  · subst d
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    simp [normalizedCyclotomic, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X, hn0, hn1, Ne.symm hn1]
  · simp [normalizedCyclotomic, hd]

theorem normalizedCyclotomic_prod {d : ℕ} (hd : 0 < d) :
    (∏ j ∈ d.divisors, normalizedCyclotomic j) =
      1 - (Polynomial.X : ℤ[X]) ^ d := by
  classical
  have h1 : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd d, hd.ne'⟩
  have hrest :
      (∏ j ∈ d.divisors.erase 1, normalizedCyclotomic j) =
        ∏ j ∈ d.divisors.erase 1, Polynomial.cyclotomic j ℤ := by
    apply Finset.prod_congr rfl
    intro j hj
    exact if_neg (Finset.mem_erase.mp hj).1
  have hordinary :
      Polynomial.cyclotomic 1 ℤ *
        (∏ j ∈ d.divisors.erase 1, Polynomial.cyclotomic j ℤ) =
          (Polynomial.X : ℤ[X]) ^ d - 1 :=
    (Finset.mul_prod_erase d.divisors (fun j => Polynomial.cyclotomic j ℤ) h1).trans
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
  calc
    (∏ j ∈ d.divisors, normalizedCyclotomic j) =
        normalizedCyclotomic 1 *
          (∏ j ∈ d.divisors.erase 1, normalizedCyclotomic j) :=
      (Finset.mul_prod_erase d.divisors normalizedCyclotomic h1).symm
    _ = -(Polynomial.cyclotomic 1 ℤ *
          (∏ j ∈ d.divisors.erase 1, Polynomial.cyclotomic j ℤ)) := by
      rw [hrest]
      rw [show normalizedCyclotomic 1 = 1 - (Polynomial.X : ℤ[X]) by rfl,
        Polynomial.cyclotomic_one]
      ring
    _ = 1 - (Polynomial.X : ℤ[X]) ^ d := by rw [hordinary]; ring

def normalizedCyclotomicUnit (d : ℕ) : (PowerSeries ℤ)ˣ :=
  unitOfConstantCoeffOne (normalizedCyclotomic d : PowerSeries ℤ)
    (by rw [Polynomial.constantCoeff_coe]; exact normalizedCyclotomic_coeff_zero d)

theorem coe_normalizedCyclotomicUnit (d : ℕ) :
    (normalizedCyclotomicUnit d : PowerSeries ℤ) =
      (normalizedCyclotomic d : PowerSeries ℤ) := rfl

theorem polynomial_coe_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℤ[X]) :
    (((∏ i ∈ s, f i) : ℤ[X]) : PowerSeries ℤ) =
      ∏ i ∈ s, (f i : PowerSeries ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Polynomial.coe_one]
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Polynomial.coe_mul, ih]

theorem normalizedCyclotomicUnit_prod {d : ℕ} (hd : 0 < d) :
    (∏ j ∈ d.divisors, normalizedCyclotomicUnit j) = oneSubPowSeriesUnit d := by
  apply Units.ext
  have h := congrArg (fun f : ℤ[X] => (f : PowerSeries ℤ))
    (normalizedCyclotomic_prod hd)
  simpa only [Units.coe_prod, coe_normalizedCyclotomicUnit,
    coe_oneSubPowSeriesUnit hd, polynomial_coe_finset_prod,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
    Polynomial.coe_X] using h

/-- Exact Mobius product in the group of units, with the standard quotient index. -/
theorem normalizedCyclotomicUnit_moebius {d : ℕ} (hd : 0 < d) :
    normalizedCyclotomicUnit d =
      ∏ j ∈ d.divisors,
        oneSubPowSeriesUnit j ^ ArithmeticFunction.moebius (d / j) := by
  have hall : ∀ m > 0,
      (∏ j ∈ m.divisors, normalizedCyclotomicUnit j) = oneSubPowSeriesUnit m :=
    fun m hm => normalizedCyclotomicUnit_prod hm
  have h := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq
    (f := normalizedCyclotomicUnit) (g := oneSubPowSeriesUnit)).mp hall d hd
  rw [Nat.prod_divisorsAntidiagonal'
    (fun a b => oneSubPowSeriesUnit b ^ ArithmeticFunction.moebius a)] at h
  exact h.symm

end OMA.Research.A086811

end NormalizedUnits
