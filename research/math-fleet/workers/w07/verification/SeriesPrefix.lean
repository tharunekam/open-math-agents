import TruncatedCyclotomicPair

/-!
# Coefficient prefixes and normalized Euler units

Elementary support for the cyclotomic/finite-Euler-product bridge. The prefix
relation is the power-series analogue of the already checked polynomial
relation. The unit at j = 0 is defined to be 1; every mathematical use of
1 - X^j below carries the explicit hypothesis j > 0.

Complete draft proof scripts, pending native Lean compilation.
Public API documentation:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Basic.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Inverse.html
-/

open scoped BigOperators

noncomputable section SeriesBridge

namespace OMA.Research.A086811

def SeriesCoeffEqThrough {R : Type*} [Semiring R]
    (n : ℕ) (f g : PowerSeries R) : Prop :=
  ∀ k : ℕ, k ≤ n → PowerSeries.coeff k f = PowerSeries.coeff k g

namespace SeriesCoeffEqThrough

variable {R : Type*} [Semiring R] {n m : ℕ}
variable {f g h f' g' : PowerSeries R}

theorem refl (n : ℕ) (f : PowerSeries R) : SeriesCoeffEqThrough n f f :=
  fun _ _ => rfl

theorem of_eq (hfg : f = g) : SeriesCoeffEqThrough n f g :=
  fun k _ => congrArg (fun p : PowerSeries R => PowerSeries.coeff k p) hfg

theorem symm (hfg : SeriesCoeffEqThrough n f g) : SeriesCoeffEqThrough n g f :=
  fun k hk => (hfg k hk).symm

theorem trans (hfg : SeriesCoeffEqThrough n f g)
    (hgh : SeriesCoeffEqThrough n g h) : SeriesCoeffEqThrough n f h :=
  fun k hk => (hfg k hk).trans (hgh k hk)

theorem mono (hfg : SeriesCoeffEqThrough n f g) (hmn : m ≤ n) :
    SeriesCoeffEqThrough m f g :=
  fun k hk => hfg k (Nat.le_trans hk hmn)

theorem add (hff' : SeriesCoeffEqThrough n f f')
    (hgg' : SeriesCoeffEqThrough n g g') :
    SeriesCoeffEqThrough n (f + g) (f' + g') := by
  intro k hk
  simp only [map_add]
  rw [hff' k hk, hgg' k hk]

theorem mul (hff' : SeriesCoeffEqThrough n f f')
    (hgg' : SeriesCoeffEqThrough n g g') :
    SeriesCoeffEqThrough n (f * g) (f' * g') := by
  intro k hk
  simp only [PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hi : ij.1 ≤ n := by omega
  have hj : ij.2 ≤ n := by omega
  rw [hff' ij.1 hi, hgg' ij.2 hj]

theorem inverse_unique {a b c : PowerSeries R}
    (hba : SeriesCoeffEqThrough n (b * a) 1)
    (hac : SeriesCoeffEqThrough n (a * c) 1) :
    SeriesCoeffEqThrough n b c := by
  have hb : SeriesCoeffEqThrough n (b * (a * c)) b := by
    simpa only [mul_one] using mul (refl n b) hac
  have hc : SeriesCoeffEqThrough n ((b * a) * c) c := by
    simpa only [one_mul] using mul hba (refl n c)
  exact trans (symm hb) (by simpa only [mul_assoc] using hc)

theorem of_polynomial {f g : Polynomial R}
    (hfg : Truncated.CoeffEqThrough n f g) :
    SeriesCoeffEqThrough n (f : PowerSeries R) (g : PowerSeries R) := by
  intro k hk
  simpa only [Polynomial.coeff_coe] using hfg k hk

theorem to_polynomial {f g : Polynomial R}
    (hfg : SeriesCoeffEqThrough n (f : PowerSeries R) (g : PowerSeries R)) :
    Truncated.CoeffEqThrough n f g := by
  intro k hk
  simpa only [Polynomial.coeff_coe] using hfg k hk

end SeriesCoeffEqThrough

namespace SeriesCoeffEqThrough

theorem prod {R ι : Type*} [CommSemiring R]
    (n : ℕ) (s : Finset ι) (f g : ι → PowerSeries R)
    (hfg : ∀ i ∈ s, SeriesCoeffEqThrough n (f i) (g i)) :
    SeriesCoeffEqThrough n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  revert hfg
  induction s using Finset.induction_on with
  | empty =>
      intro hfg
      simp only [Finset.prod_empty]
      exact SeriesCoeffEqThrough.refl n 1
  | @insert i s hi ih =>
      intro hfg
      simp only [Finset.prod_insert hi]
      exact (hfg i (Finset.mem_insert_self i s)).mul
        (ih (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))

end SeriesCoeffEqThrough

/-- An explicit unit, using the formal reciprocal with constant coefficient 1. -/
def unitOfConstantCoeffOne (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f = 1) : (PowerSeries ℤ)ˣ where
  val := f
  inv := f.invOfUnit 1
  val_inv := PowerSeries.mul_invOfUnit f 1 (by simpa using hf)
  inv_val := PowerSeries.invOfUnit_mul f 1 (by simpa using hf)

theorem coe_unitOfConstantCoeffOne (f : PowerSeries ℤ)
    (hf : PowerSeries.constantCoeff f = 1) :
    (unitOfConstantCoeffOne f hf : PowerSeries ℤ) = f := rfl

/-- Positive indices represent 1-X^j; zero is an unused totalization by 1. -/
def oneSubPowSeriesUnit (j : ℕ) : (PowerSeries ℤ)ˣ :=
  if hj : j = 0 then 1
  else unitOfConstantCoeffOne (1 - (PowerSeries.X : PowerSeries ℤ) ^ j)
    (by simp [hj])

theorem coe_oneSubPowSeriesUnit {j : ℕ} (hj : 0 < j) :
    (oneSubPowSeriesUnit j : PowerSeries ℤ) =
      1 - (PowerSeries.X : PowerSeries ℤ) ^ j := by
  simp only [oneSubPowSeriesUnit, dif_neg (Nat.ne_of_gt hj),
    coe_unitOfConstantCoeffOne]

end OMA.Research.A086811

end SeriesBridge
