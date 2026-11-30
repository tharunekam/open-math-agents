import NormalizedCyclotomicUnits
import SeriesEulerFactor
import PrimeSupportToggle
import CyclotomicBridge

/-!
# The exact cyclotomic coefficient to finite partition bridge

The divisor product is enlarged to a common finite range. Factors above the
requested coefficient degree are 1 through that degree; nondivisors have
Mobius exponent 0. This identifies the normalized cyclotomic polynomial with
the finite Euler product through the specified degree.

For a prime q above the degree and coprime to d, every relevant Mobius exponent
at dq is the negative of the exponent at d. The final theorem therefore uses
the already proved finite partition expansion. Its n >= 2 hypothesis handles
the normalized polynomial C_1 = 1-X versus Phi_1 = X-1 exactly.

Complete draft proof scripts, pending native Lean compilation of every module.
No all-index integrality or nonnegativity theorem is asserted in this file.
Public API documentation:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Fin.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fintype/BigOperators.html
-/

open Polynomial
open scoped BigOperators

noncomputable section CyclotomicPartition

namespace OMA.Research.A086811

theorem moebiusExponent_eq_or (d j : ℕ) :
    moebiusExponent d j = 0 ∨ moebiusExponent d j = 1 ∨ moebiusExponent d j = -1 := by
  by_cases hj : j ∣ d
  · simpa only [moebiusExponent, if_pos hj] using ArithmeticFunction.moebius_eq_or (d / j)
  · simp [moebiusExponent, hj]

theorem seriesPrefix_prod_subset {R ι : Type*} [CommSemiring R]
    (n : ℕ) (s t : Finset ι) (hst : s ⊆ t) (f : ι → PowerSeries R)
    (hout : ∀ i ∈ t, i ∉ s → SeriesCoeffEqThrough n (f i) 1) :
    SeriesCoeffEqThrough n (∏ i ∈ t, f i) (∏ i ∈ s, f i) := by
  classical
  let g : ι → PowerSeries R := fun i => if i ∈ s then f i else 1
  have hprefix : SeriesCoeffEqThrough n (∏ i ∈ t, f i) (∏ i ∈ t, g i) := by
    apply SeriesCoeffEqThrough.prod
    intro i hi
    by_cases his : i ∈ s
    · simpa only [g, if_pos his] using SeriesCoeffEqThrough.refl n (f i)
    · simpa only [g, if_neg his] using hout i hi his
  have heq : (∏ i ∈ t, g i) = ∏ i ∈ s, f i := by
    calc
      (∏ i ∈ t, g i) = ∏ i ∈ s, g i := by
        symm
        apply Finset.prod_subset hst
        intro i hi his
        simp only [g, if_neg his]
      _ = ∏ i ∈ s, f i := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [g, if_pos hi]
  exact hprefix.trans (SeriesCoeffEqThrough.of_eq heq)

theorem oneSubPowSeriesUnit_large_prefix {n j : ℕ} (hnj : n < j)
    (z : ℤ) (hz : z = 0 ∨ z = 1 ∨ z = -1) :
    SeriesCoeffEqThrough n
      ((oneSubPowSeriesUnit j ^ z : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) 1 := by
  have hj : 0 < j := lt_of_le_of_lt (Nat.zero_le n) hnj
  have hf : SeriesCoeffEqThrough n (oneSubPowSeriesUnit j : PowerSeries ℤ) 1 := by
    rw [coe_oneSubPowSeriesUnit hj]
    intro k hk
    have hkj : k ≠ j := by omega
    simp [PowerSeries.coeff_X_pow, hkj, Ne.symm hkj]
  have hinv : SeriesCoeffEqThrough n
      (((oneSubPowSeriesUnit j)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) 1 := by
    have hleft : SeriesCoeffEqThrough n
        ((((oneSubPowSeriesUnit j)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          (oneSubPowSeriesUnit j : PowerSeries ℤ)) 1 :=
      SeriesCoeffEqThrough.of_eq (Units.inv_mul (oneSubPowSeriesUnit j))
    have hright : SeriesCoeffEqThrough n
        ((oneSubPowSeriesUnit j : PowerSeries ℤ) * 1) 1 := by
      simpa only [mul_one] using hf
    exact SeriesCoeffEqThrough.inverse_unique hleft hright
  rcases hz with rfl | rfl | rfl
  · simpa using SeriesCoeffEqThrough.refl n (1 : PowerSeries ℤ)
  · simpa using hf
  · simpa using hinv

theorem normalizedCyclotomicUnit_eq_range_product (n d : ℕ) (hd : 0 < d) :
    normalizedCyclotomicUnit d =
      ∏ j ∈ Finset.range (max d n + 1),
        oneSubPowSeriesUnit j ^ moebiusExponent d j := by
  rw [normalizedCyclotomicUnit_moebius hd]
  calc
    (∏ j ∈ d.divisors,
        oneSubPowSeriesUnit j ^ ArithmeticFunction.moebius (d / j)) =
        ∏ j ∈ d.divisors, oneSubPowSeriesUnit j ^ moebiusExponent d j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [moebiusExponent, if_pos (Nat.mem_divisors.mp hj).1]
    _ = ∏ j ∈ Finset.range (max d n + 1),
        oneSubPowSeriesUnit j ^ moebiusExponent d j := by
      apply Finset.prod_subset
      · intro j hj
        have hjd : j ≤ d := Nat.le_of_dvd hd (Nat.mem_divisors.mp hj).1
        apply Finset.mem_range.mpr
        exact Nat.lt_succ_of_le (hjd.trans (le_max_left d n))
      · intro j hj hnot
        have hnotdvd : ¬ j ∣ d := by
          intro h
          exact hnot (Nat.mem_divisors.mpr ⟨h, hd.ne'⟩)
        simp [moebiusExponent, hnotdvd]

theorem prod_range_succ_eq_prod_positive {R : Type*} [CommMonoid R]
    (n : ℕ) (f : ℕ → R) (hzero : f 0 = 1) :
    (∏ j ∈ Finset.range (n + 1), f j) = ∏ i : Fin n, f (i.val + 1) := by
  calc
    (∏ j ∈ Finset.range (n + 1), f j) = ∏ j : Fin (n + 1), f j.val :=
      (Fin.prod_univ_eq_prod_range f (n + 1)).symm
    _ = f 0 * ∏ i : Fin n, f (i.val + 1) :=
      Fin.prod_univ_succ (fun i : Fin (n + 1) => f i.val)
    _ = ∏ i : Fin n, f (i.val + 1) := by rw [hzero, one_mul]

theorem normalizedCyclotomic_seriesPrefix_unit_product (n d : ℕ) (hd : 0 < d) :
    SeriesCoeffEqThrough n (normalizedCyclotomic d : PowerSeries ℤ)
      (∏ i : Fin n,
        ((oneSubPowSeriesUnit (i.val + 1) ^ moebiusExponent d (i.val + 1) :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) := by
  let f : ℕ → PowerSeries ℤ := fun j =>
    ((oneSubPowSeriesUnit j ^ moebiusExponent d j : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  have hlarge : (normalizedCyclotomic d : PowerSeries ℤ) =
      ∏ j ∈ Finset.range (max d n + 1), f j := by
    rw [← coe_normalizedCyclotomicUnit, normalizedCyclotomicUnit_eq_range_product n d hd,
      Units.coe_prod]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (max d n + 1) :=
    Finset.range_mono (Nat.succ_le_succ (le_max_right d n))
  have hsmall : SeriesCoeffEqThrough n
      (∏ j ∈ Finset.range (max d n + 1), f j)
      (∏ j ∈ Finset.range (n + 1), f j) := by
    apply seriesPrefix_prod_subset n _ _ hsub
    intro j hj hnot
    have hnj : n < j := by
      have h := hnot
      simp only [Finset.mem_range] at h
      omega
    exact oneSubPowSeriesUnit_large_prefix hnj (moebiusExponent d j)
      (moebiusExponent_eq_or d j)
  have hzero : f 0 = 1 := by simp [f, oneSubPowSeriesUnit]
  have hpositive := prod_range_succ_eq_prod_positive n f hzero
  rw [hlarge]
  exact hsmall.trans (SeriesCoeffEqThrough.of_eq hpositive)

/-- The full coefficient-prefix bridge, including every positive index d. -/
theorem normalizedCyclotomic_coeffEqThrough_finiteEuler (n d : ℕ) (hd : 0 < d) :
    Truncated.CoeffEqThrough n (normalizedCyclotomic d)
      (finiteEulerProduct n (fun i => moebiusExponent d (i.val + 1))) := by
  have hfactors : SeriesCoeffEqThrough n
      (∏ i : Fin n,
        ((oneSubPowSeriesUnit (i.val + 1) ^ moebiusExponent d (i.val + 1) :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ))
      (∏ i : Fin n,
        (finiteEulerFactor n (i.val + 1) (moebiusExponent d (i.val + 1)) :
          PowerSeries ℤ)) := by
    apply SeriesCoeffEqThrough.prod
    intro i hi
    exact oneSubPowSeriesUnit_pow_coeffEqThrough_finiteEulerFactor n
      (Nat.succ_pos i.val) (moebiusExponent d (i.val + 1))
      (moebiusExponent_eq_or d (i.val + 1))
  have h := (normalizedCyclotomic_seriesPrefix_unit_product n d hd).trans hfactors
  apply SeriesCoeffEqThrough.to_polynomial
  simpa only [finiteEulerProduct, polynomial_coe_finset_prod] using h

/-- The exact coefficient pair is the finite Euler pair for every admissible q. -/
theorem cyclotomicPair_eq_finiteEulerPair {n d q : ℕ}
    (hn : 2 ≤ n) (hd : 0 < d) (hq : q.Prime) (hnq : n < q) (hqd : ¬ q ∣ d) :
    cyclotomicPair n q d =
      (finiteEulerProduct n (fun i => moebiusExponent d (i.val + 1)) +
        finiteEulerProduct n (fun i => -moebiusExponent d (i.val + 1))).coeff n := by
  have hfirst := normalizedCyclotomic_coeffEqThrough_finiteEuler n d hd n (le_refl n)
  rw [normalizedCyclotomic_coeff_eq hn] at hfirst
  have hsecond := normalizedCyclotomic_coeffEqThrough_finiteEuler n (d * q)
    (Nat.mul_pos hd hq.pos) n (le_refl n)
  rw [normalizedCyclotomic_coeff_eq hn] at hsecond
  have hflip : (fun i : Fin n => moebiusExponent (d * q) (i.val + 1)) =
      fun i : Fin n => -moebiusExponent d (i.val + 1) := by
    funext i
    have hqi : ¬ q ∣ i.val + 1 := by
      intro hi
      have hqle : q ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos i.val) hi
      have hin : i.val + 1 ≤ n := Nat.succ_le_of_lt i.is_lt
      omega
    exact moebiusExponent_mul_prime hq hqd hqi
  rw [hflip] at hsecond
  simp only [cyclotomicPair, Polynomial.coeff_add, hfirst, hsecond]

/-- The exact partition formula consumed by the parity construction. -/
theorem cyclotomicPair_eq_partition_sum {n d q : ℕ}
    (hn : 2 ≤ n) (hd : 0 < d) (hq : q.Prime) (hnq : n < q) (hqd : ¬ q ∣ d) :
    cyclotomicPair n q d =
      ∑ m ∈ partitionVectors n,
        symmetrizedContribution (multiplicitySupport m)
          (fun i => moebiusExponent d (i.val + 1)) (fun i => (m i).val) := by
  rw [cyclotomicPair_eq_finiteEulerPair hn hd hq hnq hqd]
  exact finiteEulerPair_coeff_partition_sum n (fun i => moebiusExponent d (i.val + 1))

end OMA.Research.A086811

end CyclotomicPartition
