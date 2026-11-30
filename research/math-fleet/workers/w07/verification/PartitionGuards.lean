import EvenGuards
import FinitePartitionExpansion
import PrimeSupportToggle
import EulerPartitionParity
import SmallIndexThree

open scoped BigOperators

/-! Root-qualified interfaces for the finite partition model, the actual
divisor toggle, the explicit remaining coefficient identity, and n = 3.
The all-even guards remain imported unchanged. -/

example (n : ℕ) (ν : Fin n → ℤ) :
    (_root_.OMA.Research.A086811.finiteEulerProduct n ν +
      _root_.OMA.Research.A086811.finiteEulerProduct n (fun i => -ν i)).coeff n =
      ∑ m ∈ _root_.OMA.Research.A086811.partitionVectors n,
        _root_.OMA.Research.A086811.symmetrizedContribution
          (_root_.OMA.Research.A086811.multiplicitySupport m) ν (fun i => (m i).val) :=
  _root_.OMA.Research.A086811.finiteEulerPair_coeff_partition_sum n ν

example {ι : Type*} (n : ℕ) (hn : 5 ≤ n) (J : Finset ι) (t m : ι → ℕ)
    (ht : ∀ j ∈ J, 0 < t j) (hm : ∀ j ∈ J, 1 ≤ m j)
    (hweight : (∑ j ∈ J, m j * t j) = n) :
    (2 : ℤ) ∣ ∑ d ∈ _root_.OMA.Research.A086811.oddWeightDivisors (n * primorial n),
      _root_.OMA.Research.A086811.symmetrizedContribution J
        (fun j => if t j ∣ d then ArithmeticFunction.moebius (d / t j) else 0) m :=
  _root_.OMA.Research.A086811.two_dvd_odd_slice_partition n hn J t m ht hm hweight

example (n : ℕ) (hn : 5 ≤ n) :
    (2 : ℤ) ∣ ∑ d ∈ _root_.OMA.Research.A086811.oddWeightDivisors (n * primorial n),
      (_root_.OMA.Research.A086811.finiteEulerProduct n
          (fun i => _root_.OMA.Research.A086811.moebiusExponent d (i.val + 1)) +
        _root_.OMA.Research.A086811.finiteEulerProduct n
          (fun i => -_root_.OMA.Research.A086811.moebiusExponent d (i.val + 1))).coeff n :=
  _root_.OMA.Research.A086811.two_dvd_finiteEulerPair_odd_slice n hn

/-- This guard deliberately retains the missing cyclotomic-to-Euler identity
as an explicit assumption. It certifies no unconditional odd-index theorem. -/
example (n q : ℕ) (hn : 5 ≤ n)
    (hexpand : ∀ d ∈ _root_.OMA.Research.A086811.oddWeightDivisors (n * primorial n),
      (Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n =
      (_root_.OMA.Research.A086811.finiteEulerProduct n
          (fun i => _root_.OMA.Research.A086811.moebiusExponent d (i.val + 1)) +
        _root_.OMA.Research.A086811.finiteEulerProduct n
          (fun i => -_root_.OMA.Research.A086811.moebiusExponent d (i.val + 1))).coeff n) :
    ∃ z : ℤ,
      ((n * primorial n : ℕ) : ℚ) * ∑ d ∈ (n * primorial n).divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) = (z : ℚ) :=
  _root_.OMA.Research.A086811.scaledCyclotomic_is_int_of_finiteEuler_expansion
    n q hn hexpand

/-- Literal catalogue-formula value at the remaining small odd endpoint. -/
example : ∀ q : ℕ, q.Prime → 3 < q →
    ((3 * primorial 3 : ℕ) : ℚ) * ∑ d ∈ (3 * primorial 3).divisors,
      ((Polynomial.cyclotomic d ℚ).coeff 3 +
        (Polynomial.cyclotomic (d * q) ℚ).coeff 3) / (2 * (d : ℚ)) = 6 := by
  intro q hq h3q
  exact _root_.OMA.Research.A086811.scaledCyclotomic_three hq h3q
