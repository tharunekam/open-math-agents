import DeclarationGuards
import FiniteInvolution
import OddWeightSlice
import OddPrimeSupply

open scoped BigOperators

/-! New guards are kept separate so the successfully checked baseline sources
remain byte-identical. The following statements are research helpers only. -/

example (s : Finset ℕ) (τ : ℕ → ℕ) (f : ℕ → ℤ)
    (hclosed : ∀ a ∈ s, τ a ∈ s)
    (hinvolution : ∀ a ∈ s, τ (τ a) = a)
    (hfixed : ∀ a ∈ s, τ a ≠ a)
    (hpair : ∀ a ∈ s, (2 : ℤ) ∣ f a + f (τ a)) :
    (2 : ℤ) ∣ ∑ a ∈ s, f a :=
  _root_.OMA.Research.A086811.nat_two_dvd_sum_of_involution
    s τ f hclosed hinvolution hfixed hpair

example (s admissible : Finset ℕ) (τ : ℕ → ℕ) (f : ℕ → ℤ)
    (hsubset : admissible ⊆ s)
    (hzero : ∀ a ∈ s, a ∉ admissible → f a = 0)
    (hclosed : ∀ a ∈ admissible, τ a ∈ admissible)
    (hinvolution : ∀ a ∈ admissible, τ (τ a) = a)
    (hfixed : ∀ a ∈ admissible, τ a ≠ a)
    (hvalue : ∀ a ∈ admissible, f (τ a) = f a) :
    (2 : ℤ) ∣ ∑ a ∈ s, f a :=
  _root_.OMA.Research.A086811.nat_two_dvd_sum_of_admissible_involution
    s admissible τ f hsubset hzero hclosed hinvolution hfixed hvalue

example {ι : Type*} (D admissible : Finset ℕ) (τ : ℕ → ℕ) (J : Finset ι)
    (ν : ℕ → ι → ℤ) (m : ι → ℕ)
    (hsubset : admissible ⊆ D)
    (hzero : ∀ d ∈ D, d ∉ admissible → ∃ j ∈ J, 0 < m j ∧ ν d j = 0)
    (hclosed : ∀ d ∈ admissible, τ d ∈ admissible)
    (hinvolution : ∀ d ∈ admissible, τ (τ d) = d)
    (hfixed : ∀ d ∈ admissible, τ d ≠ d)
    (hflip : ∀ d ∈ admissible, ∀ j ∈ J, ν (τ d) j = -ν d j) :
    (2 : ℤ) ∣ ∑ d ∈ D,
      _root_.OMA.Research.A086811.symmetrizedContribution J (ν d) m :=
  _root_.OMA.Research.A086811.two_dvd_partition_sum_of_admissible_involution
    D admissible τ J ν m hsubset hzero hclosed hinvolution hfixed hflip

example (M : ℕ) :
    _root_.OMA.Research.A086811.oddWeightDivisors M =
      M.divisors.filter (fun d => (M / d) % 2 = 1) := by
  rfl

example (M : ℕ) (c : ℕ → ℤ)
    (h : (2 : ℤ) ∣ ∑ d ∈ _root_.OMA.Research.A086811.oddWeightDivisors M, c d) :
    (2 : ℤ) ∣ _root_.OMA.Research.A086811.weightedNumerator M c :=
  _root_.OMA.Research.A086811.two_dvd_weightedNumerator_of_odd_slice M c h

example (n q : ℕ)
    (h : (2 : ℤ) ∣ _root_.OMA.Research.A086811.cyclotomicOddWeightSum n q) :
    ∃ z : ℤ, _root_.OMA.Research.A086811.scaledCyclotomic n q = (z : ℚ) :=
  _root_.OMA.Research.A086811.scaledCyclotomic_is_int_of_odd_slice n q h

example (n : ℕ) :
    _root_.OMA.Research.A086811.oddPrimeSum n =
      ∑ p ∈ (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ≠ 2), p := by
  rfl

example : ∀ n : ℕ, 5 ≤ n → n < _root_.OMA.Research.A086811.oddPrimeSum n :=
  _root_.OMA.Research.A086811.lt_oddPrimeSum
