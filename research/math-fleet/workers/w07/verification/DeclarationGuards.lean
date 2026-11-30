import PartitionAlgebra
import WeightedNormalization
import CyclotomicBridge

open scoped BigOperators

/-! Root-qualified statement guards for the substantive new reductions.
These guards do not refer to or prove the unresolved target's `main`. -/

example (M : ℕ) (c : ℕ → ℤ) :
    2 * _root_.OMA.Research.A086811.weightedAverage M c =
      (_root_.OMA.Research.A086811.weightedNumerator M c : ℚ) :=
  _root_.OMA.Research.A086811.two_mul_weightedAverage M c

example (M : ℕ) (c : ℕ → ℤ)
    (h : (2 : ℤ) ∣ _root_.OMA.Research.A086811.weightedNumerator M c) :
    ∃ z : ℤ, _root_.OMA.Research.A086811.weightedAverage M c = (z : ℚ) :=
  _root_.OMA.Research.A086811.weightedAverage_is_int_of_even_numerator M c h

example {ι : Type*} (J : Finset ι) (ν ν' : ι → ℤ) (m : ι → ℕ)
    (h : ∀ j ∈ J, ν' j = -ν j) :
    _root_.OMA.Research.A086811.symmetrizedContribution J ν' m =
      _root_.OMA.Research.A086811.symmetrizedContribution J ν m :=
  _root_.OMA.Research.A086811.symmetrizedContribution_sign_flip J ν ν' m h

example {ι : Type*} (J : Finset ι) (ν : ι → ℤ) (m : ι → ℕ)
    (j : ι) (hj : j ∈ J) (hm : 0 < m j) (hν : ν j = 0) :
    _root_.OMA.Research.A086811.symmetrizedContribution J ν m = 0 :=
  _root_.OMA.Research.A086811.symmetrizedContribution_eq_zero J ν m j hj hm hν

example {α ι : Type*} [DecidableEq α]
    (D rest reps : Finset α) (τ : α → α) (J : Finset ι)
    (ν : α → ι → ℤ) (m : ι → ℕ)
    (hcover : D = rest ∪ (reps ∪ reps.image τ))
    (hrest_disjoint : Disjoint rest (reps ∪ reps.image τ))
    (hinj : ∀ a ∈ reps, ∀ b ∈ reps, τ a = τ b → a = b)
    (hpair_disjoint : Disjoint reps (reps.image τ))
    (hrest : ∀ d ∈ rest, ∃ j ∈ J, 0 < m j ∧ ν d j = 0)
    (hflip : ∀ d ∈ reps, ∀ j ∈ J, ν (τ d) j = -ν d j) :
    (2 : ℤ) ∣ ∑ d ∈ D,
      _root_.OMA.Research.A086811.symmetrizedContribution J (ν d) m :=
  _root_.OMA.Research.A086811.two_dvd_sum_of_sign_pairs D rest reps τ J ν m
    hcover hrest_disjoint hinj hpair_disjoint hrest hflip

example {α Λ : Type*} (D : Finset α) (partitions : Finset Λ)
    (c : α → ℤ) (F : α → Λ → ℤ)
    (hexpand : ∀ d ∈ D, c d = ∑ l ∈ partitions, F d l)
    (hpartition : ∀ l ∈ partitions, (2 : ℤ) ∣ ∑ d ∈ D, F d l) :
    (2 : ℤ) ∣ ∑ d ∈ D, c d :=
  _root_.OMA.Research.A086811.two_dvd_sum_of_partition_expansion
    D partitions c F hexpand hpartition

example {α : Type*} [DecidableEq α]
    (s evenPart oddPart : Finset α) (w c : α → ℤ)
    (hcover : s = evenPart ∪ oddPart) (hdisjoint : Disjoint evenPart oddPart)
    (heven : ∀ a ∈ evenPart, (2 : ℤ) ∣ w a)
    (hodd : ∀ a ∈ oddPart, (2 : ℤ) ∣ w a - 1)
    (hc : (2 : ℤ) ∣ ∑ a ∈ oddPart, c a) :
    (2 : ℤ) ∣ ∑ a ∈ s, w a * c a :=
  _root_.OMA.Research.A086811.two_dvd_weighted_sum_of_odd_slice
    s evenPart oddPart w c hcover hdisjoint heven hodd hc

/- The following literal formula is the pinned catalogue definition of `b`, with
`M n = n * primorial n` expanded. Its unfinished `main` is not imported. -/
example (n q : ℕ) :
    _root_.OMA.Research.A086811.scaledCyclotomic n q =
      ((n * primorial n : ℕ) : ℚ) * ∑ d ∈ (n * primorial n).divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) := by
  rfl

example (n q : ℕ) :
    2 * _root_.OMA.Research.A086811.scaledCyclotomic n q =
      (_root_.OMA.Research.A086811.weightedNumerator (n * primorial n)
        (_root_.OMA.Research.A086811.cyclotomicPair n q) : ℚ) :=
  _root_.OMA.Research.A086811.two_mul_scaledCyclotomic n q

example (n q : ℕ) :
    (∃ z : ℤ, _root_.OMA.Research.A086811.scaledCyclotomic n q = (z : ℚ)) ↔
      (2 : ℤ) ∣ _root_.OMA.Research.A086811.weightedNumerator (n * primorial n)
        (_root_.OMA.Research.A086811.cyclotomicPair n q) :=
  _root_.OMA.Research.A086811.scaledCyclotomic_is_int_iff_even_numerator n q

example (n q : ℕ) :
    0 ≤ _root_.OMA.Research.A086811.scaledCyclotomic n q ↔
      0 ≤ _root_.OMA.Research.A086811.weightedNumerator (n * primorial n)
        (_root_.OMA.Research.A086811.cyclotomicPair n q) :=
  _root_.OMA.Research.A086811.scaledCyclotomic_nonneg_iff_numerator_nonneg n q
