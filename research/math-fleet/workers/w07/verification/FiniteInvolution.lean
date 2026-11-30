import PartitionAlgebra

/-!
# Automatic representatives for the divisor involution

This removes the explicit representative/cover obligation for finite natural-number
domains: choose precisely the elements `d` satisfying `d < τ d`.

Status at authoring: pending native Lean verification.
-/

open scoped BigOperators

namespace OMA.Research.A086811

/-- A closed fixed-point-free involution on a finite set of natural numbers
provides its own disjoint pairing representatives, namely the smaller elements. -/
theorem nat_two_dvd_sum_of_involution (s : Finset ℕ) (τ : ℕ → ℕ) (f : ℕ → ℤ)
    (hclosed : ∀ a ∈ s, τ a ∈ s)
    (hinvolution : ∀ a ∈ s, τ (τ a) = a)
    (hfixed : ∀ a ∈ s, τ a ≠ a)
    (hpair : ∀ a ∈ s, (2 : ℤ) ∣ f a + f (τ a)) :
    (2 : ℤ) ∣ ∑ a ∈ s, f a := by
  classical
  let reps := s.filter (fun a => a < τ a)
  have hinj : ∀ a ∈ reps, ∀ b ∈ reps, τ a = τ b → a = b := by
    intro a ha b hb hab
    have has : a ∈ s := (Finset.mem_filter.mp ha).1
    have hbs : b ∈ s := (Finset.mem_filter.mp hb).1
    calc
      a = τ (τ a) := (hinvolution a has).symm
      _ = τ (τ b) := congrArg τ hab
      _ = b := hinvolution b hbs
  have hdisjoint : Disjoint reps (reps.image τ) := by
    apply Finset.disjoint_left.mpr
    intro a ha himage
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp himage
    have hbs : b ∈ s := (Finset.mem_filter.mp hb).1
    have hlt : b < τ b := (Finset.mem_filter.mp hb).2
    have hreverse : τ b < τ (τ b) := (Finset.mem_filter.mp ha).2
    rw [hinvolution b hbs] at hreverse
    omega
  have hcover : s = reps ∪ reps.image τ := by
    apply Finset.ext
    intro a
    constructor
    · intro ha
      by_cases hlt : a < τ a
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ha, hlt⟩))
      · have hreverse : τ a < a := by
          have hne := hfixed a ha
          omega
        have hrep : τ a ∈ reps := by
          apply Finset.mem_filter.mpr
          refine ⟨hclosed a ha, ?_⟩
          rw [hinvolution a ha]
          exact hreverse
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨τ a, hrep, hinvolution a ha⟩))
    · intro ha
      rcases Finset.mem_union.mp ha with hrep | himage
      · exact (Finset.mem_filter.mp hrep).1
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp himage
        exact hclosed b (Finset.mem_filter.mp hb).1
  rw [hcover]
  apply two_dvd_paired_sum reps τ f hinj hdisjoint
  intro a ha
  exact hpair a (Finset.mem_filter.mp ha).1

/-- Equal contributions on the two-element orbits imply an even total. -/
theorem nat_two_dvd_sum_of_involution_eq (s : Finset ℕ) (τ : ℕ → ℕ) (f : ℕ → ℤ)
    (hclosed : ∀ a ∈ s, τ a ∈ s)
    (hinvolution : ∀ a ∈ s, τ (τ a) = a)
    (hfixed : ∀ a ∈ s, τ a ≠ a)
    (hvalue : ∀ a ∈ s, f (τ a) = f a) :
    (2 : ℤ) ∣ ∑ a ∈ s, f a := by
  apply nat_two_dvd_sum_of_involution s τ f hclosed hinvolution hfixed
  intro a ha
  rw [hvalue a ha]
  refine ⟨f a, ?_⟩
  ring

/-- The exact interface for a partition's admissible divisors. Terms outside
`admissible` vanish; the arithmetic proof supplies the involution on that subset. -/
theorem nat_two_dvd_sum_of_admissible_involution
    (s admissible : Finset ℕ) (τ : ℕ → ℕ) (f : ℕ → ℤ)
    (hsubset : admissible ⊆ s)
    (hzero : ∀ a ∈ s, a ∉ admissible → f a = 0)
    (hclosed : ∀ a ∈ admissible, τ a ∈ admissible)
    (hinvolution : ∀ a ∈ admissible, τ (τ a) = a)
    (hfixed : ∀ a ∈ admissible, τ a ≠ a)
    (hvalue : ∀ a ∈ admissible, f (τ a) = f a) :
    (2 : ℤ) ∣ ∑ a ∈ s, f a := by
  have hsum : (∑ a ∈ admissible, f a) = ∑ a ∈ s, f a := by
    exact Finset.sum_subset hsubset hzero
  rw [← hsum]
  exact nat_two_dvd_sum_of_involution_eq admissible τ f
    hclosed hinvolution hfixed hvalue

/-- Direct interface for the partition argument: the arithmetic involution
negates all supported Möbius exponents, and inadmissible terms vanish. -/
theorem two_dvd_partition_sum_of_admissible_involution {ι : Type*}
    (D admissible : Finset ℕ) (τ : ℕ → ℕ) (J : Finset ι)
    (ν : ℕ → ι → ℤ) (m : ι → ℕ)
    (hsubset : admissible ⊆ D)
    (hzero : ∀ d ∈ D, d ∉ admissible → ∃ j ∈ J, 0 < m j ∧ ν d j = 0)
    (hclosed : ∀ d ∈ admissible, τ d ∈ admissible)
    (hinvolution : ∀ d ∈ admissible, τ (τ d) = d)
    (hfixed : ∀ d ∈ admissible, τ d ≠ d)
    (hflip : ∀ d ∈ admissible, ∀ j ∈ J, ν (τ d) j = -ν d j) :
    (2 : ℤ) ∣ ∑ d ∈ D, symmetrizedContribution J (ν d) m := by
  refine nat_two_dvd_sum_of_admissible_involution D admissible τ
    (fun d => symmetrizedContribution J (ν d) m)
    hsubset ?_ hclosed hinvolution hfixed ?_
  · intro d hd hnot
    obtain ⟨j, hj, hm, hν⟩ := hzero d hd hnot
    exact symmetrizedContribution_eq_zero J (ν d) m j hj hm hν
  · intro d hd
    exact symmetrizedContribution_sign_flip J (ν d) (ν (τ d)) m (hflip d hd)

end OMA.Research.A086811
