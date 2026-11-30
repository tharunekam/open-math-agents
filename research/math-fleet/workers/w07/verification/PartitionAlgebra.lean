import ParityPairing

/-!
# Algebra of the symmetrized partition contribution

This file implements the finite algebra used in the uniform A086811 integrality
argument. It does not establish the cyclotomic coefficient expansion, construct
the partition-dependent divisor involution, or prove the parent conjecture.

The table below is the coefficient of `(1 - X)^z` for the three exponents
`z = -1, 0, 1`. Values at other exponents are deliberately unspecified by any
mathematical claim. This explicit table avoids depending on a convention for
generalized binomial coefficients.

Status at authoring: not yet run through Lean.
-/

open scoped BigOperators

namespace OMA.Research.A086811

/-- The coefficient table needed for Möbius exponents `-1`, `0`, and `1`. -/
def factorCoeff (z : ℤ) (k : ℕ) : ℤ :=
  if k = 0 then 1
  else if z = -1 then 1
  else if z = 1 ∧ k = 1 then -1
  else 0

theorem factorCoeff_at_zero (z : ℤ) : factorCoeff z 0 = 1 := by
  simp [factorCoeff]

theorem factorCoeff_neg_one (k : ℕ) : factorCoeff (-1) k = 1 := by
  by_cases hk : k = 0 <;> simp [factorCoeff, hk]

theorem factorCoeff_zero_of_pos (k : ℕ) (hk : 0 < k) :
    factorCoeff 0 k = 0 := by
  simp [factorCoeff, Nat.ne_of_gt hk]

theorem factorCoeff_one_at_one : factorCoeff 1 1 = -1 := by
  norm_num [factorCoeff]

theorem factorCoeff_one_of_two_le (k : ℕ) (hk : 2 ≤ k) :
    factorCoeff 1 k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [factorCoeff, hk0, hk1]

/-- The two terms are the contributions of a partition to a product and its
reciprocal. Here `ν` is the exponent function and `m` gives multiplicities. -/
def symmetrizedContribution {ι : Type*} (J : Finset ι)
    (ν : ι → ℤ) (m : ι → ℕ) : ℤ :=
  (∏ j ∈ J, factorCoeff (ν j) (m j)) +
    ∏ j ∈ J, factorCoeff (-ν j) (m j)

/-- Negating every relevant exponent interchanges the two products exactly over
the integers. This is stronger than congruence modulo two. -/
theorem symmetrizedContribution_sign_flip {ι : Type*} (J : Finset ι)
    (ν ν' : ι → ℤ) (m : ι → ℕ)
    (hflip : ∀ j ∈ J, ν' j = -ν j) :
    symmetrizedContribution J ν' m = symmetrizedContribution J ν m := by
  have hp :
      (∏ j ∈ J, factorCoeff (ν' j) (m j)) =
        ∏ j ∈ J, factorCoeff (-ν j) (m j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hflip j hj]
  have hn :
      (∏ j ∈ J, factorCoeff (-ν' j) (m j)) =
        ∏ j ∈ J, factorCoeff (ν j) (m j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hflip j hj]
    simp
  unfold symmetrizedContribution
  rw [hp, hn]
  exact add_comm _ _

/-- A zero exponent at a part occurring with positive multiplicity annihilates
both products. This justifies dropping inadmissible divisors in the partition sum. -/
theorem symmetrizedContribution_eq_zero {ι : Type*} (J : Finset ι)
    (ν : ι → ℤ) (m : ι → ℕ) (j : ι) (hj : j ∈ J)
    (hm : 0 < m j) (hν : ν j = 0) :
    symmetrizedContribution J ν m = 0 := by
  have hp : (∏ k ∈ J, factorCoeff (ν k) (m k)) = 0 := by
    apply Finset.prod_eq_zero hj
    rw [hν]
    exact factorCoeff_zero_of_pos (m j) hm
  have hn : (∏ k ∈ J, factorCoeff (-ν k) (m k)) = 0 := by
    apply Finset.prod_eq_zero hj
    rw [hν, neg_zero]
    exact factorCoeff_zero_of_pos (m j) hm
  simp [symmetrizedContribution, hp, hn]

/-- A partition-specific sign-reversing divisor pairing makes its total
symmetrized contribution even. The remainder vanishes by the preceding theorem.

The arithmetic construction of `rest`, `reps`, and `τ` is not assumed proved:
the required partition and pointwise exponent reversal appear explicitly below. -/
theorem two_dvd_sum_of_sign_pairs {α ι : Type*} [DecidableEq α]
    (D rest reps : Finset α) (τ : α → α) (J : Finset ι)
    (ν : α → ι → ℤ) (m : ι → ℕ)
    (hcover : D = rest ∪ (reps ∪ reps.image τ))
    (hrest_disjoint : Disjoint rest (reps ∪ reps.image τ))
    (hinj : ∀ a ∈ reps, ∀ b ∈ reps, τ a = τ b → a = b)
    (hpair_disjoint : Disjoint reps (reps.image τ))
    (hrest : ∀ d ∈ rest, ∃ j ∈ J, 0 < m j ∧ ν d j = 0)
    (hflip : ∀ d ∈ reps, ∀ j ∈ J, ν (τ d) j = -ν d j) :
    (2 : ℤ) ∣ ∑ d ∈ D, symmetrizedContribution J (ν d) m := by
  have hzero : (∑ d ∈ rest, symmetrizedContribution J (ν d) m) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨j, hj, hm, hν⟩ := hrest d hd
    exact symmetrizedContribution_eq_zero J (ν d) m j hj hm hν
  rw [hcover, Finset.sum_union hrest_disjoint, hzero, zero_add]
  apply two_dvd_paired_sum reps τ
    (fun d => symmetrizedContribution J (ν d) m) hinj hpair_disjoint
  intro d hd
  have heq := symmetrizedContribution_sign_flip J (ν d) (ν (τ d)) m (hflip d hd)
  rw [heq]
  refine ⟨symmetrizedContribution J (ν d) m, ?_⟩
  ring

/-- Once the coefficient expansion and the parity of each partition's divisor
sum are available, swapping the two finite sums completes this part of the proof. -/
theorem two_dvd_sum_of_partition_expansion {α Λ : Type*}
    (D : Finset α) (partitions : Finset Λ) (c : α → ℤ) (F : α → Λ → ℤ)
    (hexpand : ∀ d ∈ D, c d = ∑ l ∈ partitions, F d l)
    (hpartition : ∀ l ∈ partitions, (2 : ℤ) ∣ ∑ d ∈ D, F d l) :
    (2 : ℤ) ∣ ∑ d ∈ D, c d := by
  have hsum : (∑ d ∈ D, c d) = ∑ d ∈ D, ∑ l ∈ partitions, F d l := by
    apply Finset.sum_congr rfl
    exact hexpand
  rw [hsum, Finset.sum_comm]
  exact two_dvd_finset_sum partitions (fun l => ∑ d ∈ D, F d l) hpartition

end OMA.Research.A086811
