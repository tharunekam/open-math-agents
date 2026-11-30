import OddPrimeSupply

/-!
# An odd prime avoiding a finite normalized support

Separate extension draft, not included in the current 52-target manifest.
This is the prime-selection step of the uniform partition argument. It applies
to any positive finite family whose sum is at most `n`, and then to positive
multiplicities with weighted sum at most `n`.

Status at authoring: pending native Lean verification.
-/

open scoped BigOperators

namespace OMA.Research.A086811

theorem nat_add_le_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hb
  nlinarith [Nat.zero_le (u * v)]

/-- The empty and singleton cases are included. Distinctness is already carried
by the finite set, although the inequality only uses that every element is at least two. -/
theorem nat_finset_sum_le_prod_of_two_le (s : Finset ℕ)
    (h : ∀ p ∈ s, 2 ≤ p) :
    (∑ p ∈ s, p) ≤ ∏ p ∈ s, p := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro h
      simp
  | @insert a s ha ih =>
      intro h
      have ha2 : 2 ≤ a := h a (Finset.mem_insert_self a s)
      have hs : ∀ p ∈ s, 2 ≤ p := by
        intro p hp
        exact h p (Finset.mem_insert_of_mem hp)
      by_cases hempty : s = ∅
      · subst s
        simp
      · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hone : ∀ p ∈ s, 1 ≤ p := by
          intro p hp
          have hp2 := hs p hp
          omega
        have hbprod : b ≤ ∏ p ∈ s, p :=
          (Finset.single_le_sum (f := fun p : ℕ => p)
            (fun k hk => Nat.zero_le k) hb).trans (ih hs)
        have hprod : 2 ≤ ∏ p ∈ s, p := (hs b hb).trans hbprod
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        exact (Nat.add_le_add_left (ih hs) a).trans
          (nat_add_le_mul_of_two_le a (∏ p ∈ s, p) ha2 hprod)

/-- The sum of all distinct prime factors of a positive integer is bounded by
that integer. Using all prime factors also bounds any subfamily of odd primes. -/
theorem sum_primeFactors_le (t : ℕ) (ht : 0 < t) :
    (∑ p ∈ t.primeFactors, p) ≤ t := by
  have hge : ∀ p ∈ t.primeFactors, 2 ≤ p := by
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1.two_le
  exact (nat_finset_sum_le_prod_of_two_le t.primeFactors hge).trans
    (Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t))

/-- A positive finite support with total size at most `n` cannot collectively
contain every odd prime at most `n` among its prime factors. -/
theorem exists_odd_prime_avoiding_support {ι : Type*}
    (n : ℕ) (hn : 5 ≤ n) (J : Finset ι) (t : ι → ℕ)
    (hpos : ∀ j ∈ J, 0 < t j) (hsum : (∑ j ∈ J, t j) ≤ n) :
    ∃ p ∈ oddPrimesUpTo n, ∀ j ∈ J, ¬ p ∣ t j := by
  classical
  by_contra hnone
  push_neg at hnone
  have hcover : oddPrimeSum n ≤ ∑ j ∈ J, ∑ p ∈ (t j).primeFactors, p := by
    unfold oddPrimeSum
    calc
      (∑ p ∈ oddPrimesUpTo n, p) ≤
          ∑ p ∈ oddPrimesUpTo n, ∑ j ∈ J,
            if p ∈ (t j).primeFactors then p else 0 := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨j, hj, hdiv⟩ := hnone p hp
        have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
        have hmember : p ∈ (t j).primeFactors := by
          exact Nat.mem_primeFactors.mpr ⟨hprime, hdiv, Nat.ne_of_gt (hpos j hj)⟩
        have hsingle : (if p ∈ (t j).primeFactors then p else 0) ≤
            ∑ k ∈ J, if p ∈ (t k).primeFactors then p else 0 := by
          exact Finset.single_le_sum
            (f := fun k => if p ∈ (t k).primeFactors then p else 0)
            (fun k hk => Nat.zero_le _) hj
        simpa only [if_pos hmember] using hsingle
      _ = ∑ j ∈ J, ∑ p ∈ oddPrimesUpTo n,
            if p ∈ (t j).primeFactors then p else 0 := by
        exact Finset.sum_comm
      _ ≤ ∑ j ∈ J, ∑ p ∈ (t j).primeFactors, p := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset
        intro p hp
        exact (Finset.mem_filter.mp hp).2
  have hbound : (∑ j ∈ J, ∑ p ∈ (t j).primeFactors, p) ≤ ∑ j ∈ J, t j := by
    apply Finset.sum_le_sum
    intro j hj
    exact sum_primeFactors_le (t j) (hpos j hj)
  have hstrict := lt_oddPrimeSum n hn
  omega

/-- The form used by normalized partitions: every supported multiplicity is
positive and the weighted normalized sum is at most the original degree. -/
theorem exists_odd_prime_avoiding_weighted_support {ι : Type*}
    (n : ℕ) (hn : 5 ≤ n) (J : Finset ι) (t m : ι → ℕ)
    (hpos : ∀ j ∈ J, 0 < t j) (hm : ∀ j ∈ J, 1 ≤ m j)
    (hweighted : (∑ j ∈ J, m j * t j) ≤ n) :
    ∃ p ∈ oddPrimesUpTo n, ∀ j ∈ J, ¬ p ∣ t j := by
  apply exists_odd_prime_avoiding_support n hn J t hpos
  have hsum : (∑ j ∈ J, t j) ≤ ∑ j ∈ J, m j * t j := by
    apply Finset.sum_le_sum
    intro j hj
    simpa only [one_mul] using Nat.mul_le_mul_right (t j) (hm j hj)
  exact hsum.trans hweighted

end OMA.Research.A086811
