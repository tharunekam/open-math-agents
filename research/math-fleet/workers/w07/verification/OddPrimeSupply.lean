import Mathlib

/-!
# Odd primes needed by the partition involution

This module proves the unbounded arithmetic supply lemma used in the ordinary
integrality proof: the sum of odd primes at most n exceeds n for every n >= 5.
It uses Mathlib's Bertrand theorem and strong induction, with the five small
base cases checked by kernel-producing normalization.

The separate partition argument must still show that a prime from this supply
avoids the normalized support. This module does not assume or prove that bridge.

Status at authoring: pending native Lean verification.
-/

open scoped BigOperators

namespace OMA.Research.A086811

def oddPrimesUpTo (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

def oddPrimeSum (n : ℕ) : ℕ :=
  ∑ p ∈ oddPrimesUpTo n, p

theorem oddPrimesUpTo_mono {m n : ℕ} (hmn : m ≤ n) :
    oddPrimesUpTo m ⊆ oddPrimesUpTo n := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpbound, hprime⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_, hprime⟩
  have hp : p < m + 1 := Finset.mem_range.mp hpbound
  exact Finset.mem_range.mpr (by omega)

theorem oddPrimeSum_mono {m n : ℕ} (hmn : m ≤ n) :
    oddPrimeSum m ≤ oddPrimeSum n := by
  exact Finset.sum_le_sum_of_subset (oddPrimesUpTo_mono hmn)

theorem oddPrimeSum_add_prime_le {p n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) :
    oddPrimeSum (p - 1) + p ≤ oddPrimeSum n := by
  have hp0 : 0 < p := hp.pos
  have hnot : p ∉ oddPrimesUpTo (p - 1) := by
    intro h
    have hb := Finset.mem_range.mp (Finset.mem_filter.mp h).1
    omega
  have hsub : insert p (oddPrimesUpTo (p - 1)) ⊆ oddPrimesUpTo n := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2⟩
    · exact oddPrimesUpTo_mono (by omega) hr
  have hs : (∑ r ∈ insert p (oddPrimesUpTo (p - 1)), r) ≤
      ∑ r ∈ oddPrimesUpTo n, r := Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hnot] at hs
  simpa only [oddPrimeSum, Nat.add_comm] using hs

/-- The supply inequality required to choose an odd prime for every partition. -/
theorem lt_oddPrimeSum : ∀ n : ℕ, 5 ≤ n → n < oddPrimeSum n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 10
    · interval_cases n <;>
        norm_num [oddPrimeSum, oddPrimesUpTo, Finset.sum_filter, Finset.sum_range_succ]
    · obtain ⟨p, hp, hhalf, hupper⟩ :=
        Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
      have hpn : p ≤ n := by omega
      have hp2 : p ≠ 2 := by omega
      have hprev : p - 1 < oddPrimeSum (p - 1) :=
        ih (p - 1) (by omega) (by omega)
      have hadd := oddPrimeSum_add_prime_le hp hp2 hpn
      omega

end OMA.Research.A086811
