import Mathlib

/-!
Research helper for Erdős 396: a prime-power obstruction to divisibility of
the central binomial coefficient by a descending factorial.

The proof uses Mathlib's Kummer carry-count theorem `Nat.factorization_choose'`.
Carry positions at or below `e` vanish when `n = p^e*q+j` and `2*j < p`.
The bound `2*n < p^(2*e)` excludes positions at or above `2*e`, leaving at most
`e-1` carries. A divisor `p^e` of one descending-factorial factor therefore
obstructs divisibility into the central binomial coefficient.

This file proves the two stated helper theorems, not the full Erdős 396 target.
The mathematical statements are unchanged from the recovered research draft.
-/
open Finset
namespace Research.Erdos396

theorem valuation_lt_of_offset {p n e q j : ℕ} (hp : p.Prime)
    (hnpos : 0 < n) (he : 0 < e) (hn : n = p^e*q+j)
    (hj : 2*j < p) (hbig : 2*n < p^(2*e)) :
    n.centralBinom.factorization p < e := by
  classical
  have hb : Nat.log p (n+n) < 2*e :=
    Nat.log_lt_of_lt_pow (by omega) (by simpa [two_mul] using hbig)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp hb]
  have hsub : (Finset.Ico 1 (2*e)).filter
      (fun i => p^i ≤ n % p^i + n % p^i) ⊆ Finset.Ico (e+1) (2*e) := by
    intro i hi
    obtain ⟨hi, hcarry⟩ := Finset.mem_filter.mp hi
    obtain ⟨hipos, hiupper⟩ := Finset.mem_Ico.mp hi
    apply Finset.mem_Ico.mpr
    refine ⟨?_, hiupper⟩
    by_contra! hsmall
    have hie : i ≤ e := by omega
    have hpp : p ≤ p^i := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hipos
    have hjlt : j < p^i := by omega
    have hdiv : p^i ∣ p^e*q := (pow_dvd_pow p hie).mul_right q
    have hz : (p^e*q) % p^i = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have hmod : n % p^i = j := by
      rw [hn, Nat.add_mod]
      simp [hz, Nat.mod_eq_of_lt hjlt]
    rw [hmod] at hcarry
    omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  omega

theorem no_dvd_of_prime_power_offset {p n e k j : ℕ} (hp : p.Prime)
    (hn : k < n) (he : 0 < e) (hj : j ≤ k) (hpk : 2*k < p)
    (hpow : p^e ∣ n-j) (hbig : 2*n < p^(2*e)) :
    ¬ n.descFactorial (k+1) ∣ n.centralBinom := by
  intro hd
  have hterm : n-j ∣ n.descFactorial (k+1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  have hpd : p^e ∣ n.centralBinom := hpow.trans (hterm.trans hd)
  have hval := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp hpd
  obtain ⟨q,hq⟩ := hpow
  have hsplit : n = p^e*q+j := by omega
  have hlt := valuation_lt_of_offset hp (by omega) he hsplit (by omega) hbig
  omega
end Research.Erdos396


/-!
Additional research draft, NOT kernel checked in this run.
The preceding two lemmas are copied byte-for-byte from the verified source.
The threshold is an equivalent arithmetic reformulation, not a stronger sieve.
-/
namespace Research.Erdos396

theorem odd_prime_power_threshold_iff {p n e q j : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hn : n = p^e*q+j) (hj : 2*j < p) :
    p^(2*e) ≤ 2*n ↔ p^e+1 ≤ 2*q := by
  have hpp : p ≤ p^e := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos he
  have hodd : (p^e) % 2 = 1 :=
    Nat.odd_iff.mp ((hp.odd_of_ne_two hp2).pow)
  have hpows : p^(2*e) = p^e*p^e := by rw [two_mul, pow_add]
  have hn_eq : 2*n = p^e*(2*q)+2*j := by rw [hn]; ring
  constructor
  · intro hbig
    by_contra! hsmall
    have hq : 2*q+1 ≤ p^e := by omega
    have hm := Nat.mul_le_mul_left (p^e) hq
    rw [Nat.mul_add, mul_one] at hm
    rw [hpows, hn_eq] at hbig
    omega
  · intro hq
    have hm := Nat.mul_le_mul_left (p^e) (show p^e ≤ 2*q by omega)
    rw [hpows, hn_eq]
    omega

theorem odd_prime_power_offset_bound {p n e k j : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : k < n)
    (he : 0 < e) (hj : j ≤ k) (hpk : 2*k < p)
    (hpow : p^e ∣ n-j) (hd : n.descFactorial (k+1) ∣ n.centralBinom) :
    p^e*(p^e+1) ≤ 2*(n-j) := by
  have hweak : p^(2*e) ≤ 2*n := by
    by_contra! hbig
    exact (no_dvd_of_prime_power_offset hp hn he hj hpk hpow hbig) hd
  obtain ⟨q,hq⟩ := hpow
  have hsplit : n = p^e*q+j := by omega
  have hqbound := (odd_prime_power_threshold_iff hp hp2 he hsplit
    (show 2*j < p by omega)).mp hweak
  calc
    p^e*(p^e+1) ≤ p^e*(2*q) := Nat.mul_le_mul_left _ hqbound
    _ = 2*(n-j) := by rw [hq]; ring

end Research.Erdos396

example : ∀ {p n e k j : ℕ}, p.Prime → p ≠ 2 → k < n →
    0 < e → j ≤ k → 2*k < p → p^e ∣ n-j →
    n.descFactorial (k+1) ∣ n.centralBinom →
    p^e*(p^e+1) ≤ 2*(n-j) := by
  intro p n e k j hp hp2 hn he hj hpk hpow hd
  exact _root_.Research.Erdos396.odd_prime_power_offset_bound hp hp2 hn he hj hpk hpow hd

#print axioms Research.Erdos396.odd_prime_power_threshold_iff
#print axioms Research.Erdos396.odd_prime_power_offset_bound
