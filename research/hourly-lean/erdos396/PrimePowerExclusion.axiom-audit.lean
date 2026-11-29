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


-- Independently audit each final helper declaration.
#print axioms Research.Erdos396.valuation_lt_of_offset
#print axioms Research.Erdos396.no_dvd_of_prime_power_offset

-- Exact statement guards for the recovered draft's two target propositions.
example {p n e q j : ℕ} (hp : p.Prime)
    (hnpos : 0 < n) (he : 0 < e) (hn : n = p^e*q+j)
    (hj : 2*j < p) (hbig : 2*n < p^(2*e)) :
    n.centralBinom.factorization p < e :=
  Research.Erdos396.valuation_lt_of_offset hp hnpos he hn hj hbig

example {p n e k j : ℕ} (hp : p.Prime)
    (hn : k < n) (he : 0 < e) (hj : j ≤ k) (hpk : 2*k < p)
    (hpow : p^e ∣ n-j) (hbig : 2*n < p^(2*e)) :
    ¬ n.descFactorial (k+1) ∣ n.centralBinom :=
  Research.Erdos396.no_dvd_of_prime_power_offset hp hn he hj hpk hpow hbig
