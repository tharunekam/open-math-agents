import Mathlib

namespace HourlyLean396

-- Candidate, not compiled in the hourly runtime.
private theorem shift_dvd_desc {p n k i : ℕ} (hi : i ≤ k) (hd : p ∣ n-i) :
    p ∣ n.descFactorial (k+1) := by
  induction k with
  | zero =>
    have h : i = 0 := by omega
    subst i
    simpa using hd
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases h : i = k+1
    · subst i
      exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

theorem no_large_prime_window {p n k i : ℕ} (hp : p.Prime) (hk : k<n) (hi : i≤k)
    (hd : p ∣ n-i) (hsmall : 2*i < p) (hlarge : 2*n < p^2) :
    ¬ n.descFactorial (k+1) ∣ n.centralBinom := by
  have hn : n = (n-i)+i := by omega
  have hmod : n % p = i := by
    calc
      n % p = ((n-i)+i)%p := congrArg (fun t : ℕ => t%p) hn
      _ = i := by
        simp only [Nat.add_mod (n-i) i p, Nat.mod_eq_zero_of_dvd hd,
          Nat.mod_eq_of_lt (show i<p by omega), zero_add]
  have hlog : Nat.log p (n+n) < 2 :=
    Nat.log_lt_of_lt_pow' (by decide) (by omega)
  have hset : Finset.Ico (1:ℕ) 2 = {1} := by decide
  have hv : n.centralBinom.factorization p = 0 := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog, hset]
    have hh : ¬ p ≤ i+i := by omega
    simp [hmod, hh]
  intro H
  have hdiv : p ∣ n.centralBinom := (shift_dvd_desc hi hd).trans H
  have hpos : 1 ≤ n.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp (by simpa using hdiv)
  omega

theorem excluded_interval {m k p n : ℕ} (hp : p.Prime)
    (hmn : m ≤ n) (hnm : n ≤ m+k) (hkn : k<n)
    (hd : p ∣ m) (hpgt : 2*k < p) (hsq : 2*(m+k) < p^2) :
    ¬ n.descFactorial (k+1) ∣ n.centralBinom := by
  apply no_large_prime_window (i := n-m) hp hkn (by omega)
  · simpa [show n-(n-m)=m by omega] using hd
  · omega
  · omega

end HourlyLean396
