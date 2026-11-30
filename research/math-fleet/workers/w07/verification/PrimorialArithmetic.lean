import Mathlib

/-!
# Arithmetic parameters for the even-index coefficient pairing

These lemmas specialize Bertrand and primorial arithmetic to the literal
catalogue index n * primorial n. They supply the currently separate coefficient
and divisor-pairing argument with an auxiliary prime for every even n >= 4.
The endpoint n = 2 is intentionally separate.
-/

namespace OMA.Research.A086811

theorem scaledIndex_pos (n : ℕ) (hn : 0 < n) :
    0 < n * primorial n :=
  Nat.mul_pos hn (primorial_pos n)

theorem large_prime_not_dvd_scaledIndex {n q : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hnq : n < q) :
    ¬ q ∣ n * primorial n := by
  intro h
  rcases hq.dvd_mul.mp h with h | h
  · exact (not_le_of_gt hnq) (Nat.le_of_dvd hn h)
  · exact (not_le_of_gt hnq) (hq.dvd_primorial_iff.mp h)

theorem four_dvd_scaledIndex {n : ℕ} (hn : 2 ≤ n) (he : 2 ∣ n) :
    4 ∣ n * primorial n := by
  have hprim : 2 ∣ primorial n := Nat.prime_two.dvd_primorial_iff.mpr hn
  simpa using Nat.mul_dvd_mul he hprim

theorem prime_square_not_dvd_scaledIndex {n p : ℕ}
    (hp : p.Prime) (hpn : ¬ p ∣ n) :
    ¬ p ^ 2 ∣ n * primorial n := by
  have hn0 : n ≠ 0 := by
    intro hn
    subst n
    exact hpn (dvd_zero p)
  have hfacn : n.factorization p = 0 := by
    by_contra h
    exact hpn (Nat.dvd_of_factorization_pos h)
  have hfac : (n * primorial n).factorization p = (primorial n).factorization p := by
    rw [Nat.factorization_mul hn0 (primorial_ne_zero n), Finsupp.add_apply,
      hfacn, zero_add]
  have hbound : (primorial n).factorization p ≤ 1 :=
    Squarefree.natFactorization_le_one p (squarefree_primorial n)
  intro h
  have htwo : 2 ≤ (n * primorial n).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hn0 (primorial_ne_zero n))).mp h
  omega

theorem exists_bertrand_prime_for_even {n : ℕ} (hn : 4 ≤ n) (he : 2 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ n ∧ n < 2 * p ∧ ¬ p ∣ n := by
  obtain ⟨p, hp, hhalf, hupper⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpn : p ≤ n := by omega
  have hp2 : p ≠ 2 := by omega
  have hlt : p < n := by
    by_contra h
    have hEq : p = n := by omega
    have hpdiv : 2 ∣ p := by simpa only [hEq] using he
    rcases hp.eq_one_or_self_of_dvd 2 hpdiv with htwo | htwo <;> omega
  have hnot : ¬ p ∣ n := by
    rintro ⟨k, hk⟩
    have hk2 : 2 ≤ k := by
      by_contra h
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl
      · simp only [Nat.mul_zero] at hk
        omega
      · simp only [Nat.mul_one] at hk
        omega
    have hmult := Nat.mul_le_mul_left p hk2
    omega
  exact ⟨p, hp, hp2, hpn, by omega, hnot⟩

/-- All numerical hypotheses for a squarefree-prime divisor toggle at even n. -/
theorem exists_even_scaledIndex_pairing_parameters {n q : ℕ}
    (hn : 4 ≤ n) (he : 2 ∣ n) (hq : q.Prime) (hnq : n < q) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n * primorial n ∧
      ¬ p ^ 2 ∣ n * primorial n ∧ n < 2 * p ∧
      4 ∣ n * primorial n ∧ 0 < n * primorial n ∧ ¬ q ∣ n * primorial n := by
  obtain ⟨p, hp, hp2, hpn, hhalf, hnot⟩ := exists_bertrand_prime_for_even hn he
  have hprim : p ∣ primorial n := hp.dvd_primorial_iff.mpr hpn
  have hdvd : p ∣ n * primorial n := by
    obtain ⟨k, hk⟩ := hprim
    refine ⟨n * k, ?_⟩
    rw [hk]
    ring
  exact ⟨p, hp, hp2, hdvd, prime_square_not_dvd_scaledIndex hp hnot, hhalf,
    four_dvd_scaledIndex (by omega) he, scaledIndex_pos n (by omega),
    large_prime_not_dvd_scaledIndex (by omega) hq hnq⟩

end OMA.Research.A086811
