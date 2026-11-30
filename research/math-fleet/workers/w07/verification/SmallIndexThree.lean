import CyclotomicBridge
import TruncatedCyclotomicPair
import PrimorialArithmetic

/-!
# The exact n = 3 endpoint of the A086811 formula

For every prime q > 3 the exact scaled expression is 6. The proof computes
the six divisor coefficient pairs symbolically for arbitrary q, using explicit
reciprocal prefixes and the prime expansion identity. No finite list of q is
used. This supplies the one odd endpoint below the n >= 5 prime-support proof.

Separate draft, pending native Lean compilation. Public API documentation:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Cyclotomic/Expand.html
-/

open Polynomial
open scoped BigOperators

namespace OMA.Research.A086811

open Truncated

theorem cyclotomic_prime_coeff_three {q : ℕ} (hq : q.Prime) (h3q : 3 < q) :
    (Polynomial.cyclotomic q ℤ).coeff 3 = 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  rw [Polynomial.cyclotomic_prime ℤ q, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow, Finset.mem_range, h3q]

theorem cyclotomic_nine_int :
    Polynomial.cyclotomic 9 ℤ = (Polynomial.X : ℤ[X]) ^ 6 + Polynomial.X ^ 3 + 1 := by
  calc
    Polynomial.cyclotomic 9 ℤ =
        Polynomial.expand ℤ 3 (Polynomial.cyclotomic 3 ℤ) := by
      symm
      exact Polynomial.cyclotomic_expand_eq_cyclotomic
        (by decide : Nat.Prime 3) (by decide : (3 : ℕ) ∣ 3) ℤ
    _ = (Polynomial.X : ℤ[X]) ^ 6 + Polynomial.X ^ 3 + 1 := by
      rw [Polynomial.cyclotomic_three]
      simp only [map_add, map_pow, Polynomial.expand_X, map_one]
      ring

theorem cyclotomic_eighteen_int :
    Polynomial.cyclotomic 18 ℤ = (Polynomial.X : ℤ[X]) ^ 6 - Polynomial.X ^ 3 + 1 := by
  calc
    Polynomial.cyclotomic 18 ℤ =
        Polynomial.expand ℤ 3 (Polynomial.cyclotomic 6 ℤ) := by
      symm
      exact Polynomial.cyclotomic_expand_eq_cyclotomic
        (by decide : Nat.Prime 3) (by decide : (3 : ℕ) ∣ 6) ℤ
    _ = (Polynomial.X : ℤ[X]) ^ 6 - Polynomial.X ^ 3 + 1 := by
      rw [Polynomial.cyclotomic_six]
      simp only [map_add, map_sub, map_pow, Polynomial.expand_X, map_one]
      ring

/-- A verified reciprocal prefix of Phi_d gives the degree-three coefficient
of Phi_(dq) for every prime q above that degree. -/
theorem cyclotomic_mul_prime_coeff_three_of_prefix {d q : ℕ}
    (hq : q.Prime) (h3q : 3 < q) (hd : 1 < d) (hqd : ¬ q ∣ d)
    (r : ℤ[X]) (hr : CoeffEqThrough 3 (Polynomial.cyclotomic d ℤ * r) 1) :
    (Polynomial.cyclotomic (d * q) ℤ).coeff 3 = r.coeff 3 := by
  have hba : CoeffEqThrough 3
      (Polynomial.cyclotomic (d * q) ℤ * Polynomial.cyclotomic d ℤ) 1 := by
    rw [← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq hqd ℤ]
    exact expand_coeffEqThrough_one hq.pos (Polynomial.cyclotomic_coeff_zero ℤ hd) h3q
  exact CoeffEqThrough.inverse_unique hba hr 3 (by decide : (3 : ℕ) ≤ 3)

/-- The actual six coefficient pairs at M(3)=18, in increasing divisor order. -/
theorem cyclotomicPair_three_table {q : ℕ} (hq : q.Prime) (h3q : 3 < q) :
    cyclotomicPair 3 q 1 = 1 ∧ cyclotomicPair 3 q 2 = -1 ∧
      cyclotomicPair 3 q 3 = 1 ∧ cyclotomicPair 3 q 6 = -1 ∧
      cyclotomicPair 3 q 9 = 0 ∧ cyclotomicPair 3 q 18 = 0 := by
  have hM : 3 * primorial 3 = 18 := by norm_num
  have hq18 : ¬ q ∣ 18 := by
    have h := large_prime_not_dvd_scaledIndex (by decide : 0 < (3 : ℕ)) hq h3q
    rw [hM] at h
    exact h
  have hqnot : ∀ d : ℕ, d ∣ 18 → ¬ q ∣ d := by
    intro d hd hqd
    exact hq18 (hqd.trans hd)
  have h2 : (Polynomial.cyclotomic (2 * q) ℤ).coeff 3 = -1 := by
    have hr : CoeffEqThrough 3
        (Polynomial.cyclotomic 2 ℤ *
          (1 - (Polynomial.X : ℤ[X]) + Polynomial.X ^ 2 - Polynomial.X ^ 3)) 1 := by
      rw [Polynomial.cyclotomic_two]
      have hprod : ((Polynomial.X : ℤ[X]) + 1) *
          (1 - Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3) =
          1 - Polynomial.X ^ 4 := by ring
      rw [hprod]
      intro k hk
      have hk4 : k ≠ 4 := by omega
      simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hk4, Ne.symm hk4]
    have h := cyclotomic_mul_prime_coeff_three_of_prefix hq h3q
      (by decide : 1 < (2 : ℕ)) (hqnot 2 (by decide)) _ hr
    simpa [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_one] using h
  have h3 : (Polynomial.cyclotomic (3 * q) ℤ).coeff 3 = 1 := by
    have hr : CoeffEqThrough 3
        (Polynomial.cyclotomic 3 ℤ *
          (1 - (Polynomial.X : ℤ[X]) + Polynomial.X ^ 3)) 1 := by
      rw [Polynomial.cyclotomic_three]
      have hprod : ((Polynomial.X : ℤ[X]) ^ 2 + Polynomial.X + 1) *
          (1 - Polynomial.X + Polynomial.X ^ 3) =
          1 + Polynomial.X ^ 4 + Polynomial.X ^ 5 := by ring
      rw [hprod]
      intro k hk
      have hk4 : k ≠ 4 := by omega
      have hk5 : k ≠ 5 := by omega
      simp [Polynomial.coeff_add, Polynomial.coeff_X_pow,
        hk4, Ne.symm hk4, hk5, Ne.symm hk5]
    have h := cyclotomic_mul_prime_coeff_three_of_prefix hq h3q
      (by decide : 1 < (3 : ℕ)) (hqnot 3 (by decide)) _ hr
    simpa [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_one] using h
  have h6 : (Polynomial.cyclotomic (6 * q) ℤ).coeff 3 = -1 := by
    have hr : CoeffEqThrough 3
        (Polynomial.cyclotomic 6 ℤ *
          (1 + (Polynomial.X : ℤ[X]) - Polynomial.X ^ 3)) 1 := by
      rw [Polynomial.cyclotomic_six]
      have hprod : ((Polynomial.X : ℤ[X]) ^ 2 - Polynomial.X + 1) *
          (1 + Polynomial.X - Polynomial.X ^ 3) =
          1 + Polynomial.X ^ 4 - Polynomial.X ^ 5 := by ring
      rw [hprod]
      intro k hk
      have hk4 : k ≠ 4 := by omega
      have hk5 : k ≠ 5 := by omega
      simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        hk4, Ne.symm hk4, hk5, Ne.symm hk5]
    have h := cyclotomic_mul_prime_coeff_three_of_prefix hq h3q
      (by decide : 1 < (6 : ℕ)) (hqnot 6 (by decide)) _ hr
    simpa [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_one] using h
  have h9 : (Polynomial.cyclotomic (9 * q) ℤ).coeff 3 = -1 := by
    have hr : CoeffEqThrough 3
        (Polynomial.cyclotomic 9 ℤ * (1 - (Polynomial.X : ℤ[X]) ^ 3)) 1 := by
      rw [cyclotomic_nine_int]
      have hprod : ((Polynomial.X : ℤ[X]) ^ 6 + Polynomial.X ^ 3 + 1) *
          (1 - Polynomial.X ^ 3) = 1 - Polynomial.X ^ 9 := by ring
      rw [hprod]
      intro k hk
      have hk9 : k ≠ 9 := by omega
      simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hk9, Ne.symm hk9]
    have h := cyclotomic_mul_prime_coeff_three_of_prefix hq h3q
      (by decide : 1 < (9 : ℕ)) (hqnot 9 (by decide)) _ hr
    simpa [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one] using h
  have h18 : (Polynomial.cyclotomic (18 * q) ℤ).coeff 3 = 1 := by
    have hr : CoeffEqThrough 3
        (Polynomial.cyclotomic 18 ℤ * (1 + (Polynomial.X : ℤ[X]) ^ 3)) 1 := by
      rw [cyclotomic_eighteen_int]
      have hprod : ((Polynomial.X : ℤ[X]) ^ 6 - Polynomial.X ^ 3 + 1) *
          (1 + Polynomial.X ^ 3) = 1 + Polynomial.X ^ 9 := by ring
      rw [hprod]
      intro k hk
      have hk9 : k ≠ 9 := by omega
      simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, hk9, Ne.symm hk9]
    have h := cyclotomic_mul_prime_coeff_three_of_prefix hq h3q
      (by decide : 1 < (18 : ℕ)) (hqnot 18 (by decide)) _ hr
    simpa [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cyclotomicPair, cyclotomic_prime_coeff_three hq h3q,
      Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
  · simp [cyclotomicPair, h2, Polynomial.coeff_add, Polynomial.coeff_X,
      Polynomial.coeff_one]
  · simp [cyclotomicPair, h3, Polynomial.coeff_add, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [cyclotomicPair, h6, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [cyclotomicPair, cyclotomic_nine_int, h9, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [cyclotomicPair, cyclotomic_eighteen_int, h18, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]

/-- The complete exact value at the remaining small odd index. -/
theorem scaledCyclotomic_three {q : ℕ} (hq : q.Prime) (h3q : 3 < q) :
    scaledCyclotomic 3 q = 6 := by
  obtain ⟨h1, h2, h3, h6, h9, h18⟩ := cyclotomicPair_three_table hq h3q
  have hdiv : (18 : ℕ).divisors = {1, 2, 3, 6, 9, 18} := by decide
  have hN : weightedNumerator 18 (cyclotomicPair 3 q) = (12 : ℤ) := by
    norm_num [weightedNumerator, hdiv, h1, h2, h3, h6, h9, h18]
  have hM : 3 * primorial 3 = 18 := by norm_num
  have htwice := two_mul_scaledCyclotomic 3 q
  rw [hM, hN] at htwice
  norm_num at htwice
  linarith

theorem scaledCyclotomic_three_is_int {q : ℕ} (hq : q.Prime) (h3q : 3 < q) :
    ∃ z : ℤ, scaledCyclotomic 3 q = (z : ℚ) := by
  refine ⟨6, ?_⟩
  simpa using scaledCyclotomic_three hq h3q

theorem scaledCyclotomic_three_nonneg {q : ℕ} (hq : q.Prime) (h3q : 3 < q) :
    0 ≤ scaledCyclotomic 3 q := by
  rw [scaledCyclotomic_three hq h3q]
  norm_num

end OMA.Research.A086811
