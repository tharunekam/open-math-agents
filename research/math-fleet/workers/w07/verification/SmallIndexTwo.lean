import CyclotomicBridge
import TruncatedCyclotomicPair

/-!
# The exact n = 2 endpoint of the A086811 formula

For every prime q > 2, the catalogue expression has value 3. This is a
symbolic argument for arbitrary q; no list of primes is tested.

Ordinary proof: M(2) = 4, with divisors 1, 2, 4. The geometric-sum formula
gives [X^2] Phi_q = 1. The prime expansion identity gives, through degree 2,
  Phi_2 Phi_(2q) = 1,  Phi_4 Phi_(4q) = 1.
Since Phi_2 = 1 + X and Phi_4 = 1 + X^2, their reciprocal prefixes are
1 - X + X^2 and 1 - X^2. Thus the three coefficient pairs are 1, 1, 0,
the integer weighted numerator is 4*1 + 2*1 + 1*0 = 6, and b = 3.

The draft reuses the finite inverse-uniqueness and prime-expansion bridge
from TruncatedCyclotomicPair.lean. It does not alter the catalogue statement.
Status at authoring: awaiting the parent's pinned native Lean compiler run.

Public API references (documentation, not a second project repository):
https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Expand.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Primorial.html
-/

open Polynomial
open scoped BigOperators

namespace OMA.Research.A086811

open Truncated

/-- The degree-two coefficient of a prime cyclotomic above degree two. -/
theorem cyclotomic_prime_coeff_two {q : ℕ} (hq : q.Prime) (h2q : 2 < q) :
    (Polynomial.cyclotomic q ℤ).coeff 2 = 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  rw [Polynomial.cyclotomic_prime ℤ q, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow, Finset.mem_range, h2q]

/-- An explicit polynomial identity, obtained from prime expansion. -/
theorem cyclotomic_four_int :
    Polynomial.cyclotomic 4 ℤ = (Polynomial.X : ℤ[X]) ^ 2 + 1 := by
  calc
    Polynomial.cyclotomic 4 ℤ =
        Polynomial.expand ℤ 2 (Polynomial.cyclotomic 2 ℤ) := by
      symm
      exact Polynomial.cyclotomic_expand_eq_cyclotomic
        Nat.prime_two (by decide : (2 : ℕ) ∣ 2) ℤ
    _ = (Polynomial.X : ℤ[X]) ^ 2 + 1 := by simp

/-- The reciprocal prefix of Phi_2 determines the coefficient at 2q. -/
theorem cyclotomic_two_mul_prime_coeff_two {q : ℕ}
    (hq : q.Prime) (h2q : 2 < q) :
    (Polynomial.cyclotomic (2 * q) ℤ).coeff 2 = 1 := by
  have hqd : ¬ q ∣ 2 := by
    intro h
    exact (not_le_of_gt h2q) (Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h)
  have hba : CoeffEqThrough 2
      (Polynomial.cyclotomic (2 * q) ℤ * Polynomial.cyclotomic 2 ℤ) 1 := by
    rw [← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq hqd ℤ]
    exact expand_coeffEqThrough_one hq.pos (by simp) h2q
  have hac : CoeffEqThrough 2
      (Polynomial.cyclotomic 2 ℤ * (1 - (Polynomial.X : ℤ[X]) + Polynomial.X ^ 2)) 1 := by
    rw [Polynomial.cyclotomic_two]
    have hprod : ((Polynomial.X : ℤ[X]) + 1) * (1 - Polynomial.X + Polynomial.X ^ 2) =
        1 + Polynomial.X ^ 3 := by ring
    rw [hprod]
    intro k hk
    have hk3 : k ≠ 3 := by omega
    simp [Polynomial.coeff_add, Polynomial.coeff_X_pow, hk3]
  have hinv := CoeffEqThrough.inverse_unique hba hac
  simpa [Polynomial.coeff_one, Polynomial.coeff_X] using
    hinv 2 (by decide : (2 : ℕ) ≤ 2)

/-- The reciprocal prefix of Phi_4 determines the coefficient at 4q. -/
theorem cyclotomic_four_mul_prime_coeff_two {q : ℕ}
    (hq : q.Prime) (h2q : 2 < q) :
    (Polynomial.cyclotomic (4 * q) ℤ).coeff 2 = -1 := by
  have hq2 : ¬ q ∣ 2 := by
    intro h
    exact (not_le_of_gt h2q) (Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h)
  have hqd : ¬ q ∣ 4 := by
    intro h
    rcases hq.dvd_mul.mp (show q ∣ 2 * 2 from h) with h | h
    · exact hq2 h
    · exact hq2 h
  have hba : CoeffEqThrough 2
      (Polynomial.cyclotomic (4 * q) ℤ * Polynomial.cyclotomic 4 ℤ) 1 := by
    rw [← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq hqd ℤ]
    exact expand_coeffEqThrough_one hq.pos (by simp [cyclotomic_four_int]) h2q
  have hac : CoeffEqThrough 2
      (Polynomial.cyclotomic 4 ℤ * (1 - (Polynomial.X : ℤ[X]) ^ 2)) 1 := by
    rw [cyclotomic_four_int]
    have hprod : ((Polynomial.X : ℤ[X]) ^ 2 + 1) * (1 - Polynomial.X ^ 2) =
        1 - Polynomial.X ^ 4 := by ring
    rw [hprod]
    intro k hk
    have hk4 : k ≠ 4 := by omega
    simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hk4]
  have hinv := CoeffEqThrough.inverse_unique hba hac
  simpa [Polynomial.coeff_one, Polynomial.coeff_X] using
    hinv 2 (by decide : (2 : ℕ) ≤ 2)

/-- The complete coefficient-pair table for the divisors of M(2) = 4. -/
theorem cyclotomicPair_two_table {q : ℕ} (hq : q.Prime) (h2q : 2 < q) :
    cyclotomicPair 2 q 1 = 1 ∧
      cyclotomicPair 2 q 2 = 1 ∧ cyclotomicPair 2 q 4 = 0 := by
  constructor
  · simp [cyclotomicPair, cyclotomic_prime_coeff_two hq h2q,
      Polynomial.coeff_one, Polynomial.coeff_X]
  constructor
  · simp [cyclotomicPair, cyclotomic_two_mul_prime_coeff_two hq h2q,
      Polynomial.coeff_one, Polynomial.coeff_X]
  · simp [cyclotomicPair, cyclotomic_four_int, Polynomial.coeff_one, Polynomial.coeff_X,
      cyclotomic_four_mul_prime_coeff_two hq h2q]

/-- Exact closed value at the only even boundary below the Bertrand argument. -/
theorem scaledCyclotomic_two {q : ℕ} (hq : q.Prime) (h2q : 2 < q) :
    scaledCyclotomic 2 q = 3 := by
  obtain ⟨h1, h2, h4⟩ := cyclotomicPair_two_table hq h2q
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have hN : weightedNumerator 4 (cyclotomicPair 2 q) = (6 : ℤ) := by
    norm_num [weightedNumerator, hdiv, h1, h2, h4]
  have hM : 2 * primorial 2 = 4 := by norm_num
  have htwice := two_mul_scaledCyclotomic 2 q
  rw [hM, hN] at htwice
  norm_num at htwice
  linarith

/-- Integrality at n = 2, with its explicit witness. -/
theorem scaledCyclotomic_two_is_int {q : ℕ} (hq : q.Prime) (h2q : 2 < q) :
    ∃ z : ℤ, scaledCyclotomic 2 q = (z : ℚ) := by
  refine ⟨3, ?_⟩
  simpa using scaledCyclotomic_two hq h2q

/-- The boundary value also satisfies the sign conjunct. -/
theorem scaledCyclotomic_two_nonneg {q : ℕ} (hq : q.Prime) (h2q : 2 < q) :
    0 ≤ scaledCyclotomic 2 q := by
  rw [scaledCyclotomic_two hq h2q]
  norm_num

end OMA.Research.A086811
