import CyclotomicPartitionBridge
import EulerPartitionParity
import EvenIntegrality
import SmallIndexThree

/-!
# Integrality of the literal A086811 expression at every index n >= 2

The actual cyclotomic coefficient expansion discharges the explicit finite
Euler-model hypothesis. The raw-support prime toggle proves its parity for
n >= 5, and the exact small-index results cover 2, 3 and 4.

This assembles the integrality conjunct only. General nonnegativity is not
asserted. The ordinary all-index result is known mathematics; this file is a
formalization candidate, not an originality claim or catalogue acceptance.

Complete draft proof scripts; native compilation and declaration audit are pending.
-/

namespace OMA.Research.A086811

/-- The exact coefficient identity completes the partition argument above the
small-index boundary. No coefficient or pairing hypothesis remains. -/
theorem scaledCyclotomic_is_int_ge_five {n q : ℕ}
    (hn : 5 ≤ n) (hq : q.Prime) (hnq : n < q) :
    ∃ z : ℤ, scaledCyclotomic n q = (z : ℚ) := by
  apply scaledCyclotomic_is_int_of_finiteEuler_expansion n q hn
  intro d hd
  have hdM : d ∈ (n * primorial n).divisors := (Finset.mem_filter.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hdM
  have hqM : ¬ q ∣ n * primorial n :=
    large_prime_not_dvd_scaledIndex (by omega) hq hnq
  have hqd : ¬ q ∣ d := fun h => hqM (h.trans (Nat.dvd_of_mem_divisors hdM))
  simpa only [finiteEulerPairCoefficient] using
    cyclotomicPair_eq_finiteEulerPair (by omega : 2 ≤ n) hdpos hq hnq hqd

/-- Every allowed index and every allowed prime yield an integer value of the
literal catalogue expression. Nonnegativity is a separate obligation. -/
theorem scaledCyclotomic_is_int {n q : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hnq : n < q) :
    ∃ z : ℤ, scaledCyclotomic n q = (z : ℚ) := by
  by_cases hn5 : 5 ≤ n
  · exact scaledCyclotomic_is_int_ge_five hn5 hq hnq
  · have hcases : n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact scaledCyclotomic_two_is_int hq hnq
    · exact scaledCyclotomic_three_is_int hq hnq
    · exact scaledCyclotomic_is_int_of_even (by decide : 2 ≤ (4 : ℕ))
        (by decide : Even (4 : ℕ)) hq hnq

end OMA.Research.A086811
