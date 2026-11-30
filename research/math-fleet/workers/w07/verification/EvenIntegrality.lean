import CyclotomicBridge
import CyclotomicNumerator
import PrimorialArithmetic
import SmallIndexTwo

/-!
# Integrality of the literal A086811 expression at every even n >= 2

This combines the same-repository cyclotomic coefficient/divisor pairing with
the concrete primorial and Bertrand hypotheses. There are no unproved pairing,
coefficient, or parity assumptions in the conclusion. The endpoint n = 2 is
computed separately by SmallIndexTwo; nonnegativity for general n is not part
of this theorem.
-/

open scoped BigOperators

namespace OMA.Research.A086811

theorem cyclotomic_numerator_even_of_even_ge_four {n q : ℕ}
    (hn : 4 ≤ n) (he : Even n) (hq : q.Prime) (hnq : n < q) :
    (2 : ℤ) ∣ weightedNumerator (n * primorial n) (cyclotomicPair n q) := by
  have htwo : 2 ∣ n := by
    obtain ⟨k, hk⟩ := he
    exact ⟨k, by omega⟩
  obtain ⟨p, hp, hp2, hpM, hsquare, hgap, hfour, hM, hqM⟩ :=
    exists_even_scaledIndex_pairing_parameters hn htwo hq hnq
  have hpOdd : Odd p := hp.odd_of_ne_two hp2
  simpa only [weightedNumerator, cyclotomicPair] using
    _root_.OMA.Research.A086811.NumeratorParity.two_dvd_cyclotomic_numerator
      hM hfour hp hpOdd hpM hsquare hq hqM hgap hnq

theorem scaledCyclotomic_is_int_of_even_ge_four {n q : ℕ}
    (hn : 4 ≤ n) (he : Even n) (hq : q.Prime) (hnq : n < q) :
    ∃ z : ℤ, scaledCyclotomic n q = (z : ℚ) := by
  exact scaledCyclotomic_is_int_of_even_numerator n q
    (cyclotomic_numerator_even_of_even_ge_four hn he hq hnq)

/-- Every even index in the literal catalogue domain has an integer value. -/
theorem scaledCyclotomic_is_int_of_even {n q : ℕ}
    (hn : 2 ≤ n) (he : Even n) (hq : q.Prime) (hnq : n < q) :
    ∃ z : ℤ, scaledCyclotomic n q = (z : ℚ) := by
  by_cases htwo : n = 2
  · subst n
    exact scaledCyclotomic_two_is_int hq hnq
  · have hn4 : 4 ≤ n := by
      obtain ⟨k, hk⟩ := he
      omega
    exact scaledCyclotomic_is_int_of_even_ge_four hn4 he hq hnq

end OMA.Research.A086811
