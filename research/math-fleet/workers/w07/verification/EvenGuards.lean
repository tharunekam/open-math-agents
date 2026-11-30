import ExtensionGuards
import PrimeAvoidance
import PrimorialArithmetic
import TruncatedCyclotomicPair
import DivisorPairing
import CyclotomicNumerator
import SmallIndexTwo
import EvenIntegrality

open scoped BigOperators

/-! Root-qualified guards for the complete even-index integrality assertion and
the independent arithmetic support. No sign assertion is included for general n. -/

example {ι : Type*} (n : ℕ) (hn : 5 ≤ n) (J : Finset ι) (t m : ι → ℕ)
    (hpos : ∀ j ∈ J, 0 < t j) (hm : ∀ j ∈ J, 1 ≤ m j)
    (hweighted : (∑ j ∈ J, m j * t j) ≤ n) :
    ∃ p ∈ _root_.OMA.Research.A086811.oddPrimesUpTo n,
      ∀ j ∈ J, ¬ p ∣ t j :=
  _root_.OMA.Research.A086811.exists_odd_prime_avoiding_weighted_support
    n hn J t m hpos hm hweighted

example {n q : ℕ} (hn : 4 ≤ n) (he : 2 ∣ n) (hq : q.Prime) (hnq : n < q) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n * primorial n ∧
      ¬ p ^ 2 ∣ n * primorial n ∧ n < 2 * p ∧
      4 ∣ n * primorial n ∧ 0 < n * primorial n ∧ ¬ q ∣ n * primorial n :=
  _root_.OMA.Research.A086811.exists_even_scaledIndex_pairing_parameters hn he hq hnq

example {M n ell q : ℕ} (hM : 0 < M) (hfour : 4 ∣ M)
    (hell : ell.Prime) (hellOdd : Odd ell) (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M)
    (hq : q.Prime) (hqM : ¬ q ∣ M) (hnell : n < 2 * ell) (hnq : n < q) :
    (2 : ℤ) ∣ ∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n) :=
  _root_.OMA.Research.A086811.NumeratorParity.two_dvd_cyclotomic_numerator
    hM hfour hell hellOdd hellM hsquare hq hqM hnell hnq

example {q : ℕ} (hq : q.Prime) (h2q : 2 < q) :
    _root_.OMA.Research.A086811.scaledCyclotomic 2 q = 3 :=
  _root_.OMA.Research.A086811.scaledCyclotomic_two hq h2q

example : ∀ n q : ℕ, 4 ≤ n → Even n → q.Prime → n < q →
    ∃ z : ℤ,
      ((n * primorial n : ℕ) : ℚ) * ∑ d ∈ (n * primorial n).divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) = (z : ℚ) := by
  intro n q hn he hq hnq
  exact _root_.OMA.Research.A086811.scaledCyclotomic_is_int_of_even_ge_four hn he hq hnq

/-- Literal catalogue-formula guard for every even index in its n >= 2 domain.
There are no coefficient, pairing, divisibility, or auxiliary-prime assumptions. -/
example : ∀ n q : ℕ, 2 ≤ n → Even n → q.Prime → n < q →
    ∃ z : ℤ,
      ((n * primorial n : ℕ) : ℚ) * ∑ d ∈ (n * primorial n).divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) = (z : ℚ) := by
  intro n q hn he hq hnq
  exact _root_.OMA.Research.A086811.scaledCyclotomic_is_int_of_even hn he hq hnq
