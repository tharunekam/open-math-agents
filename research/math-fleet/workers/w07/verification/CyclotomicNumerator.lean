import ParityPairing
import TruncatedCyclotomicPair
import DivisorPairing

/-!
# Generic conditional cyclotomic numerator parity

This proof combines the exact coefficient and divisor helpers. The numerical
input `M` is general: no primorial identity or choice of a Bertrand prime is
assumed to have been formalized here. The conclusion is integer numerator
parity, with no rational normalization or sign assertion.
-/

open scoped BigOperators

namespace OMA.Research.A086811.NumeratorParity

/-- On the concrete representatives, arithmetic membership supplies every
index/divisibility hypothesis needed by the cyclotomic coefficient bridge. -/
theorem coefficient_pair_eq_on_representatives {M n ell q d : ℕ}
    (hfour : 4 ∣ M) (hell : Nat.Prime ell) (hellM : ell ∣ M)
    (hq : Nat.Prime q) (hqM : ¬ q ∣ M)
    (hnell : n < 2 * ell) (hnq : n < q)
    (hd : d ∈ _root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell) :
    (Polynomial.cyclotomic d ℤ).coeff n + (Polynomial.cyclotomic (d * q) ℤ).coeff n =
      (Polynomial.cyclotomic (d * ell) ℤ).coeff n +
        (Polynomial.cyclotomic (d * ell * q) ℤ).coeff n := by
  obtain ⟨hdone, hdFour⟩ :=
    _root_.OMA.Research.A086811.DivisorPairing.representative_cyclotomic_index hfour hd
  have helld : ¬ ell ∣ d :=
    (_root_.OMA.Research.A086811.DivisorPairing.mem_oddWeightRepresentatives.mp hd).2.2
  have hdell : d * ell ∣ M := Nat.dvd_of_mem_divisors
    (_root_.OMA.Research.A086811.DivisorPairing.mul_mem_divisors_of_mem_representatives
      hell hellM hd)
  have hqdell : ¬ q ∣ d * ell := fun h => hqM (h.trans hdell)
  exact _root_.OMA.Research.A086811.Truncated.cyclotomic_pair_coeff_eq
    (R := ℤ) hdone hdFour hell hq helld hqdell hnell hnq

/-- Under the actual numerical pairing hypotheses, the full integer
cyclotomic numerator is even. All finite-set, weight, and coefficient inputs
of the generic parity helper are proved by the combined modules. -/
theorem two_dvd_cyclotomic_numerator {M n ell q : ℕ}
    (hM : 0 < M) (hfour : 4 ∣ M)
    (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M)
    (hq : Nat.Prime q) (hqM : ¬ q ∣ M)
    (hnell : n < 2 * ell) (hnq : n < q) :
    (2 : ℤ) ∣ ∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n) := by
  let c : ℕ → ℤ := fun d =>
    (Polynomial.cyclotomic d ℤ).coeff n + (Polynomial.cyclotomic (d * q) ℤ).coeff n
  obtain ⟨hcover, hrest_disjoint, hinj, hpair_disjoint, heven, hweights⟩ :=
    _root_.OMA.Research.A086811.DivisorPairing.divisor_pairing_data
      hM hell hellOdd hellM hsquare
  have hcoeffs :
      ∀ d ∈ _root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell,
        (2 : ℤ) ∣ c (d * ell) - c d := by
    intro d hd
    have hpair : c d = c (d * ell) := by
      simpa only [c] using
        coefficient_pair_eq_on_representatives hfour hell hellM hq hqM hnell hnq hd
    rw [← hpair, sub_self]
    exact dvd_zero 2
  simpa only [_root_.OMA.Research.A086811.DivisorPairing.quotientWeight, c] using
    _root_.OMA.Research.A086811.two_dvd_weighted_sum_of_pairing
      M.divisors
      (_root_.OMA.Research.A086811.DivisorPairing.evenWeightDivisors M)
      (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell)
      (fun d => d * ell)
      (_root_.OMA.Research.A086811.DivisorPairing.quotientWeight M)
      c hcover hrest_disjoint hinj hpair_disjoint heven hweights hcoeffs

end OMA.Research.A086811.NumeratorParity
