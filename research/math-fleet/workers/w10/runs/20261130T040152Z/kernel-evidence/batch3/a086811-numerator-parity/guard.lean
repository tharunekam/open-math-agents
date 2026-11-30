/- Append this fragment to the frozen Mathlib-only assembled source. -/

open scoped BigOperators

namespace OMA.Research.A086811.NumeratorParity.Guards

theorem representative_coefficients {M n ell q d : ℕ}
    (hfour : 4 ∣ M) (hell : Nat.Prime ell) (hellM : ell ∣ M)
    (hq : Nat.Prime q) (hqM : ¬ q ∣ M)
    (hnell : n < 2 * ell) (hnq : n < q)
    (hd : d ∈ _root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell) :
    (Polynomial.cyclotomic d ℤ).coeff n + (Polynomial.cyclotomic (d * q) ℤ).coeff n =
      (Polynomial.cyclotomic (d * ell) ℤ).coeff n +
        (Polynomial.cyclotomic (d * ell * q) ℤ).coeff n :=
  @_root_.OMA.Research.A086811.NumeratorParity.coefficient_pair_eq_on_representatives
    M n ell q d hfour hell hellM hq hqM hnell hnq hd

theorem integer_numerator_parity {M n ell q : ℕ}
    (hM : 0 < M) (hfour : 4 ∣ M)
    (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M)
    (hq : Nat.Prime q) (hqM : ¬ q ∣ M)
    (hnell : n < 2 * ell) (hnq : n < q) :
    (2 : ℤ) ∣ ∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      ((Polynomial.cyclotomic d ℤ).coeff n +
        (Polynomial.cyclotomic (d * q) ℤ).coeff n) :=
  @_root_.OMA.Research.A086811.NumeratorParity.two_dvd_cyclotomic_numerator
    M n ell q hM hfour hell hellOdd hellM hsquare hq hqM hnell hnq

end OMA.Research.A086811.NumeratorParity.Guards
