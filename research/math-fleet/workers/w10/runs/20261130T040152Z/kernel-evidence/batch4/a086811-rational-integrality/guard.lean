/- Append this fragment to the exact standalone generic rational source. -/

open scoped BigOperators

namespace OMA.Research.A086811.RationalIntegrality.Guards

theorem rational_coefficient_cast (d n : ℕ) :
    (Polynomial.cyclotomic d ℚ).coeff n =
      (((Polynomial.cyclotomic d ℤ).coeff n : ℤ) : ℚ) :=
  @_root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_coeff_rat_eq_int_cast d n

theorem average_shape (M n q : ℕ) :
    (M : ℚ) * ∑ d ∈ M.divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) =
      _root_.OMA.Research.A086811.weightedAverage M
        (fun d => (Polynomial.cyclotomic d ℤ).coeff n +
          (Polynomial.cyclotomic (d * q) ℤ).coeff n) :=
  @_root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_average_eq_weightedAverage M n q

theorem generic_rational_integrality {M n ell q : ℕ}
    (hM : 0 < M) (hfour : 4 ∣ M)
    (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M)
    (hq : Nat.Prime q) (hqM : ¬ q ∣ M)
    (hnell : n < 2 * ell) (hnq : n < q) :
    ∃ z : ℤ, (M : ℚ) * ∑ d ∈ M.divisors,
        ((Polynomial.cyclotomic d ℚ).coeff n +
          (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) = (z : ℚ) :=
  @_root_.OMA.Research.A086811.RationalIntegrality.cyclotomic_average_is_int
    M n ell q hM hfour hell hellOdd hellM hsquare hq hqM hnell hnq

end OMA.Research.A086811.RationalIntegrality.Guards
