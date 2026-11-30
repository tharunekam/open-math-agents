/- Append to the exact standalone source; no local module imports are needed. -/

open scoped BigOperators

namespace OMA.Research.A086811.AllIndexStandaloneGuards

/-- The core bridge has the literal integer cyclotomic coefficient pair. -/
theorem finite_euler_pair_expected (n d q : ℕ)
    (hn : 2 ≤ n) (hd : 0 < d) (hq : q.Prime) (hnq : n < q) (hqd : ¬ q ∣ d) :
    (Polynomial.cyclotomic d ℤ).coeff n +
      (Polynomial.cyclotomic (d * q) ℤ).coeff n =
      (_root_.OMA.Research.A086811.finiteEulerProduct n
          (fun i : Fin n => _root_.OMA.Research.A086811.moebiusExponent d (i.val + 1)) +
        _root_.OMA.Research.A086811.finiteEulerProduct n
          (fun i : Fin n => -_root_.OMA.Research.A086811.moebiusExponent d (i.val + 1))).coeff n :=
  @_root_.OMA.Research.A086811.cyclotomicPair_eq_finiteEulerPair n d q hn hd hq hnq hqd

/-- The large-index theorem has no expansion or parity hypothesis. -/
theorem ge_five_literal_expected (n q : ℕ)
    (hn : 5 ≤ n) (hq : q.Prime) (hnq : n < q) :
    ∃ z : ℤ, ((n * primorial n : ℕ) : ℚ) *
        ∑ d ∈ (n * primorial n).divisors,
          ((Polynomial.cyclotomic d ℚ).coeff n +
            (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) = (z : ℚ) :=
  @_root_.OMA.Research.A086811.scaledCyclotomic_is_int_ge_five n q hn hq hnq

/-- The exact literal rational integrality formula for all allowed indices.
The catalogue's nonnegativity conjunct is a separate statement. -/
theorem all_indices_literal_expected (n q : ℕ)
    (hn : 2 ≤ n) (hq : q.Prime) (hnq : n < q) :
    ∃ z : ℤ, ((n * primorial n : ℕ) : ℚ) *
        ∑ d ∈ (n * primorial n).divisors,
          ((Polynomial.cyclotomic d ℚ).coeff n +
            (Polynomial.cyclotomic (d * q) ℚ).coeff n) / (2 * (d : ℚ)) = (z : ℚ) :=
  @_root_.OMA.Research.A086811.scaledCyclotomic_is_int n q hn hq hnq

end OMA.Research.A086811.AllIndexStandaloneGuards
