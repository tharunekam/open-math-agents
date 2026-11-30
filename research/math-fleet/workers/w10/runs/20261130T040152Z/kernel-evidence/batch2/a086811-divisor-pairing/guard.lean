/- Append this fragment to the exact arithmetic helper source. -/

namespace OMA.Research.A086811.DivisorPairing.Guards

theorem mul_prime_dvd {M ell d : ℕ}
    (hell : Nat.Prime ell) (hellM : ell ∣ M)
    (hd : d ∣ M) (helld : ¬ ell ∣ d) : d * ell ∣ M :=
  @_root_.OMA.Research.A086811.DivisorPairing.mul_prime_dvd_of_dvd_of_not_dvd
    M ell d hell hellM hd helld

theorem weight_relation {M ell d : ℕ} (hM : 0 < M) (hd : d * ell ∣ M) :
    M / d = ell * (M / (d * ell)) :=
  @_root_.OMA.Research.A086811.DivisorPairing.quotient_weight_relation M ell d hM hd

theorem divided_representative {M ell d : ℕ}
    (hM : 0 < M) (hellOdd : Odd ell) (hsquare : ¬ ell ^ 2 ∣ M)
    (hd : d ∈ M.divisors) (hodd : Odd (M / d)) (helld : ell ∣ d) :
    d / ell ∈ _root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell :=
  @_root_.OMA.Research.A086811.DivisorPairing.div_mem_representatives
    M ell d hM hellOdd hsquare hd hodd helld

theorem partition_coverage {M ell : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M) :
    M.divisors = _root_.OMA.Research.A086811.DivisorPairing.evenWeightDivisors M ∪
      (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell ∪
        (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell).image
          (fun d => d * ell)) :=
  @_root_.OMA.Research.A086811.DivisorPairing.divisors_eq_partition
    M ell hM hell hellOdd hellM hsquare

theorem pairs_disjoint (M ell : ℕ) :
    Disjoint (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell)
      ((_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell).image
        fun d => d * ell) :=
  @_root_.OMA.Research.A086811.DivisorPairing.representatives_disjoint_image M ell

theorem rest_disjoint {M ell : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellM : ell ∣ M) :
    Disjoint (_root_.OMA.Research.A086811.DivisorPairing.evenWeightDivisors M)
      (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell ∪
        (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell).image
          (fun d => d * ell)) :=
  @_root_.OMA.Research.A086811.DivisorPairing.rest_disjoint_pairs M ell hM hell hellM

theorem pair_weight_parity {M ell d : ℕ}
    (hM : 0 < M) (hellOdd : Odd ell) (hd : d * ell ∣ M) :
    (2 : ℤ) ∣ _root_.OMA.Research.A086811.DivisorPairing.quotientWeight M d +
      _root_.OMA.Research.A086811.DivisorPairing.quotientWeight M (d * ell) :=
  @_root_.OMA.Research.A086811.DivisorPairing.pair_weights_two_dvd M ell d hM hellOdd hd

theorem four_dvd_divisor {M d : ℕ}
    (hfour : 4 ∣ M) (hd : d ∣ M) (hodd : Odd (M / d)) : 4 ∣ d :=
  @_root_.OMA.Research.A086811.DivisorPairing.four_dvd_of_dvd_of_odd_quotient
    M d hfour hd hodd

theorem representative_index {M ell d : ℕ}
    (hfour : 4 ∣ M)
    (hd : d ∈ _root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell) :
    1 < d ∧ 4 ∣ d :=
  @_root_.OMA.Research.A086811.DivisorPairing.representative_cyclotomic_index M ell d hfour hd

theorem pairing_data {M ell : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M) :
    M.divisors = _root_.OMA.Research.A086811.DivisorPairing.evenWeightDivisors M ∪
      (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell ∪
        (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell).image
          (fun d => d * ell)) ∧
    Disjoint (_root_.OMA.Research.A086811.DivisorPairing.evenWeightDivisors M)
      (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell ∪
        (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell).image
          (fun d => d * ell)) ∧
    (∀ a ∈ _root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell,
      ∀ b ∈ _root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell,
      a * ell = b * ell → a = b) ∧
    Disjoint (_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell)
      ((_root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell).image
        fun d => d * ell) ∧
    (∀ a ∈ _root_.OMA.Research.A086811.DivisorPairing.evenWeightDivisors M,
      (2 : ℤ) ∣ _root_.OMA.Research.A086811.DivisorPairing.quotientWeight M a) ∧
    (∀ a ∈ _root_.OMA.Research.A086811.DivisorPairing.oddWeightRepresentatives M ell,
      (2 : ℤ) ∣ _root_.OMA.Research.A086811.DivisorPairing.quotientWeight M a +
        _root_.OMA.Research.A086811.DivisorPairing.quotientWeight M (a * ell)) :=
  @_root_.OMA.Research.A086811.DivisorPairing.divisor_pairing_data
    M ell hM hell hellOdd hellM hsquare

end OMA.Research.A086811.DivisorPairing.Guards
