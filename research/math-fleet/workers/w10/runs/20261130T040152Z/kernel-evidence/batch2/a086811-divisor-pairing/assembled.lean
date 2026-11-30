import Mathlib

/-!
# An actual finite divisor pairing for the A086811 parity argument

Complementary arithmetic support for `tharunekam/open-math-agents`.
Pinned Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474` (Lean v4.33.1).

For a positive integer `M` and an odd prime `ell` dividing `M` exactly once,
the divisors with odd quotient weight `M / d` split into disjoint pairs
`d, d * ell`, represented by divisors not divisible by `ell`.
The other divisors have even quotient weight.

This module constructs that partition and proves the actual arithmetic and
finite-set hypotheses needed by the existing `ParityPairing.lean` helper.
The final theorem does not assume a partition or a paired-weight identity.

Status at creation: candidate source, not yet compiled. Existing first-batch
coefficient and parity-helper source files are unchanged.
-/

namespace OMA.Research.A086811.DivisorPairing

/-- Divisors whose natural quotient weight is even. -/
def evenWeightDivisors (M : ℕ) : Finset ℕ :=
  M.divisors.filter fun d => Even (M / d)

/-- Representatives of the odd-weight pairs: omit the pairing prime. -/
def oddWeightRepresentatives (M ell : ℕ) : Finset ℕ :=
  M.divisors.filter fun d => Odd (M / d) ∧ ¬ ell ∣ d

/-- The exact natural quotient, then cast to the integers. -/
def quotientWeight (M d : ℕ) : ℤ := ((M / d : ℕ) : ℤ)

@[simp]
theorem mem_evenWeightDivisors {M d : ℕ} :
    d ∈ evenWeightDivisors M ↔ d ∈ M.divisors ∧ Even (M / d) := by
  simp only [evenWeightDivisors, Finset.mem_filter]

@[simp]
theorem mem_oddWeightRepresentatives {M ell d : ℕ} :
    d ∈ oddWeightRepresentatives M ell ↔
      d ∈ M.divisors ∧ Odd (M / d) ∧ ¬ ell ∣ d := by
  simp only [oddWeightRepresentatives, Finset.mem_filter]

/-- If a divisor omits a prime of `M`, adjoining that prime still gives a
divisor. Euclid's lemma puts the prime in the complementary quotient. -/
theorem mul_prime_dvd_of_dvd_of_not_dvd {M ell d : ℕ}
    (hell : Nat.Prime ell) (hellM : ell ∣ M)
    (hd : d ∣ M) (helld : ¬ ell ∣ d) : d * ell ∣ M := by
  have hprod : ell ∣ d * (M / d) := by
    simpa only [Nat.mul_div_cancel' hd] using hellM
  have hquot : ell ∣ M / d := (hell.dvd_mul.mp hprod).resolve_left helld
  obtain ⟨k, hk⟩ := hquot
  refine ⟨k, ?_⟩
  calc
    M = d * (M / d) := (Nat.mul_div_cancel' hd).symm
    _ = d * (ell * k) := by rw [hk]
    _ = (d * ell) * k := (Nat.mul_assoc d ell k).symm

/-- A factor remaining after removing the one available copy of `ell`
cannot still contain `ell`. No primality hypothesis is needed here. -/
theorem not_dvd_of_mul_dvd_of_square_not_dvd {M ell d : ℕ}
    (hsquare : ¬ ell ^ 2 ∣ M) (hd : d * ell ∣ M) : ¬ ell ∣ d := by
  intro helld
  obtain ⟨u, hu⟩ := helld
  obtain ⟨v, hv⟩ := hd
  apply hsquare
  refine ⟨u * v, ?_⟩
  rw [hv, hu]
  ring

/-- Exact quotient weights in an actual divisor pair. Positivity is used
only to justify cancellation of the positive divisor `d`. -/
theorem quotient_weight_relation {M ell d : ℕ}
    (hM : 0 < M) (hd : d * ell ∣ M) :
    M / d = ell * (M / (d * ell)) := by
  have hdM : d ∣ M := (dvd_mul_right d ell).trans hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM hM
  apply mul_left_cancel₀ hdpos.ne'
  calc
    d * (M / d) = M := Nat.mul_div_cancel' hdM
    _ = (d * ell) * (M / (d * ell)) := (Nat.mul_div_cancel' hd).symm
    _ = d * (ell * (M / (d * ell))) := Nat.mul_assoc d ell _

/-- The image of a representative is a divisor of `M`. -/
theorem mul_mem_divisors_of_mem_representatives {M ell d : ℕ}
    (hell : Nat.Prime ell) (hellM : ell ∣ M)
    (hd : d ∈ oddWeightRepresentatives M ell) : d * ell ∈ M.divisors := by
  obtain ⟨hdM, hodd, hnot⟩ := mem_oddWeightRepresentatives.mp hd
  exact Nat.mem_divisors.mpr
    ⟨mul_prime_dvd_of_dvd_of_not_dvd hell hellM (Nat.dvd_of_mem_divisors hdM) hnot,
      Nat.ne_zero_of_mem_divisors hdM⟩

/-- The quotient weight of the paired image remains odd. -/
theorem odd_weight_mul_of_mem_representatives {M ell d : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellM : ell ∣ M)
    (hd : d ∈ oddWeightRepresentatives M ell) : Odd (M / (d * ell)) := by
  have hmul : d * ell ∣ M :=
    Nat.dvd_of_mem_divisors (mul_mem_divisors_of_mem_representatives hell hellM hd)
  have hodd : Odd (M / d) := (mem_oddWeightRepresentatives.mp hd).2.1
  rw [quotient_weight_relation hM hmul] at hodd
  exact (Nat.odd_mul.mp hodd).2

/-- Every odd-weight divisor containing `ell` has the representative `d/ell`.
The square exclusion proves that this representative omits `ell`. -/
theorem div_mem_representatives {M ell d : ℕ}
    (hM : 0 < M) (hellOdd : Odd ell) (hsquare : ¬ ell ^ 2 ∣ M)
    (hd : d ∈ M.divisors) (hodd : Odd (M / d)) (helld : ell ∣ d) :
    d / ell ∈ oddWeightRepresentatives M ell := by
  have hproduct : (d / ell) * ell ∣ M := by
    simpa only [Nat.div_mul_cancel helld] using Nat.dvd_of_mem_divisors hd
  have hdiv : d / ell ∣ M := (dvd_mul_right (d / ell) ell).trans hproduct
  have hnot : ¬ ell ∣ d / ell :=
    not_dvd_of_mul_dvd_of_square_not_dvd hsquare hproduct
  have hweight : M / (d / ell) = ell * (M / d) := by
    simpa only [Nat.div_mul_cancel helld] using quotient_weight_relation hM hproduct
  have hodd' : Odd (M / (d / ell)) := by
    rw [hweight]
    exact Nat.odd_mul.mpr ⟨hellOdd, hodd⟩
  exact mem_oddWeightRepresentatives.mpr
    ⟨Nat.mem_divisors.mpr ⟨hdiv, hM.ne'⟩, hodd', hnot⟩

/-- Multiplication by a positive natural number is injective on all indices. -/
theorem pair_map_injective {ell : ℕ} (hell : 0 < ell) :
    Function.Injective (fun d : ℕ => d * ell) := by
  intro a b hab
  exact mul_right_cancel₀ hell.ne' hab

/-- No representative lies in the image: every image contains `ell`. -/
theorem representatives_disjoint_image (M ell : ℕ) :
    Disjoint (oddWeightRepresentatives M ell)
      ((oddWeightRepresentatives M ell).image fun d => d * ell) := by
  apply Finset.disjoint_left.mpr
  intro d hd himage
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp himage
  apply (mem_oddWeightRepresentatives.mp hd).2.2
  exact ⟨e, Nat.mul_comm e ell⟩

/-- The even-weight remainder is disjoint from both sides of the odd pairs. -/
theorem rest_disjoint_pairs {M ell : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellM : ell ∣ M) :
    Disjoint (evenWeightDivisors M)
      (oddWeightRepresentatives M ell ∪
        (oddWeightRepresentatives M ell).image (fun d => d * ell)) := by
  apply Finset.disjoint_left.mpr
  intro d hrest hpairs
  have heven : Even (M / d) := (mem_evenWeightDivisors.mp hrest).2
  obtain hrep | himage := Finset.mem_union.mp hpairs
  · exact (Nat.not_even_iff_odd.mpr (mem_oddWeightRepresentatives.mp hrep).2.1) heven
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp himage
    exact (Nat.not_even_iff_odd.mpr
      (odd_weight_mul_of_mem_representatives hM hell hellM he)) heven

/-- The full divisor set is exactly the even-weight remainder and the two
disjoint halves of the odd-weight pairing. -/
theorem divisors_eq_partition {M ell : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M) :
    M.divisors = evenWeightDivisors M ∪
      (oddWeightRepresentatives M ell ∪
        (oddWeightRepresentatives M ell).image (fun d => d * ell)) := by
  ext d
  constructor
  · intro hd
    obtain heven | hodd := Nat.even_or_odd (M / d)
    · exact Finset.mem_union.mpr (Or.inl (mem_evenWeightDivisors.mpr ⟨hd, heven⟩))
    · apply Finset.mem_union.mpr
      apply Or.inr
      apply Finset.mem_union.mpr
      by_cases helld : ell ∣ d
      · apply Or.inr
        exact Finset.mem_image.mpr
          ⟨d / ell, div_mem_representatives hM hellOdd hsquare hd hodd helld,
            Nat.div_mul_cancel helld⟩
      · exact Or.inl (mem_oddWeightRepresentatives.mpr ⟨hd, hodd, helld⟩)
  · intro hd
    obtain hrest | hpairs := Finset.mem_union.mp hd
    · exact (mem_evenWeightDivisors.mp hrest).1
    · obtain hrep | himage := Finset.mem_union.mp hpairs
      · exact (mem_oddWeightRepresentatives.mp hrep).1
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp himage
        exact mul_mem_divisors_of_mem_representatives hell hellM he

/-- The natural paired weights have the explicit factor `ell + 1`. -/
theorem pair_weight_sum_eq {M ell d : ℕ}
    (hM : 0 < M) (hd : d * ell ∣ M) :
    M / d + M / (d * ell) = (ell + 1) * (M / (d * ell)) := by
  rw [quotient_weight_relation hM hd]
  ring

/-- Oddness of `ell` makes the integer sum of actual paired weights even. -/
theorem pair_weights_two_dvd {M ell d : ℕ}
    (hM : 0 < M) (hellOdd : Odd ell) (hd : d * ell ∣ M) :
    (2 : ℤ) ∣ quotientWeight M d + quotientWeight M (d * ell) := by
  have hellTwo : (2 : ℕ) ∣ ell + 1 :=
    (hellOdd.add_odd (show Odd (1 : ℕ) from odd_one)).two_dvd
  have hnat : (2 : ℕ) ∣ M / d + M / (d * ell) := by
    rw [pair_weight_sum_eq hM hd]
    exact dvd_mul_of_dvd_left hellTwo (M / (d * ell))
  obtain ⟨k, hk⟩ := hnat
  refine ⟨(k : ℤ), ?_⟩
  change ((M / d : ℕ) : ℤ) + ((M / (d * ell) : ℕ) : ℤ) = (2 : ℤ) * (k : ℤ)
  exact_mod_cast hk

/-- Every member of the actual remainder has an even integer weight. -/
theorem rest_weight_two_dvd {M d : ℕ} (hd : d ∈ evenWeightDivisors M) :
    (2 : ℤ) ∣ quotientWeight M d := by
  obtain ⟨k, hk⟩ := (mem_evenWeightDivisors.mp hd).2.two_dvd
  refine ⟨(k : ℤ), ?_⟩
  change ((M / d : ℕ) : ℤ) = (2 : ℤ) * (k : ℤ)
  exact_mod_cast hk

/-- Paired-weight parity specialized to the constructed representative set. -/
theorem representative_weights_two_dvd {M ell d : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellOdd : Odd ell) (hellM : ell ∣ M)
    (hd : d ∈ oddWeightRepresentatives M ell) :
    (2 : ℤ) ∣ quotientWeight M d + quotientWeight M (d * ell) := by
  exact pair_weights_two_dvd hM hellOdd
    (Nat.dvd_of_mem_divisors (mul_mem_divisors_of_mem_representatives hell hellM hd))

/-- An odd complementary quotient cannot absorb any factor of four. This
supplies the support hypothesis of the separate cyclotomic bridge. -/
theorem four_dvd_of_dvd_of_odd_quotient {M d : ℕ}
    (hfour : 4 ∣ M) (hd : d ∣ M) (hodd : Odd (M / d)) : 4 ∣ d := by
  have hcop : Nat.Coprime 4 (M / d) := by
    simpa using (Nat.coprime_two_left.mpr hodd).pow_left 2
  have hproduct : 4 ∣ d * (M / d) := by
    simpa only [Nat.mul_div_cancel' hd] using hfour
  exact hcop.dvd_of_dvd_mul_right hproduct

/-- Representatives automatically have the two index properties required by
the cyclotomic coefficient-pair theorem whenever `4` divides `M`. -/
theorem representative_cyclotomic_index {M ell d : ℕ}
    (hfour : 4 ∣ M) (hd : d ∈ oddWeightRepresentatives M ell) :
    1 < d ∧ 4 ∣ d := by
  have hmem : d ∈ M.divisors := (mem_oddWeightRepresentatives.mp hd).1
  have hdFour : 4 ∣ d := four_dvd_of_dvd_of_odd_quotient hfour
    (Nat.dvd_of_mem_divisors hmem) (mem_oddWeightRepresentatives.mp hd).2.1
  have hdFourLe : 4 ≤ d := Nat.le_of_dvd (Nat.pos_of_mem_divisors hmem) hdFour
  exact ⟨lt_of_lt_of_le (by decide : (1 : ℕ) < 4) hdFourLe, hdFour⟩

/-- All six set/weight inputs of the generic weighted parity-pairing theorem,
proved from concrete number-theoretic hypotheses on `M` and `ell`.
Only the paired coefficient congruence is left for the polynomial argument. -/
theorem divisor_pairing_data {M ell : ℕ}
    (hM : 0 < M) (hell : Nat.Prime ell) (hellOdd : Odd ell)
    (hellM : ell ∣ M) (hsquare : ¬ ell ^ 2 ∣ M) :
    M.divisors = evenWeightDivisors M ∪
      (oddWeightRepresentatives M ell ∪
        (oddWeightRepresentatives M ell).image (fun d => d * ell)) ∧
    Disjoint (evenWeightDivisors M)
      (oddWeightRepresentatives M ell ∪
        (oddWeightRepresentatives M ell).image (fun d => d * ell)) ∧
    (∀ a ∈ oddWeightRepresentatives M ell, ∀ b ∈ oddWeightRepresentatives M ell,
      a * ell = b * ell → a = b) ∧
    Disjoint (oddWeightRepresentatives M ell)
      ((oddWeightRepresentatives M ell).image fun d => d * ell) ∧
    (∀ a ∈ evenWeightDivisors M, (2 : ℤ) ∣ quotientWeight M a) ∧
    (∀ a ∈ oddWeightRepresentatives M ell,
      (2 : ℤ) ∣ quotientWeight M a + quotientWeight M (a * ell)) := by
  refine ⟨divisors_eq_partition hM hell hellOdd hellM hsquare,
    rest_disjoint_pairs hM hell hellM, ?_, representatives_disjoint_image M ell, ?_, ?_⟩
  · intro a ha b hb hab
    exact pair_map_injective hell.pos hab
  · intro a ha
    exact rest_weight_two_dvd ha
  · intro a ha
    exact representative_weights_two_dvd hM hell hellOdd hellM ha

end OMA.Research.A086811.DivisorPairing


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


#print axioms _root_.OMA.Research.A086811.DivisorPairing.mul_prime_dvd_of_dvd_of_not_dvd
#print axioms _root_.OMA.Research.A086811.DivisorPairing.Guards.mul_prime_dvd
#print axioms _root_.OMA.Research.A086811.DivisorPairing.quotient_weight_relation
#print axioms _root_.OMA.Research.A086811.DivisorPairing.Guards.weight_relation
#print axioms _root_.OMA.Research.A086811.DivisorPairing.div_mem_representatives
#print axioms _root_.OMA.Research.A086811.DivisorPairing.Guards.divided_representative
#print axioms _root_.OMA.Research.A086811.DivisorPairing.divisors_eq_partition
#print axioms _root_.OMA.Research.A086811.DivisorPairing.Guards.partition_coverage
#print axioms _root_.OMA.Research.A086811.DivisorPairing.representatives_disjoint_image
#print axioms _root_.OMA.Research.A086811.DivisorPairing.Guards.pairs_disjoint
#print axioms _root_.OMA.Research.A086811.DivisorPairing.rest_disjoint_pairs
#print axioms _root_.OMA.Research.A086811.DivisorPairing.Guards.rest_disjoint
#print axioms _root_.OMA.Research.A086811.DivisorPairing.pair_weights_two_dvd
#print axioms _root_.OMA.Research.A086811.DivisorPairing.Guards.pair_weight_parity
#print axioms _root_.OMA.Research.A086811.DivisorPairing.four_dvd_of_dvd_of_odd_quotient
#print axioms _root_.OMA.Research.A086811.DivisorPairing.Guards.four_dvd_divisor
#print axioms _root_.OMA.Research.A086811.DivisorPairing.representative_cyclotomic_index
#print axioms _root_.OMA.Research.A086811.DivisorPairing.Guards.representative_index
#print axioms _root_.OMA.Research.A086811.DivisorPairing.divisor_pairing_data
#print axioms _root_.OMA.Research.A086811.DivisorPairing.Guards.pairing_data
