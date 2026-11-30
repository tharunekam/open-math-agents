import FiniteInvolution
import OddWeightSlice
import PrimeAvoidance
import DivisorPairing

/-!
# The actual divisor toggle for a partition support

For an odd prime `p` avoiding every supported part, only divisors with at most
one factor of `p` contribute. On that subset, adjoining or removing `p` is a
fixed-point-free involution and negates every supported Möbius exponent.

The final theorem chooses `p` directly from the original positive part sizes.
No support gcd, common-valuation hypothesis, or global square exclusion on
`n * primorial n` is required. The separate cyclotomic coefficient/partition
expansion is not part of this module.

Separate draft: not included in the frozen 114-declaration bundle and not yet
run through native Lean. Public API references used while drafting:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Moebius.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/ArithmeticFunction/Defs.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Squarefree.html
-/

open scoped BigOperators

namespace OMA.Research.A086811

noncomputable section

/-- The exponent of `1 - X^j` in the normalized cyclotomic product. -/
def moebiusExponent (d j : ℕ) : ℤ :=
  if j ∣ d then ArithmeticFunction.moebius (d / j) else 0

/-- Odd-weight divisors containing at most one copy of the chosen prime. -/
def primeRestrictedOddDivisors (M p : ℕ) : Finset ℕ :=
  (oddWeightDivisors M).filter (fun d => ¬ p ^ 2 ∣ d)

/-- Adjoin or remove the chosen prime. The domain theorem below supplies the
restriction under which this is an involution. -/
def primeSupportToggle (p d : ℕ) : ℕ :=
  if p ∣ d then d / p else d * p

theorem square_not_dvd_of_not_dvd {p d : ℕ} (h : ¬ p ∣ d) :
    ¬ p ^ 2 ∣ d := by
  intro hsquare
  apply h
  exact (show p ∣ p ^ 2 from ⟨p, by ring⟩).trans hsquare

theorem prime_not_dvd_removed_factor {p d : ℕ}
    (hsquare : ¬ p ^ 2 ∣ d) (hpd : p ∣ d) : ¬ p ∣ d / p := by
  apply DivisorPairing.not_dvd_of_mul_dvd_of_square_not_dvd hsquare
  simpa only [Nat.div_mul_cancel hpd] using (dvd_refl d)

theorem square_not_dvd_adjoined_prime {p d : ℕ}
    (hp : p.Prime) (hpd : ¬ p ∣ d) : ¬ p ^ 2 ∣ d * p := by
  rintro ⟨k, hk⟩
  apply hpd
  refine ⟨k, ?_⟩
  apply mul_right_cancel₀ hp.ne_zero
  calc
    d * p = p ^ 2 * k := hk
    _ = (p * k) * p := by ring

theorem primeSupportToggle_involution {p d : ℕ}
    (hp : p.Prime) (hsquare : ¬ p ^ 2 ∣ d) :
    primeSupportToggle p (primeSupportToggle p d) = d := by
  by_cases hpd : p ∣ d
  · have hnot := prime_not_dvd_removed_factor hsquare hpd
    simp only [primeSupportToggle, if_pos hpd, if_neg hnot, Nat.div_mul_cancel hpd]
  · have hmul : p ∣ d * p := ⟨d, Nat.mul_comm d p⟩
    simp only [primeSupportToggle, if_neg hpd, if_pos hmul,
      Nat.mul_div_cancel d hp.pos]

theorem primeSupportToggle_ne_self {p d : ℕ}
    (hp : p.Prime) (hd : 0 < d) : primeSupportToggle p d ≠ d := by
  by_cases hpd : p ∣ d
  · simp only [primeSupportToggle, if_pos hpd]
    intro heq
    have hprod := Nat.div_mul_cancel hpd
    rw [heq] at hprod
    nlinarith [hp.two_le]
  · simp only [primeSupportToggle, if_neg hpd]
    intro heq
    nlinarith [hp.two_le]

/-- Closure uses only `p ∣ M`. Higher powers of `p` in `M` cause no problem,
because the restriction is imposed on the summation divisor itself. -/
theorem primeSupportToggle_mem {M p d : ℕ}
    (hM : 0 < M) (hp : p.Prime) (hpOdd : Odd p) (hpM : p ∣ M)
    (hd : d ∈ primeRestrictedOddDivisors M p) :
    primeSupportToggle p d ∈ primeRestrictedOddDivisors M p := by
  obtain ⟨hdOdd, hsquare⟩ := Finset.mem_filter.mp hd
  obtain ⟨hdM, hodd⟩ := Finset.mem_filter.mp hdOdd
  by_cases hpd : p ∣ d
  · rw [primeSupportToggle, if_pos hpd]
    have hproduct : (d / p) * p ∣ M := by
      simpa only [Nat.div_mul_cancel hpd] using Nat.dvd_of_mem_divisors hdM
    have hdiv : d / p ∣ M := (dvd_mul_right (d / p) p).trans hproduct
    have hweight : M / (d / p) = p * (M / d) := by
      simpa only [Nat.div_mul_cancel hpd] using
        DivisorPairing.quotient_weight_relation hM hproduct
    have hodd' : Odd (M / (d / p)) := by
      rw [hweight]
      exact Nat.odd_mul.mpr ⟨hpOdd, Nat.odd_iff.mpr hodd⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hM.ne'⟩,
        Nat.odd_iff.mp hodd'⟩,
        square_not_dvd_of_not_dvd (prime_not_dvd_removed_factor hsquare hpd)⟩
  · rw [primeSupportToggle, if_neg hpd]
    have hrep : d ∈ DivisorPairing.oddWeightRepresentatives M p :=
      DivisorPairing.mem_oddWeightRepresentatives.mpr
        ⟨hdM, Nat.odd_iff.mpr hodd, hpd⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨DivisorPairing.mul_mem_divisors_of_mem_representatives hp hpM hrep,
          Nat.odd_iff.mp
            (DivisorPairing.odd_weight_mul_of_mem_representatives hM hp hpM hrep)⟩,
        square_not_dvd_adjoined_prime hp hpd⟩

/-- A square of the avoided prime forces the Möbius exponent to vanish,
whether or not the supported part divides the summation divisor. -/
theorem moebiusExponent_eq_zero_of_prime_square {p d j : ℕ}
    (hp : p.Prime) (hsquare : p ^ 2 ∣ d) (hpj : ¬ p ∣ j) :
    moebiusExponent d j = 0 := by
  by_cases hjd : j ∣ d
  · have hcop : (p ^ 2).Coprime j := (hp.coprime_iff_not_dvd.mpr hpj).pow_left 2
    have hproduct : p ^ 2 ∣ (d / j) * j := by
      simpa only [Nat.div_mul_cancel hjd] using hsquare
    have hquot : p ^ 2 ∣ d / j := hcop.dvd_of_dvd_mul_right hproduct
    have hmu : ArithmeticFunction.moebius (d / j) = 0 := by
      apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      intro hfree
      exact (Nat.squarefree_iff_prime_squarefree.mp hfree p hp)
        (by simpa only [pow_two] using hquot)
    simp only [moebiusExponent, if_pos hjd, hmu]
  · simp only [moebiusExponent, if_neg hjd]

/-- Adjoining an absent prime negates the exponent for every part avoiding
that prime. Other repeated prime factors may make both sides zero. -/
theorem moebiusExponent_mul_prime {p d j : ℕ}
    (hp : p.Prime) (hpd : ¬ p ∣ d) (hpj : ¬ p ∣ j) :
    moebiusExponent (d * p) j = -moebiusExponent d j := by
  have hcop : j.Coprime p := (hp.coprime_iff_not_dvd.mpr hpj).symm
  by_cases hjd : j ∣ d
  · have hjmul : j ∣ d * p := dvd_mul_of_dvd_left hjd p
    have hj0 : j ≠ 0 := by
      intro hj
      subst j
      exact hpj (dvd_zero p)
    have hquotient : (d * p) / j = (d / j) * p := by
      apply mul_left_cancel₀ hj0
      calc
        j * ((d * p) / j) = d * p := Nat.mul_div_cancel' hjmul
        _ = (j * (d / j)) * p := by rw [Nat.mul_div_cancel' hjd]
        _ = j * ((d / j) * p) := Nat.mul_assoc j _ p
    have hquotDvd : d / j ∣ d := ⟨j, (Nat.div_mul_cancel hjd).symm⟩
    have hpquot : ¬ p ∣ d / j := fun h => hpd (h.trans hquotDvd)
    have hquotCop : (d / j).Coprime p := (hp.coprime_iff_not_dvd.mpr hpquot).symm
    simp only [moebiusExponent, if_pos hjmul, if_pos hjd, hquotient]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hquotCop,
      ArithmeticFunction.moebius_apply_prime hp]
    ring
  · have hjmul : ¬ j ∣ d * p := fun h => hjd (hcop.dvd_of_dvd_mul_right h)
    simp only [moebiusExponent, if_neg hjmul, if_neg hjd, neg_zero]

theorem moebiusExponent_toggle {p d j : ℕ}
    (hp : p.Prime) (hsquare : ¬ p ^ 2 ∣ d) (hpj : ¬ p ∣ j) :
    moebiusExponent (primeSupportToggle p d) j = -moebiusExponent d j := by
  by_cases hpd : p ∣ d
  · have hnot := prime_not_dvd_removed_factor hsquare hpd
    have hflip := moebiusExponent_mul_prime hp hnot hpj
    rw [Nat.div_mul_cancel hpd] at hflip
    rw [primeSupportToggle, if_pos hpd]
    omega
  · rw [primeSupportToggle, if_neg hpd]
    exact moebiusExponent_mul_prime hp hpd hpj

/-- All arithmetic assumptions of the finite involution theorem are discharged
for the actual odd-weight divisor set and an avoided odd prime. -/
theorem two_dvd_odd_slice_partition_of_avoiding_prime {ι : Type*}
    (M p : ℕ) (hM : 0 < M) (hp : p.Prime) (hpOdd : Odd p) (hpM : p ∣ M)
    (J : Finset ι) (hJ : J.Nonempty) (t m : ι → ℕ)
    (hm : ∀ j ∈ J, 0 < m j) (havoid : ∀ j ∈ J, ¬ p ∣ t j) :
    (2 : ℤ) ∣ ∑ d ∈ oddWeightDivisors M,
      symmetrizedContribution J (fun j => moebiusExponent d (t j)) m := by
  apply two_dvd_partition_sum_of_admissible_involution
    (oddWeightDivisors M) (primeRestrictedOddDivisors M p)
    (primeSupportToggle p) J (fun d j => moebiusExponent d (t j)) m
  · intro d hd
    exact (Finset.mem_filter.mp hd).1
  · intro d hd hnot
    have hsquare : p ^ 2 ∣ d := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
    obtain ⟨j, hj⟩ := hJ
    exact ⟨j, hj, hm j hj,
      moebiusExponent_eq_zero_of_prime_square hp hsquare (havoid j hj)⟩
  · intro d hd
    exact primeSupportToggle_mem hM hp hpOdd hpM hd
  · intro d hd
    exact primeSupportToggle_involution hp (Finset.mem_filter.mp hd).2
  · intro d hd
    have hdM : d ∈ M.divisors :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    exact primeSupportToggle_ne_self hp (Nat.pos_of_mem_divisors hdM)
  · intro d hd j hj
    exact moebiusExponent_toggle hp (Finset.mem_filter.mp hd).2 (havoid j hj)

/-- Every positive partition of `n >= 5` has an even symmetrized divisor sum.
The prime is selected from the raw support, not from assumed normalized data. -/
theorem two_dvd_odd_slice_partition {ι : Type*}
    (n : ℕ) (hn : 5 ≤ n) (J : Finset ι) (t m : ι → ℕ)
    (ht : ∀ j ∈ J, 0 < t j) (hm : ∀ j ∈ J, 1 ≤ m j)
    (hweight : (∑ j ∈ J, m j * t j) = n) :
    (2 : ℤ) ∣ ∑ d ∈ oddWeightDivisors (n * primorial n),
      symmetrizedContribution J (fun j => moebiusExponent d (t j)) m := by
  have hJ : J.Nonempty := by
    by_contra h
    have he : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he, Finset.sum_empty] at hweight
    omega
  obtain ⟨p, hpIn, havoid⟩ :=
    exists_odd_prime_avoiding_weighted_support n hn J t m ht hm hweight.le
  have hp : p.Prime := (Finset.mem_filter.mp hpIn).2.1
  have hp2 : p ≠ 2 := (Finset.mem_filter.mp hpIn).2.2
  have hpn : p ≤ n := by
    have hbound := Finset.mem_range.mp (Finset.mem_filter.mp hpIn).1
    omega
  have hpM : p ∣ n * primorial n :=
    dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr hpn) n
  exact two_dvd_odd_slice_partition_of_avoiding_prime
    (n * primorial n) p (Nat.mul_pos (by omega) (primorial_pos n))
    hp (hp.odd_of_ne_two hp2) hpM J hJ t m
    (fun j hj => lt_of_lt_of_le (by decide : (0 : ℕ) < 1) (hm j hj)) havoid

end

end OMA.Research.A086811
