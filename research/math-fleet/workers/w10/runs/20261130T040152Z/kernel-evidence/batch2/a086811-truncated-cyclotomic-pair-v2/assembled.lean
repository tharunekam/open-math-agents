import Mathlib

/-!
# Finite coefficient agreement for the A086811 parity pairing

Research support for `tharunekam/open-math-agents` only.

Pinned dependency: Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`
with Lean `v4.33.1`.

This module supplies the polynomial bridge missing from the w07 checkpoint at
`24dfbc2c6ccd0b981e1ac29f03575915a5fe4991`. It works directly with agreement
of coefficients in degrees `0, ..., n`, without constructing a quotient ring.
The inverse argument uses explicit product relations, so it applies even when
the coefficient ring has zero divisors.

The final theorem proves equality of paired cyclotomic coefficient sums under
explicit divisibility and prime hypotheses. It does not construct the divisor
pairing, normalize the rational A086811 sum, or prove its sign.

Status at creation: source reviewed against the pinned public Mathlib APIs;
not yet compiled. A real compiler run and its declaration audits are required.
-/

open Polynomial

namespace OMA.Research.A086811.Truncated

/-- The two polynomials have equal coefficients in every degree at most `n`. -/
def CoeffEqThrough {R : Type*} [Semiring R] (n : ℕ) (f g : R[X]) : Prop :=
  ∀ k : ℕ, k ≤ n → f.coeff k = g.coeff k

namespace CoeffEqThrough

section Semiring

variable {R : Type*} [Semiring R] {n m : ℕ}
variable {f g h f' g' : R[X]}

theorem refl (n : ℕ) (f : R[X]) : CoeffEqThrough n f f :=
  fun _ _ => rfl

theorem of_eq (hfg : f = g) : CoeffEqThrough n f g :=
  fun k _ => congrArg (fun p : R[X] => p.coeff k) hfg

theorem symm (hfg : CoeffEqThrough n f g) : CoeffEqThrough n g f :=
  fun k hk => (hfg k hk).symm

theorem trans (hfg : CoeffEqThrough n f g) (hgh : CoeffEqThrough n g h) :
    CoeffEqThrough n f h :=
  fun k hk => (hfg k hk).trans (hgh k hk)

theorem mono (hfg : CoeffEqThrough n f g) (hmn : m ≤ n) :
    CoeffEqThrough m f g :=
  fun k hk => hfg k (Nat.le_trans hk hmn)

theorem add (hff' : CoeffEqThrough n f f') (hgg' : CoeffEqThrough n g g') :
    CoeffEqThrough n (f + g) (f' + g') := by
  intro k hk
  simp only [Polynomial.coeff_add]
  rw [hff' k hk, hgg' k hk]

/-- Multiplication preserves finite coefficient agreement. Only indices at
most `k` occur in the antidiagonal formula for the coefficient of degree `k`. -/
theorem mul (hff' : CoeffEqThrough n f f') (hgg' : CoeffEqThrough n g g') :
    CoeffEqThrough n (f * g) (f' * g') := by
  intro k hk
  simp only [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hi : ij.1 ≤ n := by omega
  have hj : ij.2 ≤ n := by omega
  rw [hff' ij.1 hi, hgg' ij.2 hj]

/-- A left inverse and a right inverse agree through the specified degree.
No cancellation property or nonzero-divisor hypothesis is used. -/
theorem inverse_unique {a b c : R[X]}
    (hba : CoeffEqThrough n (b * a) 1)
    (hac : CoeffEqThrough n (a * c) 1) :
    CoeffEqThrough n b c := by
  have hb : CoeffEqThrough n (b * (a * c)) b := by
    simpa only [mul_one] using mul (refl n b) hac
  have hc : CoeffEqThrough n ((b * a) * c) c := by
    simpa only [one_mul] using mul hba (refl n c)
  exact trans (symm hb) (by simpa only [mul_assoc] using hc)

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The three product relations used by the even-index cyclotomic pairing
imply agreement of the paired sums in every degree through `n`. -/
theorem reciprocal_pair_sum {a b c d : R[X]}
    (hab : CoeffEqThrough n (a * b) 1)
    (hac : CoeffEqThrough n (a * c) 1)
    (hbd : CoeffEqThrough n (b * d) 1) :
    CoeffEqThrough n (a + c) (b + d) := by
  have hba : CoeffEqThrough n (b * a) 1 := by
    simpa only [mul_comm a b] using hab
  have hbc : CoeffEqThrough n b c := inverse_unique hba hac
  have had : CoeffEqThrough n a d := inverse_unique hab hbd
  intro k hk
  simp only [Polynomial.coeff_add]
  rw [had k hk, ← hbc k hk]
  exact add_comm _ _

end CommSemiring

end CoeffEqThrough

section Expansion

variable {R : Type*} [CommSemiring R] {n p m : ℕ} {f : R[X]}

/-- If the constant coefficient is one and all positive coefficients below
`m` vanish, expansion by `p` is one through every degree below `m * p`. -/
theorem expand_coeffEqThrough_one_of_gap (hp : 0 < p)
    (hzero : f.coeff 0 = 1)
    (hgap : ∀ k : ℕ, 0 < k → k < m → f.coeff k = 0)
    (hn : n < m * p) :
    CoeffEqThrough n (Polynomial.expand R p f) 1 := by
  intro k hk
  by_cases hkzero : k = 0
  · subst k
    simp [Polynomial.coeff_expand hp, hzero]
  · by_cases hpk : p ∣ k
    · obtain ⟨j, rfl⟩ := hpk
      have hjpos : 0 < j := by
        apply Nat.pos_of_ne_zero
        intro hjzero
        apply hkzero
        simp [hjzero]
      have hjlt : j < m := by
        by_contra hj
        have hle : p * m ≤ p * j :=
          Nat.mul_le_mul_left p (Nat.le_of_not_gt hj)
        have hlt : p * j < p * m := by
          calc
            p * j ≤ n := hk
            _ < m * p := hn
            _ = p * m := Nat.mul_comm m p
        exact (not_lt_of_ge hle) hlt
      rw [Polynomial.coeff_expand_mul' hp, hgap j hjpos hjlt,
        Polynomial.coeff_one, if_neg hkzero]
    · rw [Polynomial.coeff_expand hp, if_neg hpk,
        Polynomial.coeff_one, if_neg hkzero]

/-- The case of a unit constant coefficient and an expansion factor larger
than the degree cutoff. -/
theorem expand_coeffEqThrough_one (hp : 0 < p)
    (hzero : f.coeff 0 = 1) (hn : n < p) :
    CoeffEqThrough n (Polynomial.expand R p f) 1 := by
  apply expand_coeffEqThrough_one_of_gap (m := 1) hp hzero
  · intro k hkpos hklt
    omega
  · simpa only [one_mul] using hn

/-- For `n < 2 * p`, only the constant and linear coefficients matter. -/
theorem expand_coeffEqThrough_one_of_linear_zero (hp : 0 < p)
    (hzero : f.coeff 0 = 1) (hone : f.coeff 1 = 0) (hn : n < 2 * p) :
    CoeffEqThrough n (Polynomial.expand R p f) 1 := by
  apply expand_coeffEqThrough_one_of_gap (m := 2) hp hzero
  · intro k hkpos hklt
    have hkone : k = 1 := by omega
    simpa only [hkone] using hone
  · exact hn

end Expansion

section Cyclotomic

variable {R : Type*} [CommRing R]

/-- A cyclotomic polynomial whose index is divisible by four has zero linear
coefficient. This includes index zero, where the polynomial is one. -/
theorem cyclotomic_coeff_one_eq_zero_of_four_dvd {d : ℕ} (hd : 4 ∣ d) :
    (Polynomial.cyclotomic d R).coeff 1 = 0 := by
  obtain ⟨k, rfl⟩ := hd
  have hindex : 4 * k = (2 * k) * 2 := by omega
  have htwo : 2 ∣ 2 * k := ⟨k, rfl⟩
  rw [hindex, ← Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two htwo R,
    Polynomial.coeff_expand (by decide : 0 < (2 : ℕ)),
    if_neg (by decide : ¬ (2 : ℕ) ∣ 1)]

/-- The polynomial bridge for the even-index pairing. The three truncated
product identities follow from the prime cyclotomic expansion identities.

The caller supplies only the arithmetic hypotheses for the divisor pair;
the coefficient identities are proved here. -/
theorem cyclotomic_pair_coeffEqThrough {n d ell q : ℕ}
    (hd : 1 < d) (hfour : 4 ∣ d)
    (hell : Nat.Prime ell) (hq : Nat.Prime q)
    (helld : ¬ ell ∣ d) (hqdell : ¬ q ∣ d * ell)
    (hnell : n < 2 * ell) (hnq : n < q) :
    CoeffEqThrough n
      (Polynomial.cyclotomic d R + Polynomial.cyclotomic (d * q) R)
      (Polynomial.cyclotomic (d * ell) R + Polynomial.cyclotomic (d * ell * q) R) := by
  have hqd : ¬ q ∣ d := by
    intro hqd
    exact hqdell (dvd_mul_of_dvd_left hqd ell)
  have hdell : 1 < d * ell := by
    calc
      1 < d := hd
      _ ≤ d * ell := by
        simpa only [mul_one] using Nat.mul_le_mul_left d hell.one_lt.le
  have hzero : (Polynomial.cyclotomic d R).coeff 0 = 1 :=
    Polynomial.cyclotomic_coeff_zero R hd
  have hone : (Polynomial.cyclotomic d R).coeff 1 = 0 :=
    cyclotomic_coeff_one_eq_zero_of_four_dvd hfour
  have hab : CoeffEqThrough n
      (Polynomial.cyclotomic d R * Polynomial.cyclotomic (d * ell) R) 1 := by
    rw [mul_comm (Polynomial.cyclotomic d R),
      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hell helld R]
    exact expand_coeffEqThrough_one_of_linear_zero hell.pos hzero hone hnell
  have hac : CoeffEqThrough n
      (Polynomial.cyclotomic d R * Polynomial.cyclotomic (d * q) R) 1 := by
    rw [mul_comm (Polynomial.cyclotomic d R),
      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq hqd R]
    exact expand_coeffEqThrough_one hq.pos hzero hnq
  have hbd : CoeffEqThrough n
      (Polynomial.cyclotomic (d * ell) R *
        Polynomial.cyclotomic (d * ell * q) R) 1 := by
    rw [mul_comm (Polynomial.cyclotomic (d * ell) R),
      ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq hqdell R]
    exact expand_coeffEqThrough_one hq.pos
      (Polynomial.cyclotomic_coeff_zero R hdell) hnq
  exact CoeffEqThrough.reciprocal_pair_sum hab hac hbd

/-- The exact degree-`n` integer coefficient equality needed by the weighted
parity pairing is the specialization `R := ℤ` of this theorem. -/
theorem cyclotomic_pair_coeff_eq {n d ell q : ℕ}
    (hd : 1 < d) (hfour : 4 ∣ d)
    (hell : Nat.Prime ell) (hq : Nat.Prime q)
    (helld : ¬ ell ∣ d) (hqdell : ¬ q ∣ d * ell)
    (hnell : n < 2 * ell) (hnq : n < q) :
    (Polynomial.cyclotomic d R).coeff n + (Polynomial.cyclotomic (d * q) R).coeff n =
      (Polynomial.cyclotomic (d * ell) R).coeff n +
        (Polynomial.cyclotomic (d * ell * q) R).coeff n := by
  have h := cyclotomic_pair_coeffEqThrough (R := R)
    hd hfour hell hq helld hqdell hnell hnq
  simpa only [Polynomial.coeff_add] using h n (Nat.le_refl n)

end Cyclotomic

end OMA.Research.A086811.Truncated


/- Append this fragment directly after the exact source file. -/

universe u

namespace OMA.Research.A086811.Truncated.Guards

theorem coeffEqThrough_mul {R : Type u} [Semiring R] {n : ℕ}
    {f g f' g' : Polynomial R}
    (hff' : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n f f')
    (hgg' : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n g g') :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (f * g) (f' * g') :=
  @_root_.OMA.Research.A086811.Truncated.CoeffEqThrough.mul
    R _ n f g f' g' hff' hgg'

theorem coeffEqThrough_inverse_unique {R : Type u} [Semiring R] {n : ℕ}
    {a b c : Polynomial R}
    (hba : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (b * a) 1)
    (hac : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (a * c) 1) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n b c :=
  @_root_.OMA.Research.A086811.Truncated.CoeffEqThrough.inverse_unique
    R _ n a b c hba hac

theorem coeffEqThrough_reciprocal_pair_sum {R : Type u} [CommSemiring R] {n : ℕ}
    {a b c d : Polynomial R}
    (hab : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (a * b) 1)
    (hac : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (a * c) 1)
    (hbd : _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (b * d) 1) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n (a + c) (b + d) :=
  @_root_.OMA.Research.A086811.Truncated.CoeffEqThrough.reciprocal_pair_sum
    R _ n a b c d hab hac hbd

theorem expand_gap {R : Type u} [CommSemiring R] {n p m : ℕ}
    {f : Polynomial R} (hp : 0 < p) (hzero : f.coeff 0 = 1)
    (hgap : ∀ k : ℕ, 0 < k → k < m → f.coeff k = 0)
    (hn : n < m * p) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n
      (Polynomial.expand R p f) 1 :=
  @_root_.OMA.Research.A086811.Truncated.expand_coeffEqThrough_one_of_gap
    R _ n p m f hp hzero hgap hn

theorem expand_linear_zero {R : Type u} [CommSemiring R] {n p : ℕ}
    {f : Polynomial R} (hp : 0 < p) (hzero : f.coeff 0 = 1)
    (hone : f.coeff 1 = 0) (hn : n < 2 * p) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n
      (Polynomial.expand R p f) 1 :=
  @_root_.OMA.Research.A086811.Truncated.expand_coeffEqThrough_one_of_linear_zero
    R _ n p f hp hzero hone hn

theorem cyclotomic_linear_zero {R : Type u} [CommRing R] {d : ℕ}
    (hd : 4 ∣ d) : (Polynomial.cyclotomic d R).coeff 1 = 0 :=
  @_root_.OMA.Research.A086811.Truncated.cyclotomic_coeff_one_eq_zero_of_four_dvd
    R _ d hd

theorem cyclotomic_pair_through {R : Type u} [CommRing R] {n d ell q : ℕ}
    (hd : 1 < d) (hfour : 4 ∣ d)
    (hell : Nat.Prime ell) (hq : Nat.Prime q)
    (helld : ¬ ell ∣ d) (hqdell : ¬ q ∣ d * ell)
    (hnell : n < 2 * ell) (hnq : n < q) :
    _root_.OMA.Research.A086811.Truncated.CoeffEqThrough n
      (Polynomial.cyclotomic d R + Polynomial.cyclotomic (d * q) R)
      (Polynomial.cyclotomic (d * ell) R + Polynomial.cyclotomic (d * ell * q) R) :=
  @_root_.OMA.Research.A086811.Truncated.cyclotomic_pair_coeffEqThrough
    R _ n d ell q hd hfour hell hq helld hqdell hnell hnq

theorem cyclotomic_pair_coeff {R : Type u} [CommRing R] {n d ell q : ℕ}
    (hd : 1 < d) (hfour : 4 ∣ d)
    (hell : Nat.Prime ell) (hq : Nat.Prime q)
    (helld : ¬ ell ∣ d) (hqdell : ¬ q ∣ d * ell)
    (hnell : n < 2 * ell) (hnq : n < q) :
    (Polynomial.cyclotomic d R).coeff n + (Polynomial.cyclotomic (d * q) R).coeff n =
      (Polynomial.cyclotomic (d * ell) R).coeff n +
        (Polynomial.cyclotomic (d * ell * q) R).coeff n :=
  @_root_.OMA.Research.A086811.Truncated.cyclotomic_pair_coeff_eq
    R _ n d ell q hd hfour hell hq helld hqdell hnell hnq

end OMA.Research.A086811.Truncated.Guards


#print axioms _root_.OMA.Research.A086811.Truncated.CoeffEqThrough.mul
#print axioms _root_.OMA.Research.A086811.Truncated.Guards.coeffEqThrough_mul
#print axioms _root_.OMA.Research.A086811.Truncated.CoeffEqThrough.inverse_unique
#print axioms _root_.OMA.Research.A086811.Truncated.Guards.coeffEqThrough_inverse_unique
#print axioms _root_.OMA.Research.A086811.Truncated.CoeffEqThrough.reciprocal_pair_sum
#print axioms _root_.OMA.Research.A086811.Truncated.Guards.coeffEqThrough_reciprocal_pair_sum
#print axioms _root_.OMA.Research.A086811.Truncated.expand_coeffEqThrough_one_of_gap
#print axioms _root_.OMA.Research.A086811.Truncated.Guards.expand_gap
#print axioms _root_.OMA.Research.A086811.Truncated.expand_coeffEqThrough_one_of_linear_zero
#print axioms _root_.OMA.Research.A086811.Truncated.Guards.expand_linear_zero
#print axioms _root_.OMA.Research.A086811.Truncated.cyclotomic_coeff_one_eq_zero_of_four_dvd
#print axioms _root_.OMA.Research.A086811.Truncated.Guards.cyclotomic_linear_zero
#print axioms _root_.OMA.Research.A086811.Truncated.cyclotomic_pair_coeffEqThrough
#print axioms _root_.OMA.Research.A086811.Truncated.Guards.cyclotomic_pair_through
#print axioms _root_.OMA.Research.A086811.Truncated.cyclotomic_pair_coeff_eq
#print axioms _root_.OMA.Research.A086811.Truncated.Guards.cyclotomic_pair_coeff
