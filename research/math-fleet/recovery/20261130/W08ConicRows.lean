import Mathlib

/-!
# A quartic obstruction to uniform rectangular-conic radius rows

UNCOMPILED research source until the exact source and every declared axiom
report pass the hosted checker. This module imports only Mathlib. It proves
an algebraic implication for the displayed rational expression; it neither
constructs a geometric normalization nor derives uniform rows from a palette.

The intended geometric substitutions are A = a^2 and K = kappa^2, with U
the distinct squared parameters of the other points on one branch. None of
those geometric facts is assumed implicitly or asserted here.

Mathlib pin: 0df444a360eaa60ab8c11dca51a86af692955474.
-/

open Finset
open scoped Classical

noncomputable section

namespace W08ConicRows

/-- The full rational expression intended to represent a squared circumradius.
Its algebraic definition does not assert a geometric realization. -/
def RadiusSquare (A K u v : ℝ) : ℝ :=
  ((A * u + K) * (A * v + K) * (u * v + K)) / (4 * K * A * u * v)

/-- The quartic obtained by clearing the row-variable denominator.
The real subtractions `card U - 1` and `card U - 2` are not natural subtraction. -/
def RowPolynomial (U : Finset ℝ) (A K C : ℝ) : Polynomial ℝ :=
  Polynomial.C (-A) * Polynomial.X ^ 4 +
  Polynomial.C (A * (∑ v ∈ U, v) + ((U.card : ℝ) - 2) * K) * Polynomial.X ^ 3 +
  Polynomial.C
    (K * (((U.card : ℝ) - 1) * A + (∑ v ∈ U, v)) +
      ((U.card : ℝ) - 1) * K ^ 2 / A + K ^ 2 * (∑ v ∈ U, 1 / v) - 4 * K * C) *
    Polynomial.X ^ 2 +
  Polynomial.C
    (((U.card : ℝ) - 2) * K ^ 2 + K ^ 3 * (∑ v ∈ U, 1 / v) / A) *
    Polynomial.X ^ 1 +
  Polynomial.C (-(K ^ 3) / A) * Polynomial.X ^ 0

private theorem radiusSquare_scaled (A K u v : ℝ)
    (hA : A ≠ 0) (hK : K ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    4 * K * RadiusSquare A K u v =
      (A * u + K) * v + (K ^ 2 + K ^ 3 / (A * u)) * (1 / v) +
        (K * (A + u) + K ^ 2 * (1 / A + 1 / u)) := by
  unfold RadiusSquare
  field_simp [hA, hK, hu, hv] <;> ring

/-- Exact row expansion for an arbitrary finite set of nonzero parameters. -/
theorem scaled_row_formula (U : Finset ℝ) (A K u : ℝ)
    (hA : A ≠ 0) (hK : K ≠ 0) (nonzero : ∀ v ∈ U, v ≠ 0) (hu : u ∈ U) :
    4 * K * (∑ v ∈ U.erase u, RadiusSquare A K u v) =
      -A * u ^ 2 + (A * (∑ v ∈ U, v) + ((U.card : ℝ) - 2) * K) * u +
      K * (((U.card : ℝ) - 1) * A + (∑ v ∈ U, v)) +
      ((U.card : ℝ) - 1) * K ^ 2 / A + K ^ 2 * (∑ v ∈ U, 1 / v) +
      (((U.card : ℝ) - 2) * K ^ 2 + K ^ 3 * (∑ v ∈ U, 1 / v) / A) / u -
      K ^ 3 / (A * u ^ 2) := by
  have hu0 : u ≠ 0 := nonzero u hu
  have sum_values : (∑ v ∈ U.erase u, v) = (∑ v ∈ U, v) - u := by
    have h := Finset.sum_erase_add U (fun v : ℝ => v) hu
    linarith
  have sum_inverses : (∑ v ∈ U.erase u, 1 / v) = (∑ v ∈ U, 1 / v) - 1 / u := by
    have h := Finset.sum_erase_add U (fun v : ℝ => 1 / v) hu
    linarith
  have erased_card : ((U.erase u).card : ℝ) = (U.card : ℝ) - 1 := by
    have hn := Finset.card_erase_add_one hu
    have hr : ((U.erase u).card : ℝ) + 1 = (U.card : ℝ) := by exact_mod_cast hn
    linarith
  calc
    4 * K * (∑ v ∈ U.erase u, RadiusSquare A K u v) =
        ∑ v ∈ U.erase u,
          ((A * u + K) * v + (K ^ 2 + K ^ 3 / (A * u)) * (1 / v) +
            (K * (A + u) + K ^ 2 * (1 / A + 1 / u))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      exact radiusSquare_scaled A K u v hA hK hu0
        (nonzero v (Finset.mem_of_mem_erase hv))
    _ = (A * u + K) * (∑ v ∈ U.erase u, v) +
        (K ^ 2 + K ^ 3 / (A * u)) * (∑ v ∈ U.erase u, 1 / v) +
        ((U.erase u).card : ℝ) * (K * (A + u) + K ^ 2 * (1 / A + 1 / u)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_values, sum_inverses, erased_card]
      field_simp [hA, hu0] <;> ring

private theorem rowPolynomial_natDegree_le (U : Finset ℝ) (A K C : ℝ) :
    (RowPolynomial U A K C).natDegree ≤ 4 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  simp only [RowPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, add_zero]

private theorem rowPolynomial_coeff_four (U : Finset ℝ) (A K C : ℝ) :
    (RowPolynomial U A K C).coeff 4 = -A := by
  simp only [RowPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  norm_num

/-- The quartic evaluation is exactly the cleared difference from a proposed
common row value. Every nonzero hypothesis used in clearing is explicit. -/
theorem row_polynomial_eval (U : Finset ℝ) (A K C u : ℝ)
    (hA : A ≠ 0) (hK : K ≠ 0) (nonzero : ∀ v ∈ U, v ≠ 0) (hu : u ∈ U) :
    (RowPolynomial U A K C).eval u =
      u ^ 2 * (4 * K * (∑ v ∈ U.erase u, RadiusSquare A K u v) - 4 * K * C) := by
  rw [scaled_row_formula U A K u hA hK nonzero hu]
  simp only [RowPolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  field_simp [hA, nonzero u hu] <;> ring

/-- Constant full rational rows force at most four distinct nonzero values.
No geometric or combinatorial premise is used to obtain the row hypothesis. -/
theorem uniform_rows_card_le_four (U : Finset ℝ) (A K C : ℝ)
    (hA : A ≠ 0) (hK : K ≠ 0) (nonzero : ∀ v ∈ U, v ≠ 0)
    (rows : ∀ u ∈ U, (∑ v ∈ U.erase u, RadiusSquare A K u v) = C) :
    U.card ≤ 4 := by
  by_contra hcard
  have many : 4 < U.card := by omega
  have roots : ∀ u ∈ U, (RowPolynomial U A K C).eval u = 0 := by
    intro u hu
    rw [row_polynomial_eval U A K C u hA hK nonzero hu, rows u hu]
    ring
  have zero_poly : RowPolynomial U A K C = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
      (RowPolynomial U A K C) U roots
      (lt_of_le_of_lt (rowPolynomial_natDegree_le U A K C) many)
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 4) zero_poly
  have hneg : -A = 0 := by
    simpa only [rowPolynomial_coeff_four, Polynomial.coeff_zero] using hcoeff
  exact hA (neg_eq_zero.mp hneg)

/-- The eighteen-parameter specialization used by the proposed branch argument. -/
theorem no_uniform_rows_eighteen (U : Finset ℝ) (A K : ℝ)
    (hcard : U.card = 18) (hA : A ≠ 0) (hK : K ≠ 0)
    (nonzero : ∀ v ∈ U, v ≠ 0) :
    ¬ ∃ C : ℝ, ∀ u ∈ U, (∑ v ∈ U.erase u, RadiusSquare A K u v) = C := by
  rintro ⟨C, rows⟩
  have bound := uniform_rows_card_le_four U A K C hA hK nonzero rows
  omega

/-- Positivity supplies all the nonzero hypotheses in the squared-parameter
application; the statement still assumes no geometric realization. -/
theorem positive_no_uniform_rows_eighteen (U : Finset ℝ) (A K : ℝ)
    (hcard : U.card = 18) (hA : 0 < A) (hK : 0 < K)
    (positive : ∀ v ∈ U, 0 < v) :
    ¬ ∃ C : ℝ, ∀ u ∈ U, (∑ v ∈ U.erase u, RadiusSquare A K u v) = C := by
  apply no_uniform_rows_eighteen U A K hcard (ne_of_gt hA) (ne_of_gt hK)
  intro v hv
  exact ne_of_gt (positive v hv)

end W08ConicRows

namespace W08ConicRowsGuards

/-- Independently expanded row expression and its exact finite-sum formula. -/
theorem scaled_row_explicit (U : Finset ℝ) (A K u : ℝ)
    (hA : A ≠ 0) (hK : K ≠ 0) (nonzero : ∀ v ∈ U, v ≠ 0) (hu : u ∈ U) :
    4 * K * (∑ v ∈ U.erase u,
      ((A * u + K) * (A * v + K) * (u * v + K)) / (4 * K * A * u * v)) =
      -A * u ^ 2 + (A * (∑ v ∈ U, v) + ((U.card : ℝ) - 2) * K) * u +
      K * (((U.card : ℝ) - 1) * A + (∑ v ∈ U, v)) +
      ((U.card : ℝ) - 1) * K ^ 2 / A + K ^ 2 * (∑ v ∈ U, 1 / v) +
      (((U.card : ℝ) - 2) * K ^ 2 + K ^ 3 * (∑ v ∈ U, 1 / v) / A) / u -
      K ^ 3 / (A * u ^ 2) :=
  _root_.W08ConicRows.scaled_row_formula U A K u hA hK nonzero hu

/-- The coefficient-cleared expression is displayed independently of the
candidate polynomial definition, together with the full rational row. -/
theorem cleared_row_explicit (U : Finset ℝ) (A K C u : ℝ)
    (hA : A ≠ 0) (hK : K ≠ 0) (nonzero : ∀ v ∈ U, v ≠ 0) (hu : u ∈ U) :
    -A * u ^ 4 + (A * (∑ v ∈ U, v) + ((U.card : ℝ) - 2) * K) * u ^ 3 +
      (K * (((U.card : ℝ) - 1) * A + (∑ v ∈ U, v)) +
        ((U.card : ℝ) - 1) * K ^ 2 / A + K ^ 2 * (∑ v ∈ U, 1 / v) - 4 * K * C) *
        u ^ 2 +
      (((U.card : ℝ) - 2) * K ^ 2 + K ^ 3 * (∑ v ∈ U, 1 / v) / A) * u -
      K ^ 3 / A =
      u ^ 2 * (4 * K * (∑ v ∈ U.erase u,
        ((A * u + K) * (A * v + K) * (u * v + K)) / (4 * K * A * u * v)) -
        4 * K * C) := by
  have candidate := _root_.W08ConicRows.row_polynomial_eval U A K C u hA hK nonzero hu
  simpa only [_root_.W08ConicRows.RowPolynomial, _root_.W08ConicRows.RadiusSquare,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, pow_one, pow_zero, mul_one, neg_div, sub_eq_add_neg] using candidate

theorem card_bound_explicit (U : Finset ℝ) (A K C : ℝ)
    (hA : A ≠ 0) (hK : K ≠ 0) (nonzero : ∀ v ∈ U, v ≠ 0)
    (rows : ∀ u ∈ U, (∑ v ∈ U.erase u,
      ((A * u + K) * (A * v + K) * (u * v + K)) / (4 * K * A * u * v)) = C) :
    U.card ≤ 4 :=
  _root_.W08ConicRows.uniform_rows_card_le_four U A K C hA hK nonzero rows

theorem eighteen_explicit (U : Finset ℝ) (A K : ℝ)
    (hcard : U.card = 18) (hA : A ≠ 0) (hK : K ≠ 0)
    (nonzero : ∀ v ∈ U, v ≠ 0) :
    ¬ ∃ C : ℝ, ∀ u ∈ U, (∑ v ∈ U.erase u,
      ((A * u + K) * (A * v + K) * (u * v + K)) / (4 * K * A * u * v)) = C :=
  _root_.W08ConicRows.no_uniform_rows_eighteen U A K hcard hA hK nonzero

theorem positive_eighteen_explicit (U : Finset ℝ) (A K : ℝ)
    (hcard : U.card = 18) (hA : 0 < A) (hK : 0 < K)
    (positive : ∀ v ∈ U, 0 < v) :
    ¬ ∃ C : ℝ, ∀ u ∈ U, (∑ v ∈ U.erase u,
      ((A * u + K) * (A * v + K) * (u * v + K)) / (4 * K * A * u * v)) = C :=
  _root_.W08ConicRows.positive_no_uniform_rows_eighteen U A K hcard hA hK positive

end W08ConicRowsGuards

end

#print axioms _root_.W08ConicRows.scaled_row_formula
#print axioms _root_.W08ConicRows.row_polynomial_eval
#print axioms _root_.W08ConicRows.uniform_rows_card_le_four
#print axioms _root_.W08ConicRows.no_uniform_rows_eighteen
#print axioms _root_.W08ConicRows.positive_no_uniform_rows_eighteen
#print axioms _root_.W08ConicRowsGuards.scaled_row_explicit
#print axioms _root_.W08ConicRowsGuards.cleared_row_explicit
#print axioms _root_.W08ConicRowsGuards.card_bound_explicit
#print axioms _root_.W08ConicRowsGuards.eighteen_explicit
#print axioms _root_.W08ConicRowsGuards.positive_eighteen_explicit
