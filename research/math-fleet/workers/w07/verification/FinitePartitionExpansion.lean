import PartitionAlgebra

/-!
# Finite polynomial expansion over multiplicity vectors

This module proves the coefficient/partition algebra with finite polynomials.
Part index i : Fin n represents the positive part i.val + 1. A multiplicity
vector has entries in Fin (n+1), and the partition condition is the exact
weighted sum n. No partition-library enumeration or power-series inverse is
required for this algebraic step.

The final theorem expresses the degree-n coefficient of a finite Euler product
and its sign-reversed partner using the already defined
`symmetrizedContribution`, restricted to the positive-multiplicity support.

This is NOT yet a cyclotomic coefficient expansion: identifying the finite
Euler product with the normalized cyclotomic polynomial through degree n
remains a separate, explicitly unproved bridge. No such identity is assumed
as a theorem in this file.

Status at authoring: complete draft proof scripts, pending native Lean check.

Public API references:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Ring/Finset.html#Fintype.prod_sum
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Polynomial/Basic.html#Polynomial.monomial_mul_monomial
-/

open Polynomial
open scoped BigOperators

noncomputable section

namespace OMA.Research.A086811

/-- Finite bounded multiplicities for the parts 1,...,n. -/
abbrev MultiplicityVector (n : ℕ) := Fin n → Fin (n + 1)

def multiplicityWeight {n : ℕ} (m : MultiplicityVector n) : ℕ :=
  ∑ i : Fin n, (i.val + 1) * (m i).val

def partitionVectors (n : ℕ) : Finset (MultiplicityVector n) := by
  classical
  exact Finset.univ.filter (fun m => multiplicityWeight m = n)

def multiplicitySupport {n : ℕ} (m : MultiplicityVector n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => 0 < (m i).val)

theorem mem_partitionVectors_iff {n : ℕ} (m : MultiplicityVector n) :
    m ∈ partitionVectors n ↔ multiplicityWeight m = n := by
  classical
  simp [partitionVectors]

theorem mem_multiplicitySupport_iff {n : ℕ} (m : MultiplicityVector n) (i : Fin n) :
    i ∈ multiplicitySupport m ↔ 0 < (m i).val := by
  simp [multiplicitySupport]

theorem multiplicity_zero_of_not_mem_support {n : ℕ}
    (m : MultiplicityVector n) (i : Fin n) (hi : i ∉ multiplicitySupport m) :
    (m i).val = 0 := by
  have hnot : ¬ 0 < (m i).val := by
    simpa only [mem_multiplicitySupport_iff] using hi
  omega

/-- The weighted-support identity is the precise input needed by PrimeAvoidance. -/
theorem partition_weight_on_support {n : ℕ} (m : MultiplicityVector n)
    (hm : m ∈ partitionVectors n) :
    (∑ i ∈ multiplicitySupport m, (m i).val * (i.val + 1)) = n := by
  have hw : multiplicityWeight m = n := (mem_partitionVectors_iff m).mp hm
  have hsum : (∑ i ∈ multiplicitySupport m, (i.val + 1) * (m i).val) =
      ∑ i : Fin n, (i.val + 1) * (m i).val := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    rw [multiplicity_zero_of_not_mem_support m i hnot, Nat.mul_zero]
  simpa only [Nat.mul_comm] using hsum.trans hw

theorem partition_support_nonempty {n : ℕ} (hn : 0 < n)
    (m : MultiplicityVector n) (hm : m ∈ partitionVectors n) :
    (multiplicitySupport m).Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  intro he
  have hsum := partition_weight_on_support m hm
  rw [he, Finset.sum_empty] at hsum
  omega

/-- The geometric truncation for one Euler factor, using the explicit table. -/
def finiteEulerFactor (n j : ℕ) (z : ℤ) : ℤ[X] :=
  ∑ k : Fin (n + 1), Polynomial.monomial (j * k.val) (factorCoeff z k.val)

def finiteEulerProduct (n : ℕ) (ν : Fin n → ℤ) : ℤ[X] :=
  ∏ i : Fin n, finiteEulerFactor n (i.val + 1) (ν i)

/-- Multiplying monomials adds degrees and multiplies coefficients. -/
theorem finite_prod_monomial {ι : Type*} (s : Finset ι)
    (degrees : ι → ℕ) (coefficients : ι → ℤ) :
    (∏ i ∈ s, Polynomial.monomial (degrees i) (coefficients i)) =
      Polynomial.monomial (∑ i ∈ s, degrees i) (∏ i ∈ s, coefficients i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.monomial_zero_one]
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih,
        Polynomial.monomial_mul_monomial]

/-- The coefficient expansion of the finite product uses precisely the vectors
whose weighted degree is n. This holds for arbitrary integer exponents because
it is an identity about the explicit finite factors, not an analytic claim. -/
theorem finiteEulerProduct_coeff (n : ℕ) (ν : Fin n → ℤ) :
    (finiteEulerProduct n ν).coeff n =
      ∑ m ∈ partitionVectors n, ∏ i : Fin n, factorCoeff (ν i) (m i).val := by
  classical
  unfold finiteEulerProduct finiteEulerFactor
  rw [Fintype.prod_sum, Polynomial.finsetSum_coeff]
  calc
    (∑ m : MultiplicityVector n,
        (∏ i : Fin n,
          Polynomial.monomial ((i.val + 1) * (m i).val)
            (factorCoeff (ν i) (m i).val)).coeff n) =
        ∑ m : MultiplicityVector n,
          if multiplicityWeight m = n then
            ∏ i : Fin n, factorCoeff (ν i) (m i).val else 0 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [finite_prod_monomial, Polynomial.coeff_monomial_apply]
      rfl
    _ = ∑ m ∈ partitionVectors n,
        ∏ i : Fin n, factorCoeff (ν i) (m i).val := by
      simp only [partitionVectors, Finset.sum_filter]

/-- Zero multiplicities contribute the factor 1, so only the support matters. -/
theorem prod_factorCoeff_eq_prod_support {n : ℕ}
    (ν : Fin n → ℤ) (m : MultiplicityVector n) :
    (∏ i : Fin n, factorCoeff (ν i) (m i).val) =
      ∏ i ∈ multiplicitySupport m, factorCoeff (ν i) (m i).val := by
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i hi hnot
  rw [multiplicity_zero_of_not_mem_support m i hnot, factorCoeff_at_zero]

/-- Exact finite partition expansion in the form consumed by PartitionAlgebra.
No cyclotomic identification or parity assertion is included in this theorem. -/
theorem finiteEulerPair_coeff_partition_sum (n : ℕ) (ν : Fin n → ℤ) :
    (finiteEulerProduct n ν + finiteEulerProduct n (fun i => -ν i)).coeff n =
      ∑ m ∈ partitionVectors n,
        symmetrizedContribution (multiplicitySupport m) ν (fun i => (m i).val) := by
  classical
  rw [Polynomial.coeff_add, finiteEulerProduct_coeff, finiteEulerProduct_coeff,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  unfold symmetrizedContribution
  rw [prod_factorCoeff_eq_prod_support, prod_factorCoeff_eq_prod_support]

end OMA.Research.A086811

end
