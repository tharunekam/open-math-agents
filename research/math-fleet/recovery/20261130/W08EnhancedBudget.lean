import Mathlib

/-!
# Conditional arithmetic consequences of the proposed I <= 33*d22 bound

UNCOMPILED until an exact-file hosted check and axiom reports are recorded.
This pure Mathlib module imports no draft geometric result. The cycle cap and
all counting budgets are explicit hypotheses. No catalogue theorem, geometric
realization of the numerical witness, or new solution of the known one-dense
branch is claimed.

The original budget constants and hypotheses are those of the pinned W08
CollisionBudget.lean at project commit
9022c04362ddea54f83818720ab39cf3251986c7, Git blob
9bb6440afaf9b962473406ef884e4c22fd0778ea.
-/

namespace W08EnhancedBudget

/-- Eliminate I from the original fan-cycle budget using the proposed cap.
The cap is an explicit input, not a geometric theorem asserted here. -/
theorem fan_budget_of_cycle_cap (EX deficit d22 d4 I : _root_.Nat)
    (fan : 45288 + 19 * deficit + 50 * d22 + 226 * d4 ≤ EX + 4 * I)
    (cycles : I ≤ 33 * d22) :
    45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22 := by
  omega

/-- The same enhanced budget directly from the original uneliminated counts. -/
theorem fan_budget_from_counts (E d A d22 d4 EX deficit I : _root_.Nat)
    (shadow : 389277 ≤ E + 25 * d)
    (fan : 2 * E + 6 * A ≤ 303030 + EX + 24 * d4 + 4 * I)
    (collision : A = 2 * d + 2 * d22 + 10 * d4)
    (cap : A + deficit ≤ 22644)
    (cycles : I ≤ 33 * d22) :
    45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22 := by
  have eliminated : 45288 + 19 * deficit + 50 * d22 + 226 * d4 ≤ EX + 4 * I := by
    omega
  exact fan_budget_of_cycle_cap EX deficit d22 d4 I eliminated cycles

/-- The two budgets force this integer threshold. The split is at d22=166:
the lower branch gives EX>=31676; the upper branch gives EX>=31660. -/
theorem excess_ge_31660 (EX deficit d22 d4 : _root_.Nat)
    (base : 23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX)
    (enhanced : 45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22) :
    31660 ≤ EX := by
  by_cases h : d22 ≤ 166
  · omega
  · omega

/-- With an independently supplied EX<=864*N cap, at least 37 counted dense
objects are necessary. This theorem does not identify N with a geometric count. -/
theorem dense_count_ge_37 (EX deficit d22 d4 N : _root_.Nat)
    (base : 23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX)
    (enhanced : 45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22)
    (dense_cap : EX ≤ 864 * N) :
    37 ≤ N := by
  have lower := excess_ge_31660 EX deficit d22 d4 base enhanced
  omega

/-- A cross-check under the existing one-dense EX cap. This is a conditional
arithmetic consequence, not a new solution of that previously known branch. -/
theorem one_dense_crosscheck (EX deficit d22 d4 : _root_.Nat)
    (base : 23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX)
    (enhanced : 45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22)
    (one_dense_cap : EX ≤ 31968) :
    2672 * deficit + 30816 * d4 ≤ 43956 ∧ deficit ≤ 16 ∧ d4 ≤ 1 := by
  have weighted : 2672 * deficit + 30816 * d4 ≤ 43956 := by omega
  exact ⟨weighted, by omega, by omega⟩

/-- An exact natural-number model of the strengthened arithmetic relaxation.
It attains EX=31660 while satisfying the original primitive budgets, the new
cycle cap, the additional weighted inequalities, and N=37. It is not a planar
configuration or a counterexample to the geometric conjecture. -/
theorem arithmetic_witness :
    ∃ E d A d22 d4 EX deficit I E1 N : _root_.Nat,
      E = 110402 ∧ d = 11155 ∧ A = 22644 ∧ d22 = 167 ∧ d4 = 0 ∧
      EX = 31660 ∧ deficit = 0 ∧ I = 5495 ∧ E1 = 265424 ∧ N = 37 ∧
      389277 ≤ E + 25 * d ∧
      2 * E + 4 * A ≤ 279720 + EX + 12 * d4 ∧
      2 * E + 6 * A ≤ 303030 + EX + 24 * d4 + 4 * I ∧
      A = 2 * d + 2 * d22 + 10 * d4 ∧
      A + deficit ≤ 22644 ∧ I ≤ 33 * d22 ∧
      23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX ∧
      45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22 ∧
      778554 ≤ 46 * d + E1 ∧ E1 + 18 * deficit ≤ 803862 ∧
      EX ≤ 31968 ∧ EX ≤ 864 * N := by
  refine ⟨110402, 11155, 22644, 167, 0, 31660, 0, 5495, 265424, 37, ?_⟩
  norm_num

end W08EnhancedBudget

/-! Independently written explicit target guards. -/
namespace W08EnhancedBudgetGuards

theorem fan_budget_exact :
    ∀ EX deficit d22 d4 I : _root_.Nat,
      (45288 + 19 * deficit + 50 * d22 + 226 * d4 ≤ EX + 4 * I) →
      (I ≤ 33 * d22) →
      45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22 :=
  @_root_.W08EnhancedBudget.fan_budget_of_cycle_cap

theorem counts_budget_exact :
    ∀ E d A d22 d4 EX deficit I : _root_.Nat,
      (389277 ≤ E + 25 * d) →
      (2 * E + 6 * A ≤ 303030 + EX + 24 * d4 + 4 * I) →
      (A = 2 * d + 2 * d22 + 10 * d4) →
      (A + deficit ≤ 22644) →
      (I ≤ 33 * d22) →
      45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22 :=
  @_root_.W08EnhancedBudget.fan_budget_from_counts

theorem excess_exact :
    ∀ EX deficit d22 d4 : _root_.Nat,
      (23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX) →
      (45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22) →
      31660 ≤ EX :=
  @_root_.W08EnhancedBudget.excess_ge_31660

theorem dense_count_exact :
    ∀ EX deficit d22 d4 N : _root_.Nat,
      (23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX) →
      (45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22) →
      (EX ≤ 864 * N) →
      37 ≤ N :=
  @_root_.W08EnhancedBudget.dense_count_ge_37

theorem one_dense_exact :
    ∀ EX deficit d22 d4 : _root_.Nat,
      (23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX) →
      (45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22) →
      (EX ≤ 31968) →
      2672 * deficit + 30816 * d4 ≤ 43956 ∧ deficit ≤ 16 ∧ d4 ≤ 1 :=
  @_root_.W08EnhancedBudget.one_dense_crosscheck

theorem witness_exact :
    ∃ E d A d22 d4 EX deficit I E1 N : _root_.Nat,
      E = 110402 ∧ d = 11155 ∧ A = 22644 ∧ d22 = 167 ∧ d4 = 0 ∧
      EX = 31660 ∧ deficit = 0 ∧ I = 5495 ∧ E1 = 265424 ∧ N = 37 ∧
      389277 ≤ E + 25 * d ∧
      2 * E + 4 * A ≤ 279720 + EX + 12 * d4 ∧
      2 * E + 6 * A ≤ 303030 + EX + 24 * d4 + 4 * I ∧
      A = 2 * d + 2 * d22 + 10 * d4 ∧
      A + deficit ≤ 22644 ∧ I ≤ 33 * d22 ∧
      23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX ∧
      45288 + 19 * deficit + 226 * d4 ≤ EX + 82 * d22 ∧
      778554 ≤ 46 * d + E1 ∧ E1 + 18 * deficit ≤ 803862 ∧
      EX ≤ 31968 ∧ EX ≤ 864 * N :=
  _root_.W08EnhancedBudget.arithmetic_witness

end W08EnhancedBudgetGuards

#print axioms _root_.W08EnhancedBudget.fan_budget_of_cycle_cap
#print axioms _root_.W08EnhancedBudget.fan_budget_from_counts
#print axioms _root_.W08EnhancedBudget.excess_ge_31660
#print axioms _root_.W08EnhancedBudget.dense_count_ge_37
#print axioms _root_.W08EnhancedBudget.one_dense_crosscheck
#print axioms _root_.W08EnhancedBudget.arithmetic_witness
#print axioms _root_.W08EnhancedBudgetGuards.fan_budget_exact
#print axioms _root_.W08EnhancedBudgetGuards.counts_budget_exact
#print axioms _root_.W08EnhancedBudgetGuards.excess_exact
#print axioms _root_.W08EnhancedBudgetGuards.dense_count_exact
#print axioms _root_.W08EnhancedBudgetGuards.one_dense_exact
#print axioms _root_.W08EnhancedBudgetGuards.witness_exact

/-!
## New conditional hyperbola arithmetic

The preceding 7,319-byte source prefix was checked at SHA256
c4bf504f83da7d054153ce199fbd661bd2311ac8374a76c2cfd75d37f9c83efe.
The following additions are UNCOMPILED until their own exact-byte check.

The improved 29/7 hyperbola disjunction is an explicit hypothesis below.
The original pinned geometric disjunction has coefficients 31/9; this module
does not assert the proposed geometric strengthening or import its proof.
-/

namespace W08EnhancedBudget

/-- The improved hyperbola disjunction and the two existing budgets imply a
weighted lower bound. The support bound and improved disjunction are explicit
inputs; this is solely a natural-number arithmetic theorem. -/
theorem hyperbola_budget_weighted (EX deficit d22 d4 I P : _root_.Nat)
    (base : 23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX)
    (fan : 45288 + 19 * deficit + 50 * d22 + 226 * d4 ≤ EX + 4 * I)
    (support : P ≤ d22)
    (hyperbola : I ≤ 29 * P ∨ I ≤ 33 * min P 153 + 7 * (P - 153)) :
    32742 + 19 * deficit + 226 * d4 ≤ EX := by
  rcases hyperbola with small | concentrated
  · by_cases h : d22 ≤ 189
    · omega
    · omega
  · by_cases h : P ≤ 153
    · rw [min_eq_left h, Nat.sub_eq_zero_of_le h] at concentrated
      omega
    · have hP : 153 ≤ P := by omega
      have hsub : P - 153 + 153 = P := Nat.sub_add_cancel hP
      rw [min_eq_right hP] at concentrated
      omega

/-- The same explicit arithmetic hypotheses force at least 38 counted dense
objects once the independently supplied EX<=864*N cap is imposed. -/
theorem hyperbola_dense_count_ge_38 (EX deficit d22 d4 I P N : _root_.Nat)
    (base : 23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX)
    (fan : 45288 + 19 * deficit + 50 * d22 + 226 * d4 ≤ EX + 4 * I)
    (support : P ≤ d22)
    (hyperbola : I ≤ 29 * P ∨ I ≤ 33 * min P 153 + 7 * (P - 153))
    (dense_cap : EX ≤ 864 * N) :
    38 ≤ N := by
  have lower := hyperbola_budget_weighted EX deficit d22 d4 I P
    base fan support hyperbola
  omega

/-- An exact model of the scalar constraints with EX=32742 and N=38. The
second hyperbola disjunct holds, while the first does not. This witness does
not assert a geometric realization or an exact decomposition into individual
dense-class contributions. In particular it imposes no one-dense upper cap. -/
theorem hyperbola_scalar_witness :
    ∃ E d A d22 d4 EX deficit I P E1 N : _root_.Nat,
      E = 110052 ∧ d = 11169 ∧ A = 22644 ∧ d22 = 153 ∧ d4 = 0 ∧
      EX = 32742 ∧ deficit = 0 ∧ I = 5049 ∧ P = 153 ∧ E1 = 264780 ∧ N = 38 ∧
      389277 ≤ E + 25 * d ∧
      2 * E + 4 * A ≤ 279720 + EX + 12 * d4 ∧
      2 * E + 6 * A ≤ 303030 + EX + 24 * d4 + 4 * I ∧
      A = 2 * d + 2 * d22 + 10 * d4 ∧
      A + deficit ≤ 22644 ∧ P ≤ d22 ∧ I ≤ 33 * d22 ∧
      (I ≤ 29 * P ∨ I ≤ 33 * min P 153 + 7 * (P - 153)) ∧
      ¬ I ≤ 29 * P ∧
      23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX ∧
      45288 + 19 * deficit + 50 * d22 + 226 * d4 ≤ EX + 4 * I ∧
      32742 + 19 * deficit + 226 * d4 ≤ EX ∧
      E1 = 2 * E + 4 * d ∧
      778554 ≤ 46 * d + E1 ∧ E1 + 18 * deficit ≤ 803862 ∧
      EX ≤ 864 * N := by
  refine ⟨110052, 11169, 22644, 153, 0, 32742, 0, 5049, 153, 264780, 38, ?_⟩
  norm_num

end W08EnhancedBudget

namespace W08EnhancedBudgetGuards

theorem hyperbola_weighted_exact :
    ∀ EX deficit d22 d4 I P : _root_.Nat,
      (23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX) →
      (45288 + 19 * deficit + 50 * d22 + 226 * d4 ≤ EX + 4 * I) →
      (P ≤ d22) →
      (I ≤ 29 * P ∨ I ≤ 33 * min P 153 + 7 * (P - 153)) →
      32742 + 19 * deficit + 226 * d4 ≤ EX :=
  @_root_.W08EnhancedBudget.hyperbola_budget_weighted

theorem hyperbola_dense_count_exact :
    ∀ EX deficit d22 d4 I P N : _root_.Nat,
      (23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX) →
      (45288 + 19 * deficit + 50 * d22 + 226 * d4 ≤ EX + 4 * I) →
      (P ≤ d22) →
      (I ≤ 29 * P ∨ I ≤ 33 * min P 153 + 7 * (P - 153)) →
      (EX ≤ 864 * N) →
      38 ≤ N :=
  @_root_.W08EnhancedBudget.hyperbola_dense_count_ge_38

theorem hyperbola_witness_exact :
    ∃ E d A d22 d4 EX deficit I P E1 N : _root_.Nat,
      E = 110052 ∧ d = 11169 ∧ A = 22644 ∧ d22 = 153 ∧ d4 = 0 ∧
      EX = 32742 ∧ deficit = 0 ∧ I = 5049 ∧ P = 153 ∧ E1 = 264780 ∧ N = 38 ∧
      389277 ≤ E + 25 * d ∧
      2 * E + 4 * A ≤ 279720 + EX + 12 * d4 ∧
      2 * E + 6 * A ≤ 303030 + EX + 24 * d4 + 4 * I ∧
      A = 2 * d + 2 * d22 + 10 * d4 ∧
      A + deficit ≤ 22644 ∧ P ≤ d22 ∧ I ≤ 33 * d22 ∧
      (I ≤ 29 * P ∨ I ≤ 33 * min P 153 + 7 * (P - 153)) ∧
      ¬ I ≤ 29 * P ∧
      23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX ∧
      45288 + 19 * deficit + 50 * d22 + 226 * d4 ≤ EX + 4 * I ∧
      32742 + 19 * deficit + 226 * d4 ≤ EX ∧
      E1 = 2 * E + 4 * d ∧
      778554 ≤ 46 * d + E1 ∧ E1 + 18 * deficit ≤ 803862 ∧
      EX ≤ 864 * N :=
  _root_.W08EnhancedBudget.hyperbola_scalar_witness

end W08EnhancedBudgetGuards

#print axioms _root_.W08EnhancedBudget.hyperbola_budget_weighted
#print axioms _root_.W08EnhancedBudget.hyperbola_dense_count_ge_38
#print axioms _root_.W08EnhancedBudget.hyperbola_scalar_witness
#print axioms _root_.W08EnhancedBudgetGuards.hyperbola_weighted_exact
#print axioms _root_.W08EnhancedBudgetGuards.hyperbola_dense_count_exact
#print axioms _root_.W08EnhancedBudgetGuards.hyperbola_witness_exact
