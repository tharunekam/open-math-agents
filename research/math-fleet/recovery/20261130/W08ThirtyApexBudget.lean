import Mathlib

/-!
# Conditional arithmetic for the proposed thirty-apex bound

UNCOMPILED until the exact source and all declared axiom reports pass a
hosted check. This Mathlib-only module assumes the complete 24/12 incidence
disjunction explicitly. It neither proves an apex cap nor imports geometry.

The coefficient-12 collision budget is essential. The notes include a
counterexample to omitting it from the first disjunct. The primitive wrapper
therefore includes the original refined inequality as a separate premise.

Only natural-number arithmetic is used. In P - 153, subtraction is the
usual truncated natural subtraction, and both branches are handled explicitly.
-/

namespace W08ThirtyApexBudget

/-- The complete pair of raw budgets and the strengthened incidence
disjunction imply the weighted excess threshold. -/
theorem weighted_excess (EX deficit t q I P : _root_.Nat)
    (base : 23310 + 21 * deficit + 50 * t + 238 * q ≤ EX)
    (fan : 45288 + 19 * deficit + 50 * t + 226 * q ≤ EX + 4 * I)
    (support : P ≤ t)
    (incidence : I ≤ 24 * P ∨ I ≤ 30 * min P 153 + 12 * (P - 153)) :
    34578 + 19 * deficit + 226 * q ≤ EX := by
  rcases incidence with small | concentrated
  · by_cases ht : t ≤ 228
    · omega
    · omega
  · by_cases hP : P ≤ 153
    · rw [min_eq_left hP, Nat.sub_eq_zero_of_le hP] at concentrated
      omega
    · have hlarge : 153 ≤ P := by omega
      have hsub : P - 153 + 153 = P := Nat.sub_add_cancel hlarge
      rw [min_eq_right hlarge] at concentrated
      omega

/-- Derive both raw budgets from the primitive counts, retaining the
refined coefficient-12 inequality explicitly, then obtain the weighted bound. -/
theorem budgets_from_counts (E d A t q EX deficit I P : _root_.Nat)
    (shadow : 389277 ≤ E + 25 * d)
    (refined : 2 * E + 4 * A ≤ 279720 + EX + 12 * q)
    (fan_count : 2 * E + 6 * A ≤ 303030 + EX + 24 * q + 4 * I)
    (collision : A = 2 * d + 2 * t + 10 * q)
    (cap : A + deficit ≤ 22644)
    (support : P ≤ t)
    (incidence : I ≤ 24 * P ∨ I ≤ 30 * min P 153 + 12 * (P - 153)) :
    (23310 + 21 * deficit + 50 * t + 238 * q ≤ EX) ∧
    (45288 + 19 * deficit + 50 * t + 226 * q ≤ EX + 4 * I) ∧
    (34578 + 19 * deficit + 226 * q ≤ EX) := by
  have base : 23310 + 21 * deficit + 50 * t + 238 * q ≤ EX := by omega
  have fan : 45288 + 19 * deficit + 50 * t + 226 * q ≤ EX + 4 * I := by omega
  exact ⟨base, fan, weighted_excess EX deficit t q I P base fan support incidence⟩

/-- The dense-pair cap is an explicit premise; its geometric interpretation
and the strengthened incidence estimate are not proved by this arithmetic file. -/
theorem dense_pair_count_ge_41 (EX deficit t q I P N : _root_.Nat)
    (base : 23310 + 21 * deficit + 50 * t + 238 * q ≤ EX)
    (fan : 45288 + 19 * deficit + 50 * t + 226 * q ≤ EX + 4 * I)
    (support : P ≤ t)
    (incidence : I ≤ 24 * P ∨ I ≤ 30 * min P 153 + 12 * (P - 153))
    (dense_cap : EX ≤ 864 * N) :
    41 ≤ N := by
  have lower := weighted_excess EX deficit t q I P base fan support incidence
  omega

/-- An exact scalar model attaining EX=34578 and N=41 under every displayed
primitive premise. It does not assert a planar or color-class realization. -/
theorem scalar_witness :
    let E : _root_.Nat := 110052
    let d : _root_.Nat := 11169
    let A : _root_.Nat := 22644
    let t : _root_.Nat := 153
    let q : _root_.Nat := 0
    let EX : _root_.Nat := 34578
    let deficit : _root_.Nat := 0
    let I : _root_.Nat := 4590
    let P : _root_.Nat := 153
    let N : _root_.Nat := 41
    (389277 ≤ E + 25 * d) ∧
    (2 * E + 4 * A ≤ 279720 + EX + 12 * q) ∧
    (2 * E + 6 * A ≤ 303030 + EX + 24 * q + 4 * I) ∧
    (A = 2 * d + 2 * t + 10 * q) ∧
    (A + deficit ≤ 22644) ∧
    (P ≤ t) ∧
    (I ≤ 24 * P ∨ I ≤ 30 * min P 153 + 12 * (P - 153)) ∧
    (¬ I ≤ 24 * P) ∧
    (23310 + 21 * deficit + 50 * t + 238 * q ≤ EX) ∧
    (45288 + 19 * deficit + 50 * t + 226 * q ≤ EX + 4 * I) ∧
    (34578 + 19 * deficit + 226 * q = EX) ∧
    (EX ≤ 864 * N) ∧
    (41 ≤ N) := by
  norm_num

end W08ThirtyApexBudget

namespace W08ThirtyApexBudgetGuards

theorem weighted_exact (EX deficit t q I P : _root_.Nat)
    (base : 23310 + 21 * deficit + 50 * t + 238 * q ≤ EX)
    (fan : 45288 + 19 * deficit + 50 * t + 226 * q ≤ EX + 4 * I)
    (support : P ≤ t)
    (incidence : I ≤ 24 * P ∨ I ≤ 30 * min P 153 + 12 * (P - 153)) :
    34578 + 19 * deficit + 226 * q ≤ EX :=
  _root_.W08ThirtyApexBudget.weighted_excess EX deficit t q I P
    base fan support incidence

/-- Independent primitive specification, including the indispensable refined
inequality and both raw budgets as conclusions. -/
theorem counts_exact (E d A t q EX deficit I P : _root_.Nat)
    (shadow : 389277 ≤ E + 25 * d)
    (refined : 2 * E + 4 * A ≤ 279720 + EX + 12 * q)
    (fan_count : 2 * E + 6 * A ≤ 303030 + EX + 24 * q + 4 * I)
    (collision : A = 2 * d + 2 * t + 10 * q)
    (cap : A + deficit ≤ 22644)
    (support : P ≤ t)
    (incidence : I ≤ 24 * P ∨ I ≤ 30 * min P 153 + 12 * (P - 153)) :
    (23310 + 21 * deficit + 50 * t + 238 * q ≤ EX) ∧
    (45288 + 19 * deficit + 50 * t + 226 * q ≤ EX + 4 * I) ∧
    (34578 + 19 * deficit + 226 * q ≤ EX) :=
  _root_.W08ThirtyApexBudget.budgets_from_counts E d A t q EX deficit I P
    shadow refined fan_count collision cap support incidence

theorem dense_count_exact (EX deficit t q I P N : _root_.Nat)
    (base : 23310 + 21 * deficit + 50 * t + 238 * q ≤ EX)
    (fan : 45288 + 19 * deficit + 50 * t + 226 * q ≤ EX + 4 * I)
    (support : P ≤ t)
    (incidence : I ≤ 24 * P ∨ I ≤ 30 * min P 153 + 12 * (P - 153))
    (dense_cap : EX ≤ 864 * N) :
    41 ≤ N :=
  _root_.W08ThirtyApexBudget.dense_pair_count_ge_41 EX deficit t q I P N
    base fan support incidence dense_cap

theorem witness_exact :
    let E : _root_.Nat := 110052
    let d : _root_.Nat := 11169
    let A : _root_.Nat := 22644
    let t : _root_.Nat := 153
    let q : _root_.Nat := 0
    let EX : _root_.Nat := 34578
    let deficit : _root_.Nat := 0
    let I : _root_.Nat := 4590
    let P : _root_.Nat := 153
    let N : _root_.Nat := 41
    (389277 ≤ E + 25 * d) ∧
    (2 * E + 4 * A ≤ 279720 + EX + 12 * q) ∧
    (2 * E + 6 * A ≤ 303030 + EX + 24 * q + 4 * I) ∧
    (A = 2 * d + 2 * t + 10 * q) ∧
    (A + deficit ≤ 22644) ∧
    (P ≤ t) ∧
    (I ≤ 24 * P ∨ I ≤ 30 * min P 153 + 12 * (P - 153)) ∧
    (¬ I ≤ 24 * P) ∧
    (23310 + 21 * deficit + 50 * t + 238 * q ≤ EX) ∧
    (45288 + 19 * deficit + 50 * t + 226 * q ≤ EX + 4 * I) ∧
    (34578 + 19 * deficit + 226 * q = EX) ∧
    (EX ≤ 864 * N) ∧
    (41 ≤ N) :=
  _root_.W08ThirtyApexBudget.scalar_witness

end W08ThirtyApexBudgetGuards

#print axioms _root_.W08ThirtyApexBudget.weighted_excess
#print axioms _root_.W08ThirtyApexBudget.budgets_from_counts
#print axioms _root_.W08ThirtyApexBudget.dense_pair_count_ge_41
#print axioms _root_.W08ThirtyApexBudget.scalar_witness
#print axioms _root_.W08ThirtyApexBudgetGuards.weighted_exact
#print axioms _root_.W08ThirtyApexBudgetGuards.counts_exact
#print axioms _root_.W08ThirtyApexBudgetGuards.dense_count_exact
#print axioms _root_.W08ThirtyApexBudgetGuards.witness_exact
