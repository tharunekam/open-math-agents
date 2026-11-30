/-!
Independent explicit-type guards for the exact W08 source at
9022c04362ddea54f83818720ab39cf3251986c7, Git blob
9bb6440afaf9b962473406ef884e4c22fd0778ea.

Append this file to the byte-identical CollisionBudget.lean source in an isolated
scratch module, then compile with the pinned Lean/Mathlib environment. This file
has NOT been compiled in this recovery review. These are guards for conditional
arithmetic helpers, not for the Erdos827 catalog target.
-/

namespace W08IndependentGuard

theorem collision_budget16_exact :
    ∀ (E d A d22 d4 EX deficit : _root_.Nat),
      (389277 ≤ E + 25 * d) →
      (2 * E + 4 * A ≤ 279720 + EX + 16 * d4) →
      (A = 2 * d + 2 * d22 + 10 * d4) →
      (A + deficit ≤ 22644) →
      23310 + 21 * deficit + 50 * d22 + 234 * d4 ≤ EX :=
  @_root_.W08.collision_budget16

theorem collision_budget12_exact :
    ∀ (E d A d22 d4 EX deficit : _root_.Nat),
      (389277 ≤ E + 25 * d) →
      (2 * E + 4 * A ≤ 279720 + EX + 12 * d4) →
      (A = 2 * d + 2 * d22 + 10 * d4) →
      (A + deficit ≤ 22644) →
      23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX :=
  @_root_.W08.collision_budget12

theorem one_dense_tradeoff_exact :
    ∀ (EX deficit d22 d4 : _root_.Nat),
      (23310 + 21 * deficit + 50 * d22 + 238 * d4 ≤ EX) →
      (EX ≤ 31968) →
      21 * deficit + 50 * d22 + 238 * d4 ≤ 8658 ∧
      d22 ≤ 173 ∧ d4 ≤ 36 :=
  @_root_.W08.one_dense_tradeoff

theorem fan_cycle_budget_exact :
    ∀ (E d A d22 d4 EX deficit I : _root_.Nat),
      (389277 ≤ E + 25 * d) →
      (2 * E + 6 * A ≤ 303030 + EX + 24 * d4 + 4 * I) →
      (A = 2 * d + 2 * d22 + 10 * d4) →
      (A + deficit ≤ 22644) →
      45288 + 19 * deficit + 50 * d22 + 226 * d4 ≤ EX + 4 * I :=
  @_root_.W08.fan_cycle_budget

theorem pending_weighted_tradeoff_exact :
    ∀ (d A d22 d4 E1 deficit : _root_.Nat),
      (778554 ≤ 46 * d + E1) →
      (E1 + 18 * deficit ≤ 803862) →
      (A = 2 * d + 2 * d22 + 10 * d4) →
      (A + deficit ≤ 22644) →
      41 * deficit + 46 * d22 + 230 * d4 ≤ 546120 :=
  @_root_.W08.pending_weighted_tradeoff

end W08IndependentGuard

#print axioms _root_.W08.collision_budget16
#print axioms _root_.W08.collision_budget12
#print axioms _root_.W08.one_dense_tradeoff
#print axioms _root_.W08.fan_cycle_budget
#print axioms _root_.W08.pending_weighted_tradeoff
#print axioms _root_.W08IndependentGuard.collision_budget16_exact
#print axioms _root_.W08IndependentGuard.collision_budget12_exact
#print axioms _root_.W08IndependentGuard.one_dense_tradeoff_exact
#print axioms _root_.W08IndependentGuard.fan_cycle_budget_exact
#print axioms _root_.W08IndependentGuard.pending_weighted_tradeoff_exact
