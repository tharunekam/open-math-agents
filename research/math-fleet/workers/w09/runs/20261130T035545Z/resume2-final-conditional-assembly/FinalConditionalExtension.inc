/-!
Discharge the soluble permutation-order input using the actual finite container family.
The large-orbit ordinary generating-tuple hypothesis remains explicit.
This is a source candidate; no new compiler, kernel, or target acceptance is claimed.
-/

namespace BoundedOrbitStructuralTransfer

theorem target_H2_of_large
    (hlarge : ∃ C : ℕ, FinLargeOrbitTupleBound C) :
    ∃ (C : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g : ℕ → ℝ, Monotone g →
      (∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
        (∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) →
        (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
      ∀ n : ℕ, (Nat.card {A : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable A} : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + K * n * Real.sqrt n) := by
  exact target_H2_of_order_and_large
    _root_.ContainerOrder.soluble_perm_order_bound hlarge

end BoundedOrbitStructuralTransfer
