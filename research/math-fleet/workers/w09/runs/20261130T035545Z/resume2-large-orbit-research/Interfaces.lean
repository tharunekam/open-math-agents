import Mathlib

/-! Research interfaces only.  These definitions assert no theorem and add no
axioms.  This file has not been compiled against the pinned dependency. -/

namespace LargeOrbitResearch.Interfaces

/-- Exact sufficient large-orbit input for the local H2 counting route. -/
def LargeOrbitTupleBound (C : ℕ) : Prop :=
  2 ≤ C ∧ ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))),
    Group.IsSolvable D →
    (∀ i : Fin n, C ≤ Nat.card (MulAction.orbit D i)) →
    ∃ k : ℕ, 32 * k ≤ n ∧
      ∃ x : Fin k → D, Subgroup.closure (Set.range x) = ⊤

/-- A family generates the specified linear subspace using its ambient-group
translates.  This formulation makes the action and field span explicit. -/
def GeneratesByTranslates {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] (ρ : Representation F G V)
    (M : Submodule F V) {k : ℕ} (x : Fin k → V) : Prop :=
  (∀ i, x i ∈ M) ∧
    Submodule.span F (Set.range (fun p : G × Fin k => ρ p.1 (x p.2))) = M

end LargeOrbitResearch.Interfaces
