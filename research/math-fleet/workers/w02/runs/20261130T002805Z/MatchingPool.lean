import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic

/-! Research helper: a nonempty finite pool from an edge-disjoint family.
This does not establish the global guest-colored matching schedule. -/
namespace FleetMatchingPool
open Finset
open scoped Classical

theorem matching_pool {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (σ : Fin k → X ≃ Y)
    (legal : ∀ i x, R x (σ i x))
    (edge_disjoint : ∀ i j x, σ i x = σ j x → i = j) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  classical
  let P := (univ : Finset (Fin k)).image σ
  have inj : Function.Injective σ := by
    intro i j hij
    exact edge_disjoint i j (Classical.arbitrary X)
      (congrArg (fun f : X ≃ Y => f (Classical.arbitrary X)) hij)
  have count : P.card = k := by
    simpa [P] using card_image_of_injective (univ : Finset (Fin k)) inj
  have sparse (x : X) (y : Y) : (P.filter fun f => f x = y).card ≤ 1 := by
    apply card_le_one.mpr
    intro f hf g hg
    obtain ⟨hf, hfy⟩ := mem_filter.mp hf
    obtain ⟨hg, hgy⟩ := mem_filter.mp hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    obtain ⟨j, _, rfl⟩ := mem_image.mp hg
    exact congrArg σ (edge_disjoint i j x (hfy.trans hgy.symm))
  refine ⟨P, count, card_pos.mp (count ▸ hk), ?_, sparse, ?_⟩
  · intro f hf x
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    exact legal i x
  · intro x y
    rw [count]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast sparse x y) (Nat.cast_nonneg k)

end FleetMatchingPool

#print axioms FleetMatchingPool.matching_pool
