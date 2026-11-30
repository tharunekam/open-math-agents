import Mathlib

/-!
A finite counting bound for a partition into active and inactive cells.
Common neighbors are counted in the full vertex type, and the popularity
condition includes the vertex itself when it satisfies the threshold.
No symmetry, irreflexivity, or geometric assumptions are imposed on `Q`.
-/

open scoped Classical

namespace Research.BlockCountermodel

theorem card_le_active_cells_mul_add_inactive
    {V C : Type*} [Fintype V] [Fintype C]
    (cell : V → C) (active : C → Prop) (Q : V → V → Prop)
    (M : ℕ) (Good : Finset V)
    (h_cell : ∀ v w, active (cell v) → cell w = cell v →
      M < ((Finset.univ : Finset V).filter (fun u => Q v u ∧ Q w u)).card)
    (h_good : ∀ v ∈ Good,
      (Good.filter (fun w =>
        M < ((Finset.univ : Finset V).filter (fun u => Q v u ∧ Q w u)).card)).card ≤ M) :
    Good.card ≤ M * ((Finset.univ : Finset C).filter active).card +
      ((Finset.univ : Finset V).filter (fun v => ¬ active (cell v))).card := by
  classical
  have h_fiber (c : C) (hc : active c) :
      (Good.filter (fun v => cell v = c)).card ≤ M := by
    by_cases hne : (Good.filter (fun v => cell v = c)).Nonempty
    · obtain ⟨v, hv⟩ := hne
      obtain ⟨hv_good, hv_cell⟩ := Finset.mem_filter.mp hv
      refine le_trans (Finset.card_le_card ?_) (h_good v hv_good)
      intro w hw
      obtain ⟨hw_good, hw_cell⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨hw_good, h_cell v w ?_ ?_⟩
      · simpa only [hv_cell] using hc
      · exact hw_cell.trans hv_cell.symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have h_active :
      (Good.filter (fun v => active (cell v))).card ≤
        M * ((Finset.univ : Finset C).filter active).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := cell) ?_ M ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro c hc
      refine le_trans (Finset.card_le_card ?_) (h_fiber c (Finset.mem_filter.mp hc).2)
      intro v hv
      obtain ⟨hv_active, hv_cell⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv_active).1, hv_cell⟩
  have h_inactive :
      (Good.filter (fun v => ¬ active (cell v))).card ≤
        ((Finset.univ : Finset V).filter (fun v => ¬ active (cell v))).card := by
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  calc
    Good.card = (Good.filter (fun v => active (cell v))).card +
        (Good.filter (fun v => ¬ active (cell v))).card :=
      (Good.card_filter_add_card_filter_not (fun v => active (cell v))).symm
    _ ≤ M * ((Finset.univ : Finset C).filter active).card +
        ((Finset.univ : Finset V).filter (fun v => ¬ active (cell v))).card :=
      Nat.add_le_add h_active h_inactive

end Research.BlockCountermodel

#print axioms Research.BlockCountermodel.card_le_active_cells_mul_add_inactive
