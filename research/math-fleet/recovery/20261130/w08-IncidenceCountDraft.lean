import Mathlib

/-!
Independent review draft: the incidence block in the proposed 16-to-12
improvement. NOT compiled, kernel-checked, or official-checked.

This finite counting statement does not use geometry. Integrating it into the
existing tri_bound proof still requires preserving that proof's witness map and
filter. It proves neither the geometric multiplicity identity nor Erdos827.
-/

namespace W08ReviewIncidence

open Finset

theorem four_set_incidence_card {α : Type*} [DecidableEq α]
    (Q : Finset α) (hQ : Q.card = 4) :
    ((Q ×ˢ Q.powersetCard 3).filter (fun x => x.1 ∈ x.2)).card = 12 := by
  classical
  calc
    ((Q ×ˢ Q.powersetCard 3).filter (fun x => x.1 ∈ x.2)).card =
        ∑ T ∈ Q.powersetCard 3, (Q.filter (fun a => a ∈ T)).card := by
      rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
      simp only [Finset.card_filter]
    _ = ∑ T ∈ Q.powersetCard 3, 3 := by
      apply Finset.sum_congr rfl
      intro T hT
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
      have hfilter : Q.filter (fun a => a ∈ T) = T := by
        ext a
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [hfilter, hcard]
    _ = 12 := by
      rw [Finset.sum_const, Finset.card_powersetCard, hQ]
      norm_num

end W08ReviewIncidence

example {α : Type*} [DecidableEq α] (Q : Finset α) (hQ : Q.card = 4) :
    ((Q ×ˢ Q.powersetCard 3).filter (fun x => x.1 ∈ x.2)).card = 12 :=
  _root_.W08ReviewIncidence.four_set_incidence_card Q hQ

#print axioms _root_.W08ReviewIncidence.four_set_incidence_card
