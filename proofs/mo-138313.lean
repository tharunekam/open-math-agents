import OMAStatements.S_mo_138313
import Mathlib

/-!
The exact registered red/black urn probability, for all natural parameters.

The cutoff at 2*n-1 and its hypergeometric interpretation were already given
by nsrt (comment, 2013-08-01) and Henry (answer, 2013-08-10) on the original
MathOverflow question:
https://mathoverflow.net/questions/138313/first-colour-to-be-drawn-n-times-from-a-hypergeometric-distribution
This formalizes that known exact-probability argument, with the registered
red-position-subset normalization and the cutoff min (R+B) (2*n-1).

The intersection/complement counting method is standard. In this repository,
Erdos83.erdos_83.variants.ahlswede_khachatrian already counts fixed-size
extensions of prescribed traces; Erdos101.erdos_101.R11.H2.R3.H1 counts
prescribed traces of unrestricted subsets. The helpers below give the finite
set version needed here, using Mathlib's cardinality and fiber-sum theorems.
No new probability formula, computational optimum, or approximation is claimed.
-/

open scoped BigOperators
open Finset OMA.S_mo_138313

namespace OMA.RedBlackRace

private theorem redFirst_iff_prefix (N n : ℕ) (hn : 0 < n) (S : Finset ℕ) :
    redFirst N n S ↔ n ≤ (S ∩ range (min N (2*n-1))).card := by
  let w := min N (2*n-1)
  change redFirst N n S ↔ n ≤ (S ∩ range w).card
  have hwN : w ≤ N := Nat.min_le_left _ _
  have hwb : w ≤ 2*n-1 := Nat.min_le_right _ _
  have hsplit : (range w \ S).card + (S ∩ range w).card = w := by
    simpa only [Finset.card_range, Finset.inter_comm] using
      Finset.card_sdiff_add_card_inter (range w) S
  constructor
  · rintro ⟨m, hmN, hmred, hmblack⟩
    by_cases hmw : m ≤ w
    · have hmono : (S ∩ range m).card ≤ (S ∩ range w).card := by
        apply Finset.card_le_card
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxm⟩
        exact Finset.mem_inter.mpr
          ⟨hxS, Finset.mem_range.mpr ((Finset.mem_range.mp hxm).trans_le hmw)⟩
      exact hmred.trans hmono
    · have hwm : w ≤ m := by omega
      have hwexact : w = 2*n-1 := by
        dsimp only [w] at hmw ⊢
        omega
      have hmono : (range w \ S).card ≤ (range m \ S).card := by
        apply Finset.card_le_card
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxw, hxS⟩
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hxw).trans_le hwm), hxS⟩
      omega
  · intro hred
    exact ⟨w, hwN, hred, by omega⟩

variable {α : Type*} [DecidableEq α]

private theorem split_union_inter (A B W : Finset α) (hA : A ⊆ W)
    (hB : ∀ x ∈ B, x ∉ W) : (A ∪ B) ∩ W = A := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hxW⟩
    · exact hx
    · exact (hB x hx hxW).elim
  · intro hx
    exact ⟨Or.inl hx, hA hx⟩

private theorem split_union_sdiff (A B W : Finset α) (hA : A ⊆ W)
    (hB : ∀ x ∈ B, x ∉ W) : (A ∪ B) \ W = B := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hxW⟩
    · exact (hxW (hA hx)).elim
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, hB x hx⟩

private theorem card_fixed_intersection (U W : Finset α) (hWU : W ⊆ U)
    (R j : ℕ) (hjR : j ≤ R) :
    ((U.powersetCard R).filter (fun S => (S ∩ W).card = j)).card =
      W.card.choose j * (U.card-W.card).choose (R-j) := by
  classical
  have hbij : ((W.powersetCard j).product ((U \ W).powersetCard (R-j))).card =
      ((U.powersetCard R).filter (fun S => (S ∩ W).card = j)).card := by
    refine Finset.card_bij (fun P _ => P.1 ∪ P.2) ?_ ?_ ?_
    · intro P hP
      rcases Finset.mem_product.mp hP with ⟨hPA, hPB⟩
      rcases Finset.mem_powersetCard.mp hPA with ⟨hA, hAc⟩
      rcases Finset.mem_powersetCard.mp hPB with ⟨hB, hBc⟩
      have hBW : ∀ x ∈ P.2, x ∉ W := fun x hx => (Finset.mem_sdiff.mp (hB hx)).2
      have hd : Disjoint P.1 P.2 := by
        apply Finset.disjoint_left.mpr
        intro x hxA hxB
        exact hBW x hxB (hA hxA)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.union_subset (hA.trans hWU) (hB.trans Finset.sdiff_subset)
      · rw [Finset.card_union_of_disjoint hd, hAc, hBc]
        omega
      · rw [split_union_inter P.1 P.2 W hA hBW, hAc]
    · intro P hP Q hQ hPQ
      rcases Finset.mem_product.mp hP with ⟨hPA, hPB⟩
      rcases Finset.mem_product.mp hQ with ⟨hQA, hQB⟩
      have hPAW := (Finset.mem_powersetCard.mp hPA).1
      have hQAW := (Finset.mem_powersetCard.mp hQA).1
      have hPBW : ∀ x ∈ P.2, x ∉ W := fun x hx =>
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hPB).1 hx)).2
      have hQBW : ∀ x ∈ Q.2, x ∉ W := fun x hx =>
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hQB).1 hx)).2
      apply Prod.ext
      · exact (split_union_inter P.1 P.2 W hPAW hPBW).symm.trans
          ((congrArg (fun S => S ∩ W) hPQ).trans
            (split_union_inter Q.1 Q.2 W hQAW hQBW))
      · exact (split_union_sdiff P.1 P.2 W hPAW hPBW).symm.trans
          ((congrArg (fun S => S \ W) hPQ).trans
            (split_union_sdiff Q.1 Q.2 W hQAW hQBW))
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSR, hSj⟩
      rcases Finset.mem_powersetCard.mp hSR with ⟨hSU, hSc⟩
      refine ⟨(S ∩ W, S \ W), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSj⟩
      · apply Finset.mem_powersetCard.mpr
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxW⟩
          exact Finset.mem_sdiff.mpr ⟨hSU hxS, hxW⟩
        · change (S \ W).card = R-j
          have hsplit := Finset.card_sdiff_add_card_inter S W
          omega
      · exact (Finset.union_comm _ _).trans (Finset.sdiff_union_inter S W)
  calc
    _ = ((W.powersetCard j).product ((U \ W).powersetCard (R-j))).card := hbij.symm
    _ = _ := by
      rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset hWU]

private theorem card_at_least_intersection (U W : Finset α) (hWU : W ⊆ U)
    (R n : ℕ) :
    ((U.powersetCard R).filter (fun S => n ≤ (S ∩ W).card)).card =
      ∑ j ∈ Icc n (min W.card R), W.card.choose j * (U.card-W.card).choose (R-j) := by
  classical
  have hfib := Finset.sum_card_fiberwise_eq_card_filter (U.powersetCard R)
    (Icc n (min W.card R)) (fun S => (S ∩ W).card)
  have heq : (U.powersetCard R).filter (fun S => (S ∩ W).card ∈ Icc n (min W.card R)) =
      (U.powersetCard R).filter (fun S => n ≤ (S ∩ W).card) := by
    apply Finset.filter_congr
    intro S hS
    have hSc := (Finset.mem_powersetCard.mp hS).2
    have hW : (S ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
    have hR : (S ∩ W).card ≤ R := by
      simpa only [hSc] using Finset.card_le_card (Finset.inter_subset_left : S ∩ W ⊆ S)
    simp only [Finset.mem_Icc]
    exact ⟨fun h => h.1, fun h => ⟨h, le_min hW hR⟩⟩
  rw [heq] at hfib
  calc
    _ = ∑ j ∈ Icc n (min W.card R),
        ((U.powersetCard R).filter (fun S => (S ∩ W).card = j)).card := hfib.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact card_fixed_intersection U W hWU R j
        ((Finset.mem_Icc.mp hj).2.trans (Nat.min_le_right _ _))

end OMA.RedBlackRace

theorem OMA.solution : type_of% @OMA.S_mo_138313.main := by
  classical
  intro R B n hn
  let w := min (R+B) (2*n-1)
  change probability R B n =
    ((∑ j ∈ Icc n (min w R), w.choose j * ((R+B-w).choose (R-j)) : ℕ) : ℚ) /
      (R+B).choose R
  have hWU : range w ⊆ range (R+B) := by
    intro x hx
    exact Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le (Nat.min_le_left _ _))
  have hevent : ((range (R+B)).powersetCard R).filter (redFirst (R+B) n) =
      ((range (R+B)).powersetCard R).filter (fun S => n ≤ (S ∩ range w).card) := by
    apply Finset.filter_congr
    intro S _
    exact OMA.RedBlackRace.redFirst_iff_prefix (R+B) n hn S
  have hcount : (((range (R+B)).powersetCard R).filter
      (fun S => n ≤ (S ∩ range w).card)).card =
      ∑ j ∈ Icc n (min w R), w.choose j * ((R+B-w).choose (R-j)) := by
    simpa only [Finset.card_range] using
      OMA.RedBlackRace.card_at_least_intersection (range (R+B)) (range w) hWU R n
  unfold probability
  rw [hevent, hcount, Finset.card_powersetCard, Finset.card_range]
