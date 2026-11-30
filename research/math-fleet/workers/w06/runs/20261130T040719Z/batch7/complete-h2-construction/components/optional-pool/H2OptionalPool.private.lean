/-!
UNCOMPILED optional-pool availability composition for the actual H2 tokens.
Only the local matching-pool theorem, exact matching lift, actual pool statistics,
and concrete accountant definitions are used. No successful schedule is assumed.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2OptionalPool

private theorem chosen_at_eq_history {Token : Type*} {n : ℕ}
    (tokHost : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (k : Set.Icc 2 n) :
    FleetH2Construction.chosenAt tokHost label u choice k =
      FleetHostHistory.chosenDestinations tokHost label u choice k := by
  ext y
  simp only [FleetH2Construction.chosenAt, FleetHostHistory.chosenDestinations,
    Finset.mem_filter, Finset.mem_univ, true_and]

private theorem lifted_row_count {Token : Type*} [Fintype Token] {n : ℕ}
    (tokHost : Token → Fin n) (label : Token → Set.Icc 2 n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u v : Fin n) (k : Set.Icc 2 n)
    (f : {t : Token // tokHost t = u} ≃ {y : Fin n // y ∈ D u}) :
    ((D v ∩ A k ∩ FleetH2Construction.chosenAt tokHost label u
      (FleetMatchingLift.liftChoice tokHost u (D u) f) k).card : ℝ) =
      (((Finset.univ : Finset {t : Token // tokHost t = u}).filter
        fun t => label t.val = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) := by
  classical
  have h := FleetMatchingLift.chosen_intersection_card_eq_local_count
    tokHost label u (D u) f k (D v ∩ A k)
  have hnat : (D v ∩ A k ∩ FleetH2Construction.chosenAt tokHost label u
      (FleetMatchingLift.liftChoice tokHost u (D u) f) k).card =
      ((Finset.univ : Finset {t : Token // tokHost t = u}).filter
        fun t => label t.val = k ∧ (f t).val ∈ D v ∩ A k).card := by
    convert h using 1 <;>
      apply congrArg Finset.card <;>
      ext z <;>
      simp only [chosen_at_eq_history, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and] <;>
      tauto
  exact_mod_cast hnat

private theorem lifted_column_sum {Token : Type*} [Fintype Token] {n : ℕ}
    (tokHost : Token → Fin n) (label : Token → Set.Icc 2 n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u : Fin n) (y : Fin n) (weight : Set.Icc 2 n → ℝ)
    (f : {t : Token // tokHost t = u} ≃ {z : Fin n // z ∈ D u})
    (hlegal : ∀ t, (f t).val ∈ A (label t.val)) :
    (∑ k : Set.Icc 2 n, if y ∈ A k ∧
      y ∈ FleetH2Construction.chosenAt tokHost label u
        (FleetMatchingLift.liftChoice tokHost u (D u) f) k
      then weight k else 0) =
    ∑ t : {token : Token // tokHost token = u},
      if (f t).val = y then weight (label t.val) else 0 := by
  classical
  have h := FleetMatchingLift.weighted_chosen_indicator_eq_local_sum
    tokHost label u (D u) f y weight (fun k => y ∈ A k)
    (by
      intro t hty
      simpa only [hty] using hlegal t)
  simp only [chosen_at_eq_history]
  convert h using 1 <;>
    apply Finset.sum_congr rfl <;>
    intro z hz <;>
    split_ifs <;> rfl

