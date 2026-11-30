noncomputable section
open scoped BigOperators Classical
namespace FleetFactorCutsGuard

theorem exists_matching_pool_of_min_degree_and_large_cut_guard
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k) (h : ℝ)
    (bal : Fintype.card X = Fintype.card Y)
    (hrow : ∀ x, (k : ℝ) + h ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ))
    (hcol : ∀ y, (k : ℝ) + h ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ)) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  exact _root_.FleetFactorCuts.exists_matching_pool_of_min_degree_and_large_cut R k hk h bal hrow hcol hlarge

end FleetFactorCutsGuard
end

#print axioms _root_.FleetFactorCuts.exists_matching_pool_of_min_degree_and_large_cut
#print axioms _root_.FleetFactorCutsGuard.exists_matching_pool_of_min_degree_and_large_cut_guard
