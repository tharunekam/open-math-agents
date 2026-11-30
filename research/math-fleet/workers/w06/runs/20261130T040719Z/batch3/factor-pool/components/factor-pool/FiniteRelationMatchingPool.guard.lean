/-! Literal statement guards for the new finite-cut bridge. Author-provided; independent review and kernel verification remain separate. -/
noncomputable section
open scoped BigOperators Classical
namespace FleetFactorCutsGuard

theorem matrix_cut_bound_guard {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (a : X → Y → ℝ) (r h : ℝ) (hr : 0 ≤ r)
    (bal : Fintype.card X = Fintype.card Y)
    (hentry : ∀ x y, 0 ≤ a x y ∧ a x y ≤ 1)
    (hrow : ∀ x, r + h ≤ ∑ y, a x y)
    (hcol : ∀ y, r + h ≤ ∑ x, a x y)
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      r * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) * (∑ x ∈ S, ∑ y ∈ T, a x y)) :
    ∀ S : Finset X, ∀ T : Finset Y,
      r * ((S.card : ℝ) + (T.card : ℝ) - (Fintype.card X : ℝ)) ≤
        ∑ x ∈ S, ∑ y ∈ T, a x y := by
  exact _root_.FleetFactorCuts.matrix_cut_bound a r h hr bal hentry hrow hcol hlarge

theorem relation_all_cut_of_min_degree_and_large_cut_guard
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (h : ℝ)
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
    ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((S.product ((Finset.univ : Finset Y) \ V)).filter
          fun pair => R pair.1 pair.2).card := by
  exact _root_.FleetFactorCuts.relation_all_cut_of_min_degree_and_large_cut R k h bal hrow hcol hlarge

theorem subtype_edge_all_cut_of_min_degree_and_large_cut_guard
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (h : ℝ)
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
    ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((Finset.univ : Finset {pair : X × Y // R pair.1 pair.2}).filter
          fun e => e.val.1 ∈ S ∧ e.val.2 ∉ V).card := by
  exact _root_.FleetFactorCuts.subtype_edge_all_cut_of_min_degree_and_large_cut R k h bal hrow hcol hlarge

end FleetFactorCutsGuard
end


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

#print axioms _root_.FleetFactorCuts.matrix_cut_bound
#print axioms _root_.FleetFactorCutsGuard.matrix_cut_bound_guard
#print axioms _root_.FleetFactorCuts.relation_all_cut_of_min_degree_and_large_cut
#print axioms _root_.FleetFactorCutsGuard.relation_all_cut_of_min_degree_and_large_cut_guard
#print axioms _root_.FleetFactorCuts.subtype_edge_all_cut_of_min_degree_and_large_cut
#print axioms _root_.FleetFactorCutsGuard.subtype_edge_all_cut_of_min_degree_and_large_cut_guard
#print axioms _root_.FleetFactorCuts.exists_matching_pool_of_min_degree_and_large_cut
#print axioms _root_.FleetFactorCutsGuard.exists_matching_pool_of_min_degree_and_large_cut_guard
