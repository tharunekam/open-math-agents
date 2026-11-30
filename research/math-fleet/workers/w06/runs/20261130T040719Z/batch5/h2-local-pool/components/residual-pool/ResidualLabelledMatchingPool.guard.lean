/-! UNCOMPILED literal original-statement guard for the residual relation composition. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetResidualPoolGuard

theorem exists_matching_pool_of_labelled_residual_bounds_guard
    {X Y Label : Type*} [Fintype X] [Fintype Y]
    (label : X → Label) (R R' : X → Y → Prop)
    (μ p m W : ℝ) (hμ : 0 < μ) (hμOne : μ ≤ 1)
    (hp : 0 ≤ p) (hm : 0 < m) (hW : 0 ≤ W)
    (hpSmall : p ≤ μ / 4096)
    (hWsmall : W ≤ μ ^ 3 * m / 16384) (hsize : 16 ≤ μ * m)
    (bal : Fintype.card X = Fintype.card Y)
    (hcard : (1 - p) * m ≤ (Fintype.card Y : ℝ) ∧
      (Fintype.card Y : ℝ) ≤ (1 + p) * m)
    (hcap : ∀ k, (((Finset.univ : Finset X).filter
      fun x => label x = k).card : ℝ) ≤ W)
    (hrow : ∀ x, (1 - p) * μ * m ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) ∧
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) ≤
        (1 + p) * μ * m)
    (hcol : ∀ y, (1 - p) * μ * m ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hdiff : ∀ x x', label x ≠ label x' →
      (((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (1 + p) * μ ^ 2 * m)
    (hsub : ∀ x y, R' x y → R x y)
    (hrowLoss : ∀ x, (((Finset.univ : Finset Y).filter
      fun y => R x y ∧ ¬ R' x y).card : ℝ) ≤ μ ^ 2 * m / 128)
    (hcolLoss : ∀ y, (((Finset.univ : Finset X).filter
      fun x => R x y ∧ ¬ R' x y).card : ℝ) ≤ μ ^ 2 * m / 128) :
    ∃ P : Finset (X ≃ Y),
      P.card = ⌈μ * m / 2⌉₊ ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R' x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (⌈μ * m / 2⌉₊ : ℝ) := by
  exact _root_.FleetResidualPool.exists_matching_pool_of_labelled_residual_bounds
    label R R' μ p m W hμ hμOne hp hm hW hpSmall hWsmall hsize
    bal hcard hcap hrow hcol hdiff hsub hrowLoss hcolLoss

end FleetResidualPoolGuard

end

#print axioms FleetResidualPool.exists_matching_pool_of_labelled_residual_bounds
#print axioms FleetResidualPoolGuard.exists_matching_pool_of_labelled_residual_bounds_guard
