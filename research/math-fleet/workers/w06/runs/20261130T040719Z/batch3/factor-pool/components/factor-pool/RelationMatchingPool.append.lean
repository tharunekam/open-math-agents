/-! Compose the finite degree/density cut bridge with the unchanged checked
factor-to-pool proof. The hypotheses are expanded relation degree and rectangle
counts, not an assumed all-cut condition. This additional statement is
UNCOMPILED until exact hosted evidence records its acceptance. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetFactorCuts

/-- A finite balanced relation with the displayed minimum degrees and large
rectangle bounds has a nonempty pool of k legal, edge-disjoint bijections.
The edge marginal is at most the reciprocal pool size. -/
theorem exists_matching_pool_of_min_degree_and_large_cut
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
  classical
  let E := {pair : X × Y // R pair.1 pair.2}
  let left : E → X := fun e => e.val.1
  let right : E → Y := fun e => e.val.2
  have simple : Function.Injective fun e : E => (left e, right e) := by
    intro e e' heq
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  obtain ⟨P, hcard, hne, hlegal, hsingle, hfreq⟩ :=
    _root_.FleetFactorBridge.exists_matching_pool_of_cut left right simple k hk bal
      (subtype_edge_all_cut_of_min_degree_and_large_cut R k h bal hrow hcol hlarge)
  refine ⟨P, hcard, hne, ?_, hsingle, hfreq⟩
  intro f hf x
  obtain ⟨e, hx, hy⟩ := hlegal f hf x
  have he : R (left e) (right e) := e.property
  simpa only [hx, hy] using he

end FleetFactorCuts

end
