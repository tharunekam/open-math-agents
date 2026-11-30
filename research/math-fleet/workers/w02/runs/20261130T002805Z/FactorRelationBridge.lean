/-! Complementary research component. Combine the finite indexed-edge factor
criterion with the regular-relation matching pool. Endpoint-pair injectivity
is essential: parallel edge indices cannot be collapsed into a simple relation
while preserving degree. This component does not prove the global H2 schedule.
Dependencies: the checked HallFactor and RegularMatchingPool components. -/

namespace FleetFactorBridge

open Finset
open scoped Classical

/-- A simple finite bipartite edge system satisfying every k-factor cut
inequality has a k-element pool of legal perfect matchings, with no original
endpoint pair occurring in more than one member of the pool. -/
theorem exists_matching_pool_of_cut
    {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] [Nonempty X]
    (left : E → X) (right : E → Y)
    (simple : Function.Injective fun e => (left e, right e))
    (k : ℕ) (hk : 0 < k)
    (bal : Fintype.card X = Fintype.card Y)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((univ : Finset E).filter fun e => left e ∈ S ∧ right e ∉ V).card) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, ∃ e : E, left e = x ∧ right e = f x) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  classical
  obtain ⟨F, rowF, colF⟩ := FleetFactor.exists_factor left right k bal cut
  let R : X → Y → Prop := fun x y => ∃ e ∈ F, left e = x ∧ right e = y
  letI : DecidableRel R := fun _ _ => Classical.propDecidable _
  have rowR (x : X) : ((univ : Finset Y).filter (R x)).card = k := by
    have image_eq : (F.filter fun e => left e = x).image right =
        (univ : Finset Y).filter (R x) := by
      ext y
      constructor
      · intro hy
        obtain ⟨e, he, rfl⟩ := mem_image.mp hy
        obtain ⟨he, hx⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_univ _, ⟨e, he, hx, rfl⟩⟩
      · intro hy
        obtain ⟨e, he, hx, hy⟩ := (mem_filter.mp hy).2
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩, hy⟩
    have inj : Set.InjOn right (F.filter fun e => left e = x) := by
      intro e he e' he' hright
      apply simple
      apply Prod.ext
      · exact (mem_filter.mp he).2.trans (mem_filter.mp he').2.symm
      · exact hright
    rw [← image_eq, card_image_of_injOn inj, rowF x]
  have colR (y : Y) : ((univ : Finset X).filter fun x => R x y).card = k := by
    have image_eq : (F.filter fun e => right e = y).image left =
        (univ : Finset X).filter (fun x => R x y) := by
      ext x
      constructor
      · intro hx
        obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        obtain ⟨he, hy⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_univ _, ⟨e, he, rfl, hy⟩⟩
      · intro hx
        obtain ⟨e, he, hx, hy⟩ := (mem_filter.mp hx).2
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hy⟩, hx⟩
    have inj : Set.InjOn left (F.filter fun e => right e = y) := by
      intro e he e' he' hleft
      apply simple
      apply Prod.ext
      · exact hleft
      · exact (mem_filter.mp he).2.trans (mem_filter.mp he').2.symm
    rw [← image_eq, card_image_of_injOn inj, colF y]
  obtain ⟨P, hcard, hne, hlegal, hsingle, hfreq⟩ :=
    FleetRegular.exists_matching_pool R k hk bal rowR colR
  refine ⟨P, hcard, hne, ?_, hsingle, hfreq⟩
  intro f hf x
  obtain ⟨e, _, hx, hy⟩ := hlegal f hf x
  exact ⟨e, hx, hy⟩

end FleetFactorBridge

#print axioms FleetFactorBridge.exists_matching_pool_of_cut
