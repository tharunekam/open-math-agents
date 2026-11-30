open Finset
open scoped Classical

example {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] [Nonempty X]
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
        1 / (k : ℝ) :=
  _root_.FleetFactorBridge.exists_matching_pool_of_cut left right simple k hk bal cut

#print axioms FleetFactorBridge.exists_matching_pool_of_cut
