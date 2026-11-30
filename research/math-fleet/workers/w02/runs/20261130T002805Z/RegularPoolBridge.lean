namespace FleetRegular
open scoped Classical

/-- A positive regular balanced bipartite relation has a uniform finite pool
of legal perfect matchings with edge marginals bounded by the reciprocal degree.
Nonempty X is needed for the pool to have k distinct elements. -/
theorem exists_matching_pool {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (bal : Fintype.card X = Fintype.card Y)
    (row : ∀ x, ((Finset.univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((Finset.univ : Finset X).filter (fun x => R x y)).card = k) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  obtain ⟨σ, legal, disjoint⟩ := exists_decomposition R k bal row col
  exact FleetMatchingPool.matching_pool R k hk σ legal disjoint

end FleetRegular

#print axioms FleetRegular.exists_matching_pool
