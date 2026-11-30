open scoped Classical

example {X Y : Type*} [Fintype X] [Fintype Y]
    (R : X → Y → Prop) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (row : ∀ x, ((Finset.univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((Finset.univ : Finset X).filter fun x => R x y).card = k) :
    ∃ σ : Fin k → (X ≃ Y),
      (∀ i x, R x (σ i x)) ∧
      (∀ i j x, σ i x = σ j x → i = j) :=
  _root_.FleetRegular.exists_decomposition R k bal row col

example {X Y : Type*} [Fintype X] [Fintype Y]
    (R : X → Y → Prop) (k : ℕ)
    (row : ∀ x, ((Finset.univ : Finset Y).filter (R x)).card = k)
    (σ : Fin k → (X ≃ Y))
    (legal : ∀ i x, R x (σ i x))
    (disjoint : ∀ i j x, σ i x = σ j x → i = j) :
    ∀ x y, R x y ↔ ∃ i, σ i x = y :=
  _root_.FleetRegular.decomposition_covers R k row σ legal disjoint

#print axioms FleetRegular.regular_hall
#print axioms FleetRegular.exists_perfect_matching
#print axioms FleetRegular.exists_decomposition
#print axioms FleetRegular.decomposition_covers
