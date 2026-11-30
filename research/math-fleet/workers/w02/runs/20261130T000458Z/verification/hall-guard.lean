open scoped Classical

example {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]
    (left : E → X) (right : E → Y) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((Finset.univ : Finset E).filter fun e => left e ∈ S ∧ right e ∉ V).card) :
    ∃ F : Finset E,
      (∀ x, (F.filter fun e => left e = x).card = k) ∧
      (∀ y, (F.filter fun e => right e = y).card = k) :=
  _root_.FleetFactor.exists_factor left right k bal cut

#print axioms FleetFactor.gadget_hall
#print axioms FleetFactor.exists_auxiliary_equiv
#print axioms FleetFactor.factor_of_auxiliary
#print axioms FleetFactor.exists_factor
