import Mathlib

/-!
Minimal non-diagonal invariant equivalence relations and their local primitive
factor. This is a complete source candidate, not a compilation claim.
-/

namespace MinimalInvariantRelation

variable {α : Type*}

/-- Invariance under an actual concrete permutation subgroup. -/
def Invariant (D : Subgroup (Equiv.Perm α)) (s : Setoid α) : Prop :=
  ∀ (g : D) (x y : α), s.r x y →
    s.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y)

/-- The equivalence relation contains a pair of distinct related points. -/
def NonDiagonal (s : Setoid α) : Prop :=
  ∃ x y : α, x ≠ y ∧ s.r x y

/-- Pointwise relation containment, independent of an order-instance interface. -/
def Refines (t s : Setoid α) : Prop :=
  ∀ x y : α, t.r x y → s.r x y

/-- Minimality among invariant relations that contain a distinct related pair. -/
def IsMinimal (D : Subgroup (Equiv.Perm α)) (s : Setoid α) : Prop :=
  Invariant D s ∧ NonDiagonal s ∧
    ∀ t : Setoid α, Invariant D t → NonDiagonal t → Refines t s → t = s

/-- Related ordered pairs provide a finite natural-number minimization measure. -/
noncomputable def relationPairs [Fintype α] (s : Setoid α) : Finset (α × α) := by
  classical
  exact Finset.univ.filter (fun z => s.r z.1 z.2)

theorem mem_relationPairs [Fintype α] (s : Setoid α) (x y : α) :
    (x, y) ∈ relationPairs s ↔ s.r x y := by
  classical
  simp [relationPairs]

theorem relationPairs_subset [Fintype α] (t s : Setoid α) (h : Refines t s) :
    relationPairs t ⊆ relationPairs s := by
  intro z hz
  exact (mem_relationPairs s z.1 z.2).2
    (h z.1 z.2 ((mem_relationPairs t z.1 z.2).1 hz))

/-- A refinement with no fewer related pairs must be the same relation. -/
theorem eq_of_refines_card_le [Fintype α] (t s : Setoid α)
    (h : Refines t s) (hcard : (relationPairs s).card ≤ (relationPairs t).card) :
    t = s := by
  classical
  have heq : relationPairs t = relationPairs s :=
    Finset.eq_of_subset_of_card_le (relationPairs_subset t s h) hcard
  apply Setoid.ext
  intro x y
  calc
    t.r x y ↔ (x, y) ∈ relationPairs t := (mem_relationPairs t x y).symm
    _ ↔ (x, y) ∈ relationPairs s := by rw [heq]
    _ ↔ s.r x y := mem_relationPairs s x y

/--
Existence is proved by minimizing the finite number of related ordered pairs.
No minimal relation or finite-order selection theorem is assumed.
-/
theorem exists_minimal [Finite α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) : ∃ s : Setoid α, IsMinimal D s := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  let full : Setoid α := {
    r := fun _ _ => True
    iseqv := {
      refl := fun _ => True.intro
      symm := fun {x y} _ => True.intro
      trans := fun {x y z} _ _ => True.intro
    }
  }
  have hfullInv : Invariant D full := by
    intro g x y h
    trivial
  have hfullNe : NonDiagonal full := by
    obtain ⟨x, y, hxy⟩ := (inferInstance : Nontrivial α)
    exact ⟨x, y, hxy, True.intro⟩
  have hex : ∃ n : ℕ, ∃ s : Setoid α,
      (Invariant D s ∧ NonDiagonal s) ∧ (relationPairs s).card = n :=
    ⟨(relationPairs full).card, full, ⟨hfullInv, hfullNe⟩, rfl⟩
  obtain ⟨s, hs, hsize⟩ := Nat.find_spec hex
  refine ⟨s, hs.1, hs.2, ?_⟩
  intro t htInv htNe htRef
  apply eq_of_refines_card_le t s htRef
  by_contra hlt
  have hsmaller : (relationPairs t).card < Nat.find hex := by omega
  exact Nat.find_min hex hsmaller ⟨t, ⟨htInv, htNe⟩, rfl⟩

section UniformCoordinates

variable {β ι : Type*}

/-- Lift the same local relation to each coordinate fiber, then through e. -/
def liftSetoid (e : (β × ι) ≃ α) (t : Setoid β) : Setoid α where
  r x y := (e.symm x).2 = (e.symm y).2 ∧ t.r (e.symm x).1 (e.symm y).1
  iseqv := {
    refl := fun x => ⟨rfl, t.iseqv.refl _⟩
    symm := fun {x y} h => ⟨h.1.symm, t.iseqv.symm h.2⟩
    trans := fun {x y z} h k => ⟨h.1.trans k.1, t.iseqv.trans h.2 k.2⟩
  }

theorem liftSetoid_apply (e : (β × ι) ≃ α) (t : Setoid β) (u v : β × ι) :
    (liftSetoid e t).r (e u) (e v) ↔ u.2 = v.2 ∧ t.r u.1 v.1 := by
  simp [liftSetoid]

/-- A non-diagonal local relation stays non-diagonal in any chosen fiber. -/
theorem liftSetoid_nonDiagonal (e : (β × ι) ≃ α) (t : Setoid β)
    (b₀ : ι) (ht : NonDiagonal t) : NonDiagonal (liftSetoid e t) := by
  obtain ⟨x, y, hxy, htxy⟩ := ht
  refine ⟨e (x, b₀), e (y, b₀), ?_, ?_⟩
  · intro h
    exact hxy (congrArg Prod.fst (e.injective h))
  · exact (liftSetoid_apply e t (x, b₀) (y, b₀)).2 ⟨rfl, htxy⟩

/-- The lift refines precisely the relation whose classes are coordinate fibers. -/
theorem liftSetoid_refines (s : Setoid α) (e : (β × ι) ≃ α)
    (hSame : ∀ u v : β × ι, s.r (e u) (e v) ↔ u.2 = v.2)
    (t : Setoid β) : Refines (liftSetoid e t) s := by
  intro a b hab
  obtain ⟨u, rfl⟩ := e.surjective a
  obtain ⟨v, rfl⟩ := e.surjective b
  exact (hSame u v).2 ((liftSetoid_apply e t u v).1 hab).1

/--
Uniform local components in P make the lifted relation D-invariant.
The transporter equation is the hypothesis; invariance of the lift is proved.
-/
theorem liftSetoid_invariant
    (D : Subgroup (Equiv.Perm α)) (P : Subgroup (Equiv.Perm β))
    (Q : Subgroup (Equiv.Perm ι)) (e : (β × ι) ≃ α)
    (hLocal : ∀ g : D, ∃ q : Q, ∀ b : ι, ∃ p : P, ∀ x : β,
      (g : Equiv.Perm α) (e (x, b)) =
        e ((p : Equiv.Perm β) x, (q : Equiv.Perm ι) b))
    (t : Setoid β) (ht : Invariant P t) : Invariant D (liftSetoid e t) := by
  intro g a b hab
  obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective b
  have hxy : i = j ∧ t.r x y := (liftSetoid_apply e t (x, i) (y, j)).1 hab
  rcases hxy with ⟨hij, hxy⟩
  subst j
  obtain ⟨q, hq⟩ := hLocal g
  obtain ⟨p, hp⟩ := hq i
  rw [hp x, hp y]
  exact (liftSetoid_apply e t
    ((p : Equiv.Perm β) x, (q : Equiv.Perm ι) i)
    ((p : Equiv.Perm β) y, (q : Equiv.Perm ι) i)).2 ⟨rfl, ht p x y hxy⟩

/--
Minimality of the original relation forces every non-diagonal invariant local
relation to be universal. Transitivity of P is supplied separately by the block
stabilizer construction when this result is used to prove primitivity.
-/
theorem base_relation_universal_of_minimal
    (D : Subgroup (Equiv.Perm α)) (P : Subgroup (Equiv.Perm β))
    (Q : Subgroup (Equiv.Perm ι)) (s : Setoid α) (hMin : IsMinimal D s)
    (e : (β × ι) ≃ α)
    (hSame : ∀ u v : β × ι, s.r (e u) (e v) ↔ u.2 = v.2)
    (hLocal : ∀ g : D, ∃ q : Q, ∀ b : ι, ∃ p : P, ∀ x : β,
      (g : Equiv.Perm α) (e (x, b)) =
        e ((p : Equiv.Perm β) x, (q : Equiv.Perm ι) b))
    (b₀ : ι) (t : Setoid β) (htInv : Invariant P t) (htNe : NonDiagonal t) :
    ∀ u v : β, t.r u v := by
  have hLiftInv : Invariant D (liftSetoid e t) :=
    liftSetoid_invariant D P Q e hLocal t htInv
  have hLiftNe : NonDiagonal (liftSetoid e t) :=
    liftSetoid_nonDiagonal e t b₀ htNe
  have hLiftRef : Refines (liftSetoid e t) s := liftSetoid_refines s e hSame t
  have hEq : liftSetoid e t = s := hMin.2.2 _ hLiftInv hLiftNe hLiftRef
  intro u v
  have hs : s.r (e (u, b₀)) (e (v, b₀)) := (hSame (u, b₀) (v, b₀)).2 rfl
  have ht : (liftSetoid e t).r (e (u, b₀)) (e (v, b₀)) := by
    rw [hEq]
    exact hs
  exact ((liftSetoid_apply e t (u, b₀) (v, b₀)).1 ht).2

end UniformCoordinates

end MinimalInvariantRelation
