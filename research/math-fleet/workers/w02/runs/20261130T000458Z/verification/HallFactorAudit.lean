import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Lean.Elab.Tactic.Omega

/-! Research helper. A finite capacity-one bipartite factor via Hall.
The edge type E can also index parallel edges; for a simple graph take E to be
 the subtype of allowed pairs. This is not a catalog proof. -/
namespace FleetFactor
open Finset
open scoped Classical
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

noncomputable def neighbors (left : E → X) (right : E → Y) (k : ℕ) :
    (X × Fin k ⊕ E) → Finset (Y × Fin k ⊕ E)
  | .inl a => (∅ : Finset (Y × Fin k)).disjSum
      (univ.filter fun e => left e = a.1)
  | .inr e => (({right e} : Finset Y) ×ˢ (univ : Finset (Fin k))).disjSum {e}

/-- The natural-number cut form avoids truncated subtraction. V is the set
of right vertices whose slots are already neighbors of private left nodes. -/
theorem gadget_hall (left : E → X) (right : E → Y) (k : ℕ)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        (univ.filter fun e : E => left e ∈ S ∧ right e ∉ V).card)
    (U : Finset (X × Fin k ⊕ E)) :
    U.card ≤ (U.biUnion (neighbors left right k)).card := by
  classical
  let S := U.toLeft.image Prod.fst
  let P := U.toRight
  let V := P.image right
  let Z := (univ : Finset E).filter fun e => left e ∈ S ∧ right e ∉ V
  let N := U.biUnion (neighbors left right k)
  have slots : U.toLeft ⊆ S ×ˢ (univ : Finset (Fin k)) := by
    intro a ha
    exact mem_product.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩, mem_univ _⟩
  have rightSlots : V ×ˢ (univ : Finset (Fin k)) ⊆ N.toLeft := by
    rintro ⟨y,i⟩ hy
    obtain ⟨e,he,hey⟩ := mem_image.mp (mem_product.mp hy).1
    apply mem_toLeft.mpr
    refine mem_biUnion.mpr ⟨Sum.inr e, mem_toRight.mp he, ?_⟩
    simp [neighbors,hey]
  have privateNodes : P ⊆ N.toRight := by
    intro e he
    exact mem_toRight.mpr (mem_biUnion.mpr
      ⟨Sum.inr e, mem_toRight.mp he, by simp [neighbors]⟩)
  have crossNodes : Z ⊆ N.toRight := by
    intro e he
    obtain ⟨a,ha,hae⟩ := mem_image.mp (mem_filter.mp he).2.1
    apply mem_toRight.mpr
    refine mem_biUnion.mpr ⟨Sum.inl a, mem_toLeft.mp ha, ?_⟩
    simpa [neighbors] using hae.symm
  have disj : Disjoint P Z := by
    apply Finset.disjoint_left.mpr
    intro e he hz
    exact (mem_filter.mp hz).2.2 (mem_image.mpr ⟨e,he,rfl⟩)
  have c1 : U.toLeft.card ≤ k * S.card := by
    simpa [mul_comm] using card_le_card slots
  have c2 : k * V.card ≤ N.toLeft.card := by
    simpa [mul_comm] using card_le_card rightSlots
  have c3 : P.card + Z.card ≤ N.toRight.card := by
    rw [← card_union_of_disjoint disj]
    exact card_le_card (union_subset privateNodes crossNodes)
  have cu : U.toLeft.card + P.card = U.card := card_toLeft_add_card_toRight
  have cn : N.toLeft.card + N.toRight.card = N.card := card_toLeft_add_card_toRight
  have hcut : k * S.card ≤ k * V.card + Z.card := cut S V
  change U.card ≤ N.card
  omega

/-- Equal side sizes turn the Hall injection into a bijection, including k=0. -/
theorem exists_auxiliary_equiv (left : E → X) (right : E → Y) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        (univ.filter fun e : E => left e ∈ S ∧ right e ∉ V).card) :
    ∃ f : (X × Fin k ⊕ E) ≃ (Y × Fin k ⊕ E),
      ∀ a, f a ∈ neighbors left right k a := by
  classical
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (neighbors left right k)).mp (gadget_hall left right k cut)
  have cards : Fintype.card (X × Fin k ⊕ E) = Fintype.card (Y × Fin k ⊕ E) := by
    simp [bal]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,cards⟩),hf⟩

/-- Extract a capacity-one factor from an auxiliary perfect matching. -/
theorem factor_of_auxiliary (left : E → X) (right : E → Y) (k : ℕ)
    (f : (X × Fin k ⊕ E) ≃ (Y × Fin k ⊕ E))
    (legal : ∀ a, f a ∈ neighbors left right k a) :
    ∃ F : Finset E,
      (∀ x, (F.filter fun e => left e = x).card = k) ∧
      (∀ y, (F.filter fun e => right e = y).card = k) := by
  classical
  have leftShape (a : X × Fin k) :
      ∃ e : E, f (.inl a) = .inr e ∧ left e = a.1 := by
    have h := legal (.inl a)
    cases he : f (.inl a) with
    | inl b => simp [he,neighbors] at h
    | inr e => exact ⟨e,by first | exact he | rfl,by simpa [he,neighbors] using h⟩
  have rightShape (b : Y × Fin k) :
      ∃ e : E, f (.inr e) = .inl b ∧ right e = b.1 := by
    obtain ⟨a,ha⟩ := f.surjective (.inl b)
    have h := legal a
    rcases a with a | e
    · simp [ha,neighbors] at h
    · refine ⟨e, ha, ?_⟩
      have hb : ∃ i : Fin k, (right e, i) = b := by
        simpa [ha, neighbors] using h
      obtain ⟨i, hi⟩ := hb
      exact congrArg Prod.fst hi
  let selected (e : E) : Prop := ∃ a : X × Fin k, f (.inl a) = .inr e
  have selected_iff (e : E) : selected e ↔ ∃ b : Y × Fin k, f (.inr e) = .inl b := by
    constructor
    · rintro ⟨a,ha⟩
      cases he : f (.inr e) with
      | inl b => exact ⟨b,by first | exact he | rfl⟩
      | inr e' =>
        have ee : e' = e := by simpa [he,neighbors] using legal (.inr e)
        have bad : Sum.inl a = Sum.inr e := f.injective (ha.trans (by simpa [ee] using he.symm))
        cases bad
    · rintro ⟨b,hb⟩
      obtain ⟨a,ha⟩ := f.surjective (.inr e)
      rcases a with a | e'
      · exact ⟨a,ha⟩
      · have ee : e = e' := by simpa [ha,neighbors] using legal (.inr e')
        subst e'
        rw [hb] at ha
        cases ha
  let F := (univ : Finset E).filter selected
  let pickL (x : X) (i : Fin k) := Classical.choose (leftShape (x,i))
  let pickR (y : Y) (i : Fin k) := Classical.choose (rightShape (y,i))
  have leftSpec (x : X) (i : Fin k) :
      f (.inl (x,i)) = .inr (pickL x i) ∧ left (pickL x i) = x :=
    Classical.choose_spec (leftShape (x,i))
  have rightSpec (y : Y) (i : Fin k) :
      f (.inr (pickR y i)) = .inl (y,i) ∧ right (pickR y i) = y :=
    Classical.choose_spec (rightShape (y,i))
  refine ⟨F,?_,?_⟩
  · intro x
    have inj : Function.Injective (pickL x) := by
      intro i j h
      have eq : Sum.inl (x,i) = Sum.inl (x,j) := f.injective
        (calc
          f (.inl (x,i)) = .inr (pickL x i) := (leftSpec x i).1
          _ = .inr (pickL x j) := by rw [h]
          _ = f (.inl (x,j)) := (leftSpec x j).1.symm)
      simpa using eq
    have same : (univ : Finset (Fin k)).image (pickL x) = F.filter (fun e => left e = x) := by
      ext e
      constructor
      · intro he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨(x,i),(leftSpec x i).1⟩⟩,(leftSpec x i).2⟩
      · intro he
        obtain ⟨hf,hx⟩ := mem_filter.mp he
        obtain ⟨⟨z,i⟩,hzi⟩ := (mem_filter.mp hf).2
        have hz : left e = z := by simpa [hzi,neighbors] using legal (.inl (z,i))
        have zx : z = x := hz.symm.trans hx
        have hxi : f (.inl (x, i)) = .inr e := by
          simpa only [zx] using hzi
        exact mem_image.mpr ⟨i, mem_univ _,
          Sum.inr.inj ((leftSpec x i).1.symm.trans hxi)⟩
    rw [← same,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro y
    have inj : Function.Injective (pickR y) := by
      intro i j h
      have eq : Sum.inl (y,i) = Sum.inl (y,j) :=
        calc
          Sum.inl (y,i) = f (.inr (pickR y i)) := (rightSpec y i).1.symm
          _ = f (.inr (pickR y j)) := by rw [h]
          _ = Sum.inl (y,j) := (rightSpec y j).1
      simpa using eq
    have same : (univ : Finset (Fin k)).image (pickR y) = F.filter (fun e => right e = y) := by
      ext e
      constructor
      · intro he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(selected_iff _).2 ⟨(y,i),(rightSpec y i).1⟩⟩,(rightSpec y i).2⟩
      · intro he
        obtain ⟨hf,hy⟩ := mem_filter.mp he
        obtain ⟨⟨z,i⟩,hzi⟩ := (selected_iff e).1 (mem_filter.mp hf).2
        have hz : right e = z := by simpa [hzi,neighbors,eq_comm] using legal (.inr e)
        have zy : z = y := hz.symm.trans hy
        have hyi : f (.inr e) = .inl (y, i) := by
          simpa only [zy] using hzi
        have eq : Sum.inr (pickR y i) = Sum.inr e := f.injective ((rightSpec y i).1.trans hyi.symm)
        exact mem_image.mpr ⟨i,mem_univ _,by simpa using eq⟩
    rw [← same,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-- The sufficient direction of the finite capacity-one factor criterion. -/
theorem exists_factor (left : E → X) (right : E → Y) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        (univ.filter fun e : E => left e ∈ S ∧ right e ∉ V).card) :
    ∃ F : Finset E,
      (∀ x, (F.filter fun e => left e = x).card = k) ∧
      (∀ y, (F.filter fun e => right e = y).card = k) := by
  obtain ⟨f,hf⟩ := exists_auxiliary_equiv left right k bal cut
  exact factor_of_auxiliary left right k f hf

end FleetFactor

#print axioms FleetFactor.exists_factor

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
