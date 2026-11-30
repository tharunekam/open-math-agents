import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Lean.Elab.Tactic.Omega
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic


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



/-! Complementary research helper. A finite regular bipartite relation
decomposes into edge-disjoint perfect matchings. This is not the H2 schedule
or a catalog submission. -/

namespace FleetRegular

open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Positive equal degrees imply the full Hall condition. -/
theorem regular_hall (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((univ : Finset X).filter fun x => R x y).card = k)
    (S : Finset X) :
    S.card ≤ (S.biUnion fun x => (univ : Finset Y).filter (R x)).card := by
  classical
  let T := S.biUnion fun x => (univ : Finset Y).filter (R x)
  have rowT (x : X) (hx : x ∈ S) :
      T.bipartiteAbove R x = (univ : Finset Y).filter (R x) := by
    ext y
    simp only [mem_bipartiteAbove, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, h⟩⟩, h⟩
  have count : S.card * k ≤ T.card * k :=
    card_mul_le_card_mul R
      (fun x hx => by rw [rowT x hx, row x])
      (fun y _ => by
        calc
          (S.bipartiteBelow R y).card ≤
              ((univ : Finset X).filter fun x => R x y).card := by
            apply card_le_card
            intro x hx
            exact mem_filter.mpr ⟨mem_univ _, ((mem_bipartiteBelow R).mp hx).2⟩
          _ = k := col y)
  exact Nat.le_of_mul_le_mul_right count hk

/-- A positive regular relation on equal finite sides has a legal equivalence. -/
theorem exists_perfect_matching (R : X → Y → Prop) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y) (hk : 0 < k)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((univ : Finset X).filter fun x => R x y).card = k) :
    ∃ f : X ≃ Y, ∀ x, R x (f x) := by
  classical
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun x => (univ : Finset Y).filter (R x))).mp
      (regular_hall R k hk row col)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, bal⟩), ?_⟩
  intro x
  exact (mem_filter.mp (hf x)).2

/-- Every finite regular balanced bipartite relation is a union of k
pointwise edge-disjoint legal perfect matchings. No nonempty-side hypothesis
is needed for this indexed-family statement. -/
theorem exists_decomposition (R : X → Y → Prop) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((univ : Finset X).filter fun x => R x y).card = k) :
    ∃ σ : Fin k → (X ≃ Y),
      (∀ i x, R x (σ i x)) ∧
      (∀ i j x, σ i x = σ j x → i = j) := by
  classical
  induction k generalizing R with
  | zero =>
      refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ k ih =>
      obtain ⟨f, hf⟩ := exists_perfect_matching R (k + 1) bal (Nat.succ_pos _) row col
      let R' : X → Y → Prop := fun x y => R x y ∧ y ≠ f x
      letI : DecidableRel R' := fun _ _ => Classical.propDecidable _
      have row' (x : X) : ((univ : Finset Y).filter (R' x)).card = k := by
        have erase_eq : (univ : Finset Y).filter (R' x) =
            ((univ : Finset Y).filter (R x)).erase (f x) := by
          ext y
          simp [R', and_comm]
        rw [erase_eq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hf x⟩), row x]
        exact Nat.add_sub_cancel k 1
      have col' (y : Y) : ((univ : Finset X).filter fun x => R' x y).card = k := by
        have erase_eq : (univ : Finset X).filter (fun x => R' x y) =
            ((univ : Finset X).filter fun x => R x y).erase (f.symm y) := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_erase]
          change (R x y ∧ y ≠ f x) ↔ (x ≠ f.symm y ∧ R x y)
          constructor
          · rintro ⟨hxy, hne⟩
            refine ⟨?_, hxy⟩
            intro hx
            apply hne
            simp [hx]
          · rintro ⟨hne, hxy⟩
            refine ⟨hxy, ?_⟩
            intro hy
            exact hne (f.eq_symm_apply.mpr hy.symm)
        have hmem : f.symm y ∈ (univ : Finset X).filter fun x => R x y := by
          exact mem_filter.mpr ⟨mem_univ _, by simpa using hf (f.symm y)⟩
        rw [erase_eq, card_erase_of_mem hmem, col y]
        exact Nat.add_sub_cancel k 1
      obtain ⟨σ, hlegal, hdisjoint⟩ := ih R' row' col'
      refine ⟨Fin.cases f σ, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hf
        · intro x
          exact (hlegal j x).1
      · intro i j x
        refine Fin.cases ?_ (fun a => ?_) i
        · refine Fin.cases ?_ (fun b => ?_) j
          · exact fun _ => rfl
          · intro h
            exact False.elim ((hlegal b x).2 h.symm)
        · refine Fin.cases ?_ (fun b => ?_) j
          · intro h
            exact False.elim ((hlegal a x).2 h)
          · intro h
            exact congrArg Fin.succ (hdisjoint a b x h)

/-- A pointwise edge-disjoint legal family of k matchings covers every edge
when every row of the relation has exactly k elements. -/
theorem decomposition_covers (R : X → Y → Prop) (k : ℕ)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (σ : Fin k → (X ≃ Y))
    (legal : ∀ i x, R x (σ i x))
    (disjoint : ∀ i j x, σ i x = σ j x → i = j) :
    ∀ x y, R x y ↔ ∃ i, σ i x = y := by
  classical
  intro x y
  have inj : Function.Injective (fun i => σ i x) := fun i j h => disjoint i j x h
  have image_eq : (univ : Finset (Fin k)).image (fun i => σ i x) =
      (univ : Finset Y).filter (R x) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _, legal i x⟩
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, row x]
  constructor
  · intro h
    have hy : y ∈ (univ : Finset (Fin k)).image (fun i => σ i x) := by
      rw [image_eq]
      exact mem_filter.mpr ⟨mem_univ _, h⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp hy
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact legal i x

end FleetRegular

#print axioms FleetRegular.regular_hall
#print axioms FleetRegular.exists_perfect_matching
#print axioms FleetRegular.exists_decomposition

#print axioms FleetRegular.decomposition_covers


/-! Research helper: a nonempty finite pool from an edge-disjoint family.
This does not establish the global guest-colored matching schedule. -/
namespace FleetMatchingPool
open Finset
open scoped Classical

theorem matching_pool {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (σ : Fin k → X ≃ Y)
    (legal : ∀ i x, R x (σ i x))
    (edge_disjoint : ∀ i j x, σ i x = σ j x → i = j) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  classical
  let P := (univ : Finset (Fin k)).image σ
  have inj : Function.Injective σ := by
    intro i j hij
    exact edge_disjoint i j (Classical.arbitrary X)
      (congrArg (fun f : X ≃ Y => f (Classical.arbitrary X)) hij)
  have count : P.card = k := by
    simpa [P] using card_image_of_injective (univ : Finset (Fin k)) inj
  have sparse (x : X) (y : Y) : (P.filter fun f => f x = y).card ≤ 1 := by
    apply card_le_one.mpr
    intro f hf g hg
    obtain ⟨hf, hfy⟩ := mem_filter.mp hf
    obtain ⟨hg, hgy⟩ := mem_filter.mp hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    obtain ⟨j, _, rfl⟩ := mem_image.mp hg
    exact congrArg σ (edge_disjoint i j x (hfy.trans hgy.symm))
  refine ⟨P, count, card_pos.mp (count ▸ hk), ?_, sparse, ?_⟩
  · intro f hf x
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    exact legal i x
  · intro x y
    rw [count]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast sparse x y) (Nat.cast_nonneg k)

end FleetMatchingPool

#print axioms FleetMatchingPool.matching_pool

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
