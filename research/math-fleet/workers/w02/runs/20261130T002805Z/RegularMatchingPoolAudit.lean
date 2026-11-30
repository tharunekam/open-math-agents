import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic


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

open scoped Classical

example {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (bal : Fintype.card X = Fintype.card Y)
    (row : ∀ x, ((Finset.univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((Finset.univ : Finset X).filter (fun x => R x y)).card = k) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) :=
  _root_.FleetRegular.exists_matching_pool R k hk bal row col

#print axioms FleetRegular.regular_hall
#print axioms FleetRegular.exists_perfect_matching
#print axioms FleetRegular.exists_decomposition
#print axioms FleetMatchingPool.matching_pool
#print axioms FleetRegular.exists_matching_pool
