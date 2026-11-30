import Mathlib
import W08Multiplicity

/-!
# From canonical four-vertex completion to arbitrary three-face closure

UNCOMPILED complementary W08 source. This file proves a finite permutation
interface; it does not assume or assert a new geometric theorem or a catalogue
result. All completion and realization hypotheses are explicit.

The canonical input has the same vertex order as Erdos827Fan.complete_block:
the faces abc, abd, acd through a common vertex complete the opposite face bcd.
The conclusion is the arbitrary-order ThreeClosed predicate used by
W08Multiplicity. No assumption that the selected faces were already ordered
around their common vertex is hidden in the statement.

Pinned source: tharunekam/open-math-agents at
9022c04362ddea54f83818720ab39cf3251986c7.
Pinned Mathlib: 0df444a360eaa60ab8c11dca51a86af692955474.
-/

open Finset
open scoped Classical

namespace W08FaceClosure

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

private theorem face_eq_erase {Q T : Finset α} (hQ : Q.card = 4)
    (hT : T ∈ Q.powersetCard 3) : ∃ v ∈ Q, T = Q.erase v := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
  have hdiff : (Q \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hQ, hcard]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiff
  have hvdiff : v ∈ Q \ T := by rw [hv]; simp
  obtain ⟨hvQ, hvT⟩ := Finset.mem_sdiff.mp hvdiff
  refine ⟨v, hvQ, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
    intro h
    exact hvT (h ▸ hx)
  · have := Finset.card_erase_add_one hvQ
    omega

/-- The four three-element faces are explicit, independently of any coloring. -/
theorem four_faces (a b c d : α)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ({a, b, c, d} : Finset α).powersetCard 3 =
      {{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} := by
  have hQ : ({a, b, c, d} : Finset α).card = 4 := by
    simp [ab, ac, ad, bc, bd, cd]
  ext T
  constructor
  · intro hT
    obtain ⟨v, hv, heq⟩ := face_eq_erase hQ hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · have face : T = {b, c, d} := by
        rw [heq]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        grind
      simp [face]
    · have face : T = {a, c, d} := by
        rw [heq]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        grind
      simp [face]
    · have face : T = {a, b, d} := by
        rw [heq]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        grind
      simp [face]
    · have face : T = {a, b, c} := by
        rw [heq]
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        grind
      simp [face]
  · intro hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;>
      simp [Finset.mem_powersetCard, ab, ac, ad, bc, bd, cd]

private theorem closed_of_four_rules {β : Type*} [DecidableEq β]
    (color : β → κ) (a b c d : β)
    (abc : color a = color b → color a = color c → color a = color d)
    (abd : color a = color b → color a = color d → color a = color c)
    (acd : color a = color c → color a = color d → color a = color b)
    (bcd : color b = color c → color b = color d → color b = color a) :
    _root_.W08Multiplicity.ThreeClosed {a, b, c, d} color := by
  intro p hp q hq r hr hpq hpr hqr cpq cpr t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr ht
  rcases hp with rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl <;>
    try contradiction
  all_goals
    rcases ht with rfl | rfl | rfl | rfl <;> grind

/-- Canonical completion at each possible common vertex gives closure for any
three distinct faces, in any order. Every membership and disequality needed by
the canonical completion input is present in its type. -/
theorem threeClosed_of_canonical_completion
    (X Q : Finset α) (color : Finset α → κ) (hQ : Q.card = 4) (hQX : Q ⊆ X)
    (complete : ∀ a b c d : α,
      ({a, b, c, d} : Finset α) ⊆ X →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      color {a, b, c} = color {a, b, d} →
      color {a, b, c} = color {a, c, d} →
      color {a, b, c} = color {b, c, d}) :
    _root_.W08Multiplicity.ThreeClosed (Q.powersetCard 3) color := by
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := Finset.card_eq_four.mp hQ
  rw [four_faces a b c d ab ac ad bc bd cd]
  have swap3 (u v w : α) : ({u, v, w} : Finset α) = {v, u, w} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have rotate3 (u v w : α) : ({u, v, w} : Finset α) = {v, w, u} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  apply closed_of_four_rules color {a, b, c} {a, b, d} {a, c, d} {b, c, d}
  · exact complete a b c d hQX ab ac ad bc bd cd
  · have carrier : ({b, a, c, d} : Finset α) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have rule := complete b a c d (by rw [carrier]; exact hQX)
      ab.symm bc bd ac ad cd
    rw [swap3 b a c, swap3 b a d] at rule
    exact rule
  · have carrier : ({c, a, b, d} : Finset α) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have rule := complete c a b d (by rw [carrier]; exact hQX)
      ac.symm bc.symm cd ab ad bd
    rw [rotate3 c a b, swap3 c a d, swap3 c b d] at rule
    exact rule
  · have carrier : ({d, a, b, c} : Finset α) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have rule := complete d a b c (by rw [carrier]; exact hQX)
      ad.symm bd.symm cd.symm ab ac bc
    rw [rotate3 d a b, rotate3 d a c, rotate3 d b c] at rule
    exact rule

/-- A realization equivalence converts an external canonical completion theorem
into the color closure. For the planar application, `OnRadius` is the existing
`Erdos827.OnCircleOfRadius`; both geometric inputs remain explicit here. -/
theorem threeClosed_of_realized_completion
    (X Q : Finset α) (color : Finset α → κ) (OnRadius : Finset α → κ → Prop)
    (hQ : Q.card = 4) (hQX : Q ⊆ X)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r, color T = r ↔ OnRadius T r)
    (complete : ∀ a b c d : α,
      ({a, b, c, d} : Finset α) ⊆ X →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ r, OnRadius {a, b, c} r → OnRadius {a, b, d} r →
        OnRadius {a, c, d} r → OnRadius {b, c, d} r) :
    _root_.W08Multiplicity.ThreeClosed (Q.powersetCard 3) color := by
  apply threeClosed_of_canonical_completion X Q color hQ hQX
  intro a b c d m ab ac ad bc bd cd cab cab'
  have ax : a ∈ X := m (by simp)
  have bx : b ∈ X := m (by simp)
  have cx : c ∈ X := m (by simp)
  have dx : d ∈ X := m (by simp)
  have small {u v w : α} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X) :
      ({u, v, w} : Finset α) ⊆ X :=
    Finset.insert_subset hu (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hw))
  have hABC : OnRadius {a, b, c} (color {a, b, c}) :=
    (realizes _ (small ax bx cx) (by simp [ab, ac, bc]) _).mp rfl
  have hABD : OnRadius {a, b, d} (color {a, b, c}) :=
    (realizes _ (small ax bx dx) (by simp [ab, ad, bd]) _).mp cab.symm
  have hACD : OnRadius {a, c, d} (color {a, b, c}) :=
    (realizes _ (small ax cx dx) (by simp [ac, ad, cd]) _).mp cab'.symm
  have hBCD := complete a b c d m ab ac ad bc bd cd (color {a, b, c}) hABC hABD hACD
  exact ((realizes _ (small bx cx dx) (by simp [bc, bd, cd]) _).mpr hBCD).symm

end W08FaceClosure

/-! Expanded guards: no theorem-derived specification and no geometric axiom. -/
namespace W08FaceClosureGuard

theorem closure_explicit {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (X Q : Finset α) (color : Finset α → κ) (hQ : Q.card = 4) (hQX : Q ⊆ X)
    (complete : ∀ a b c d : α,
      ({a, b, c, d} : Finset α) ⊆ X →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      color {a, b, c} = color {a, b, d} →
      color {a, b, c} = color {a, c, d} →
      color {a, b, c} = color {b, c, d}) :
    ∀ A ∈ Q.powersetCard 3, ∀ B ∈ Q.powersetCard 3, ∀ C ∈ Q.powersetCard 3,
      A ≠ B → A ≠ C → B ≠ C → color A = color B → color A = color C →
      ∀ D ∈ Q.powersetCard 3, color A = color D :=
  _root_.W08FaceClosure.threeClosed_of_canonical_completion X Q color hQ hQX complete

theorem realized_closure_explicit {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (X Q : Finset α) (color : Finset α → κ) (OnRadius : Finset α → κ → Prop)
    (hQ : Q.card = 4) (hQX : Q ⊆ X)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r, color T = r ↔ OnRadius T r)
    (complete : ∀ a b c d : α,
      ({a, b, c, d} : Finset α) ⊆ X →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ r, OnRadius {a, b, c} r → OnRadius {a, b, d} r →
        OnRadius {a, c, d} r → OnRadius {b, c, d} r) :
    ∀ A ∈ Q.powersetCard 3, ∀ B ∈ Q.powersetCard 3, ∀ C ∈ Q.powersetCard 3,
      A ≠ B → A ≠ C → B ≠ C → color A = color B → color A = color C →
      ∀ D ∈ Q.powersetCard 3, color A = color D :=
  _root_.W08FaceClosure.threeClosed_of_realized_completion
    X Q color OnRadius hQ hQX realizes complete

end W08FaceClosureGuard

#print axioms _root_.W08FaceClosure.four_faces
#print axioms _root_.W08FaceClosure.threeClosed_of_canonical_completion
#print axioms _root_.W08FaceClosure.threeClosed_of_realized_completion
#print axioms _root_.W08FaceClosureGuard.closure_explicit
#print axioms _root_.W08FaceClosureGuard.realized_closure_explicit
