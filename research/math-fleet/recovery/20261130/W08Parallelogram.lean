import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1
import W08Multiplicity

/-!
# A geometric parallelogram cannot have four equal face circumradii

UNCOMPILED until an exact-file hosted Lean check and actual axiom reports are
recorded. This is complementary W08 work, not a catalogue proof or submission.

All geometric predicates below are the original project predicates.
The geometric input is the original Erdos827Fan.third_face_forces_fourth;
its vector identity, not a new circle axiom, drives the contradiction.

Pinned source:
tharunekam/open-math-agents at 9022c04362ddea54f83818720ab39cf3251986c7,
reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean,
Git blob e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f.

The small private four_not_on_one helper is reproduced from that source.
Retained source credits: @bnb9001; fixed-chord geometry and radius coloring
by @ivillar (#4882), reusing @Genbox (#1550). The original reduction's
central-reflection construction is reused through its exported theorem.

The TwoTwo corollary assumes its local pair lower bound and ThreeClosed
explicitly. It neither supplies a fan witness nor silently assumes that
every parallelogram is a fan at a vertex of X.
-/

open Finset EuclideanGeometry Erdos827
open scoped Classical EuclideanGeometry

namespace W08Parallelogram

private theorem four_not_on_one {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a,b,c,d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (o : ℝ²) (r : ℝ) (ao : dist a o = r) (bo : dist b o = r)
    (co : dist c o = r) (do' : dist d o = r) : False := by
  apply gp.2 (({a,b,c,d} : Finset ℝ²) : Set ℝ²) m
  · simp [ab,ac,ad,bc,bd,cd]
  · refine ⟨o,r,?_⟩
    intro x hx
    simp only [mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption

/-- Even the three faces through a cannot share one radius in a
nondegenerate parallelogram lying in the given general-position set. -/
theorem three_radius_faces_impossible
    (X : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (a b c d : ℝ²) (m : ({a, b, c, d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (par : a + c = b + d) (r : ℝ)
    (abc : _root_.Erdos827.OnCircleOfRadius {a, b, c} r)
    (abd : _root_.Erdos827.OnCircleOfRadius {a, b, d} r)
    (acd : _root_.Erdos827.OnCircleOfRadius {a, c, d} r) : False := by
  obtain ⟨o, ho⟩ := abc
  obtain ⟨p, hp⟩ := abd
  obtain ⟨q, hq⟩ := acd
  have ao := ho a (by simp)
  have bo := ho b (by simp)
  have co := ho c (by simp)
  have ap := hp a (by simp)
  have bp := hp b (by simp)
  have dp := hp d (by simp)
  have aq := hq a (by simp)
  have cq := hq c (by simp)
  have dq := hq d (by simp)
  have distinct := four_not_on_one gp m ab ac ad bc bd cd
  have op : o ≠ p := fun h => distinct o r ao bo co (h ▸ dp)
  have oq : o ≠ q := fun h => distinct o r ao bo co (h ▸ dq)
  have pq : p ≠ q := fun h => distinct p r ap bp (h ▸ cq) dp
  have hd := (_root_.Erdos827Fan.third_face_forces_fourth
    ab ac ad op oq pq ao bo co ap bp dp aq cq dq).1
  have doubled : o + o = b + b := by
    calc
      o + o = a + b + c - d := by rw [hd]; abel
      _ = (a + c - d) + b := by abel
      _ = b + b := by rw [par]; abel
  have ob : o = b := by
    ext i
    have hi := congrArg (fun z : ℝ² => z i) doubled
    simp only [PiLp.add_apply] at hi
    linarith
  have rz : r = 0 := by simpa only [ob, dist_self] using bo.symm
  have az : dist a b = 0 := by simpa only [ob, rz] using ao
  exact ab (dist_eq_zero.mp az)

/-- A radius-realizing coloring on a nondegenerate parallelogram is not
AllEqual on its four three-element faces. -/
theorem parallelogram_not_allEqual
    (X : Finset ℝ²) (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (a b c d : ℝ²) (m : ({a, b, c, d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (par : a + c = b + d)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    ¬ _root_.W08Multiplicity.AllEqual
      (({a, b, c, d} : Finset ℝ²).powersetCard 3) color := by
  intro hall
  have hABC : ({a, b, c} : Finset ℝ²) ∈
      ({a, b, c, d} : Finset ℝ²).powersetCard 3 := by
    simp [Finset.mem_powersetCard, ab, ac, ad, bc, bd, cd]
  have hABD : ({a, b, d} : Finset ℝ²) ∈
      ({a, b, c, d} : Finset ℝ²).powersetCard 3 := by
    simp [Finset.mem_powersetCard, ab, ac, ad, bc, bd, cd]
  have hACD : ({a, c, d} : Finset ℝ²) ∈
      ({a, b, c, d} : Finset ℝ²).powersetCard 3 := by
    simp [Finset.mem_powersetCard, ab, ac, ad, bc, bd, cd]
  have abc : _root_.Erdos827.OnCircleOfRadius {a, b, c} (color {a, b, c}) :=
    (realizes _ ((Finset.mem_powersetCard.mp hABC).1.trans m)
      (Finset.mem_powersetCard.mp hABC).2 _).mp rfl
  have abd : _root_.Erdos827.OnCircleOfRadius {a, b, d} (color {a, b, c}) :=
    (realizes _ ((Finset.mem_powersetCard.mp hABD).1.trans m)
      (Finset.mem_powersetCard.mp hABD).2 _).mp (hall _ hABC _ hABD).symm
  have acd : _root_.Erdos827.OnCircleOfRadius {a, c, d} (color {a, b, c}) :=
    (realizes _ ((Finset.mem_powersetCard.mp hACD).1.trans m)
      (Finset.mem_powersetCard.mp hACD).2 _).mp (hall _ hABC _ hACD).symm
  exact three_radius_faces_impossible
    X gp a b c d m ab ac ad bc bd cd par (color {a, b, c}) abc abd acd

/-- The fan application's at-least-four lower bound must be the TwoTwo case:
the all-equal alternative is excluded by the original planar geometry. -/
theorem parallelogram_twoTwo
    (X : Finset ℝ²) (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (a b c d : ℝ²) (m : ({a, b, c, d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (par : a + c = b + d)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r)
    (closed : _root_.W08Multiplicity.ThreeClosed
      (({a, b, c, d} : Finset ℝ²).powersetCard 3) color)
    (many : 4 ≤ _root_.W08Multiplicity.OrderedPairCount
      (({a, b, c, d} : Finset ℝ²).powersetCard 3) color) :
    _root_.W08Multiplicity.TwoTwo
      (({a, b, c, d} : Finset ℝ²).powersetCard 3) color := by
  have hQ : ({a, b, c, d} : Finset ℝ²).card = 4 := by
    simp [ab, ac, ad, bc, bd, cd]
  have hF : (({a, b, c, d} : Finset ℝ²).powersetCard 3).card = 4 := by
    rw [Finset.card_powersetCard, hQ]
    decide
  have notAll := parallelogram_not_allEqual
    X color gp a b c d m ab ac ad bc bd cd par realizes
  rcases _root_.W08Multiplicity.four_color_cases
    (({a, b, c, d} : Finset ℝ²).powersetCard 3) color hF closed with h | h | h | h
  · have hzero := h.1
    omega
  · have htwo := h.1
    omega
  · exact h.2.2.1
  · exact False.elim (notAll h.2.2.2)

end W08Parallelogram

/-! Explicit guards retain the original geometry predicates and spell out
the local counting and closure predicates independently. -/
namespace W08ParallelogramGuards

theorem three_faces_explicit
    (X : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (a b c d : ℝ²) (m : ({a, b, c, d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (par : a + c = b + d) (r : ℝ)
    (abc : _root_.Erdos827.OnCircleOfRadius {a, b, c} r)
    (abd : _root_.Erdos827.OnCircleOfRadius {a, b, d} r)
    (acd : _root_.Erdos827.OnCircleOfRadius {a, c, d} r) : False :=
  _root_.W08Parallelogram.three_radius_faces_impossible
    X gp a b c d m ab ac ad bc bd cd par r abc abd acd

theorem not_all_equal_explicit
    (X : Finset ℝ²) (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (a b c d : ℝ²) (m : ({a, b, c, d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (par : a + c = b + d)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    ¬ (∀ T ∈ ({a, b, c, d} : Finset ℝ²).powersetCard 3,
      ∀ U ∈ ({a, b, c, d} : Finset ℝ²).powersetCard 3, color T = color U) := by
  intro hall
  exact (_root_.W08Parallelogram.parallelogram_not_allEqual
    X color gp a b c d m ab ac ad bc bd cd par realizes) hall

theorem two_two_explicit
    (X : Finset ℝ²) (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (a b c d : ℝ²) (m : ({a, b, c, d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (par : a + c = b + d)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r)
    (closed : ∀ A ∈ ({a, b, c, d} : Finset ℝ²).powersetCard 3,
      ∀ B ∈ ({a, b, c, d} : Finset ℝ²).powersetCard 3,
      ∀ C ∈ ({a, b, c, d} : Finset ℝ²).powersetCard 3,
        A ≠ B → A ≠ C → B ≠ C → color A = color B → color A = color C →
        ∀ D ∈ ({a, b, c, d} : Finset ℝ²).powersetCard 3, color A = color D)
    (many : 4 ≤
      ((({a, b, c, d} : Finset ℝ²).powersetCard 3 ×ˢ
        ({a, b, c, d} : Finset ℝ²).powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1)).card) :
    ∀ T ∈ ({a, b, c, d} : Finset ℝ²).powersetCard 3,
      ((({a, b, c, d} : Finset ℝ²).powersetCard 3).filter
        (fun U => color U = color T)).card = 2 := by
  classical
  have hmany : 4 ≤ _root_.W08Multiplicity.OrderedPairCount
      (({a, b, c, d} : Finset ℝ²).powersetCard 3) color := by
    calc
      4 ≤ _ := many
      _ = _root_.W08Multiplicity.OrderedPairCount
          (({a, b, c, d} : Finset ℝ²).powersetCard 3) color := by
        unfold _root_.W08Multiplicity.OrderedPairCount
        apply congrArg Finset.card
        ext x
        simp only [Finset.mem_filter]
  have ht := _root_.W08Parallelogram.parallelogram_twoTwo
    X color gp a b c d m ab ac ad bc bd cd par realizes closed hmany
  refine Iff.mp ?_ ht
  unfold _root_.W08Multiplicity.TwoTwo
  apply forall_congr'
  intro T
  apply forall_congr'
  intro hT
  apply iff_of_eq
  apply congrArg (fun n : ℕ => n = 2)
  apply congrArg Finset.card
  ext U
  simp only [Finset.mem_filter]

end W08ParallelogramGuards

#print axioms _root_.Erdos827Fan.third_face_forces_fourth
#print axioms _root_.W08Parallelogram.three_radius_faces_impossible
#print axioms _root_.W08Parallelogram.parallelogram_not_allEqual
#print axioms _root_.W08Parallelogram.parallelogram_twoTwo
#print axioms _root_.W08ParallelogramGuards.three_faces_explicit
#print axioms _root_.W08ParallelogramGuards.not_all_equal_explicit
#print axioms _root_.W08ParallelogramGuards.two_two_explicit
