import Mathlib
import W08Multiplicity

/-!
# Exact union-fiber aggregation of shared-edge equal-color triangle pairs

Status: UNCOMPILED until an exact-file Lean check is recorded. This is an
isolated complementary W08 helper, not a catalogue proof or target claim.

The union-fiber decomposition is unconditional finite combinatorics. The
2*d + 2*d22 + 10*d4 identity explicitly assumes ThreeClosed on every four-set's
face coloring; that geometric input is not supplied by this module.

Source provenance:
* tharunekam/open-math-agents at 9022c04362ddea54f83818720ab39cf3251986c7
* reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.lean
* Git blob c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3
* The private two_faces proof is reproduced from OMA.DenseMany.two_faces.
* The union-membership/cardinality pattern follows OMA.DenseMany.adj_lower.

Original source credits:
Credit: @bnb9001.
Reused code: fixed-chord bound and radius coloring by @ivillar (#4882) and
@Genbox (#1550); shadow budget and link counting by Marcus Buffett (#4926)
and @lettucrisp (#25886).

Local classification and its summation are imported from the complementary
W08Multiplicity module. See W08PairAggregation-notes.md for scope and review.
-/

namespace W08PairAggregation

open Finset
open scoped Classical

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

/-- The exact ordered shared-edge equal-color pair predicate used by tri_bound.
Both orientations of every qualifying unordered pair are retained. -/
def SharedEdgePairs (X : Finset α) (color : Finset α → κ) :
    Finset (Finset α × Finset α) :=
  (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
    (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1 ∧ (x.1 ∩ x.2).card = 2)

private lemma two_faces {Q p q : Finset α} (hQ : Q.card = 4) (hp : p ⊆ Q) (hq : q ⊆ Q)
    (p3 : p.card = 3) (q3 : q.card = 3) (ne : p ≠ q) : (p ∩ q).card = 2 ∧ p ∪ q = Q := by
  have u := card_union_add_card_inter p q
  have le4 := card_le_card (union_subset hp hq)
  have lt3 : (p ∩ q).card ≠ 3 := by
    intro h
    have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
    have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
    exact ne (e1.symm.trans e2)
  have le3 : (p ∩ q).card ≤ 3 := p3 ▸ card_le_card inter_subset_left
  refine ⟨by omega, eq_of_subset_of_card_le (union_subset hp hq) (by omega)⟩

/-- Every qualifying pair has a four-element union inside X. -/
theorem union_mem_foursets (X : Finset α) (color : Finset α → κ)
    {x : Finset α × Finset α} (hx : x ∈ SharedEdgePairs X color) :
    x.1 ∪ x.2 ∈ X.powersetCard 4 := by
  obtain ⟨hx, -, -, hint⟩ := mem_filter.mp hx
  obtain ⟨h1, h2⟩ := mem_product.mp hx
  obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
  obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
  have hu := card_union_add_card_inter x.1 x.2
  exact mem_powersetCard.mpr ⟨union_subset s1 s2, by omega⟩

/-- The complete union fiber, with equality rather than an inclusion.
Two distinct three-faces of a four-set automatically share an edge and span it. -/
theorem union_fiber_eq (X : Finset α) (color : Finset α → κ)
    {Q : Finset α} (hQ : Q ∈ X.powersetCard 4) :
    (SharedEdgePairs X color).filter (fun x => x.1 ∪ x.2 = Q) =
      ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1)) := by
  obtain ⟨qX, q4⟩ := mem_powersetCard.mp hQ
  ext x
  constructor
  · intro hx
    obtain ⟨hx, hunion⟩ := mem_filter.mp hx
    obtain ⟨hx, hne, hcolor, -⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨-, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨-, c2⟩ := mem_powersetCard.mp h2
    have s1 : x.1 ⊆ Q := by
      rw [← hunion]
      exact subset_union_left
    have s2 : x.2 ⊆ Q := by
      rw [← hunion]
      exact subset_union_right
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨s1, c1⟩, mem_powersetCard.mpr ⟨s2, c2⟩⟩,
      hne, hcolor⟩
  · intro hx
    obtain ⟨hx, hne, hcolor⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    obtain ⟨s1, c1⟩ := mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := mem_powersetCard.mp h2
    obtain ⟨hint, hunion⟩ := two_faces q4 s1 s2 c1 c2 (Ne.symm hne)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨s1.trans qX, c1⟩,
       mem_powersetCard.mpr ⟨s2.trans qX, c2⟩⟩,
      hne, hcolor, hint⟩, hunion⟩

/-- Exact decomposition of the global ordered pair count by its unique union.
No ThreeClosed, edge-fiber cap, or geometric hypothesis is needed here. -/
theorem shared_edge_count_eq_sum (X : Finset α) (color : Finset α → κ) :
    (SharedEdgePairs X color).card =
      ∑ Q ∈ X.powersetCard 4,
        _root_.W08Multiplicity.OrderedPairCount (Q.powersetCard 3) color := by
  have maps : ∀ x ∈ SharedEdgePairs X color, x.1 ∪ x.2 ∈ X.powersetCard 4 := by
    intro x hx
    exact union_mem_foursets X color hx
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_congr rfl
  intro Q hQ
  rw [union_fiber_eq X color hQ]
  rfl

/-- A four-element vertex set has four three-element faces. -/
theorem four_face_card {Q : Finset α} (hQ : Q.card = 4) :
    (Q.powersetCard 3).card = 4 := by
  rw [Finset.card_powersetCard, hQ]
  decide

/-- Global A = 2*d + 2*d22 + 10*d4 under explicitly supplied local closure.
All three counts on the right use independent structural predicates. -/
theorem global_count_identity (X : Finset α) (color : Finset α → κ)
    (closed : ∀ Q ∈ X.powersetCard 4,
      _root_.W08Multiplicity.ThreeClosed (Q.powersetCard 3) color) :
    (SharedEdgePairs X color).card =
      2 * ((X.powersetCard 4).filter
        (fun Q => _root_.W08Multiplicity.Bad (Q.powersetCard 3) color)).card +
      2 * ((X.powersetCard 4).filter
        (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color)).card +
      10 * ((X.powersetCard 4).filter
        (fun Q => _root_.W08Multiplicity.AllEqual (Q.powersetCard 3) color)).card := by
  rw [shared_edge_count_eq_sum]
  refine _root_.W08Multiplicity.sum_local_count_identity
    (X.powersetCard 4) (fun Q => Q.powersetCard 3) color ?_ closed
  intro Q hQ
  exact four_face_card (mem_powersetCard.mp hQ).2

/-- The original at-least-six union-fiber family is exactly the all-equal family
under the same local closure input. Taking cardinalities yields d3 = d4. -/
theorem rich_foursets_eq_all_equal (X : Finset α) (color : Finset α → κ)
    (closed : ∀ Q ∈ X.powersetCard 4,
      _root_.W08Multiplicity.ThreeClosed (Q.powersetCard 3) color) :
    (X.powersetCard 4).filter
        (fun Q => 6 ≤ ((SharedEdgePairs X color).filter
          (fun x => x.1 ∪ x.2 = Q)).card) =
      (X.powersetCard 4).filter
        (fun Q => _root_.W08Multiplicity.AllEqual (Q.powersetCard 3) color) := by
  ext Q
  simp only [mem_filter]
  constructor
  · rintro ⟨hQ, hsix⟩
    refine ⟨hQ, ?_⟩
    rw [union_fiber_eq X color hQ] at hsix
    exact (_root_.W08Multiplicity.six_le_iff_all_equal
      (Q.powersetCard 3) color (four_face_card (mem_powersetCard.mp hQ).2)
      (closed Q hQ)).mp hsix
  · rintro ⟨hQ, hall⟩
    refine ⟨hQ, ?_⟩
    rw [union_fiber_eq X color hQ]
    exact (_root_.W08Multiplicity.six_le_iff_all_equal
      (Q.powersetCard 3) color (four_face_card (mem_powersetCard.mp hQ).2)
      (closed Q hQ)).mpr hall

end W08PairAggregation

/-!
Explicit guards expand the global pair predicate, local count, closure, and
structural counts. Root-qualified proof terms prevent accidental local aliases.
These guards and all declarations above remain uncompiled until checked.
-/

namespace W08PairAggregationGuards

open Finset
open scoped Classical

/-- Capture both decision procedures as ordinary arguments before unfolding
predicates. This transports the exact finsets in the guard, without asking
typeclass synthesis to replace a decision attached to an opaque predicate. -/
private theorem filter_transport {β : Type*} (s t : Finset β)
    (p q : β → Prop) (dp : DecidablePred p) (dq : DecidablePred q)
    (sets : s = t) (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter β p dp s = @Finset.filter β q dq t := by
  subst t
  exact @_root_.Finset.filter_congr β p q dp dq s h

theorem decomposition_explicit {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (X : Finset α) (color : Finset α → κ) :
    ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1 ∧ (x.1 ∩ x.2).card = 2)).card =
    ∑ Q ∈ X.powersetCard 4,
      ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1)).card := by
  classical
  calc
    _ = (_root_.W08PairAggregation.SharedEdgePairs X color).card := by
      apply congrArg Finset.card
      ext x
      simp only [_root_.W08PairAggregation.SharedEdgePairs, Finset.mem_filter]
    _ = ∑ Q ∈ X.powersetCard 4,
        _root_.W08Multiplicity.OrderedPairCount (Q.powersetCard 3) color :=
      _root_.W08PairAggregation.shared_edge_count_eq_sum X color
    _ = _ := by
      apply Finset.sum_congr rfl
      intro Q hQ
      unfold _root_.W08Multiplicity.OrderedPairCount
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter]

theorem global_identity_explicit {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (X : Finset α) (color : Finset α → κ)
    (closed : ∀ Q ∈ X.powersetCard 4,
      ∀ a ∈ Q.powersetCard 3, ∀ b ∈ Q.powersetCard 3, ∀ c ∈ Q.powersetCard 3,
        a ≠ b → a ≠ c → b ≠ c →
        color a = color b → color a = color c →
        ∀ d ∈ Q.powersetCard 3, color a = color d) :
    ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1 ∧ (x.1 ∩ x.2).card = 2)).card =
      2 * ((X.powersetCard 4).filter
        (fun Q => ¬ Set.InjOn color (Q.powersetCard 3 : Set (Finset α)))).card +
      2 * ((X.powersetCard 4).filter
        (fun Q => ∀ x ∈ Q.powersetCard 3,
          ((Q.powersetCard 3).filter (fun y => color y = color x)).card = 2)).card +
      10 * ((X.powersetCard 4).filter
        (fun Q => ∀ x ∈ Q.powersetCard 3, ∀ y ∈ Q.powersetCard 3,
          color x = color y)).card := by
  calc
    _ = (_root_.W08PairAggregation.SharedEdgePairs X color).card := by
      apply congrArg Finset.card
      unfold _root_.W08PairAggregation.SharedEdgePairs
      apply filter_transport
      · rfl
      · intro x hx
        rfl
    _ =
        2 * ((X.powersetCard 4).filter
          (fun Q => _root_.W08Multiplicity.Bad (Q.powersetCard 3) color)).card +
        2 * ((X.powersetCard 4).filter
          (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color)).card +
        10 * ((X.powersetCard 4).filter
          (fun Q => _root_.W08Multiplicity.AllEqual (Q.powersetCard 3) color)).card :=
      _root_.W08PairAggregation.global_count_identity X color closed
    _ = _ := by
      apply congrArg₂ Nat.add
      · apply congrArg₂ Nat.add
        · apply congrArg (fun n : ℕ => 2 * n)
          apply congrArg Finset.card
          apply filter_transport
          · rfl
          · intro Q hQ
            rfl
        · apply congrArg (fun n : ℕ => 2 * n)
          apply congrArg Finset.card
          apply filter_transport
          · rfl
          · intro Q hQ
            unfold _root_.W08Multiplicity.TwoTwo
            apply forall_congr'
            intro x
            apply forall_congr'
            intro hx
            apply iff_of_eq
            apply congrArg (fun n : ℕ => n = 2)
            apply congrArg Finset.card
            apply filter_transport
            · rfl
            · intro y hy
              rfl
      · apply congrArg (fun n : ℕ => 10 * n)
        apply congrArg Finset.card
        apply filter_transport
        · rfl
        · intro Q hQ
          rfl

theorem rich_family_explicit {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (X : Finset α) (color : Finset α → κ)
    (closed : ∀ Q ∈ X.powersetCard 4,
      ∀ a ∈ Q.powersetCard 3, ∀ b ∈ Q.powersetCard 3, ∀ c ∈ Q.powersetCard 3,
        a ≠ b → a ≠ c → b ≠ c →
        color a = color b → color a = color c →
        ∀ d ∈ Q.powersetCard 3, color a = color d) :
    (X.powersetCard 4).filter
      (fun Q => 6 ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1 ∧
          (x.1 ∩ x.2).card = 2)).filter (fun x => x.1 ∪ x.2 = Q)).card) =
    (X.powersetCard 4).filter
      (fun Q => ∀ x ∈ Q.powersetCard 3, ∀ y ∈ Q.powersetCard 3,
        color x = color y) := by
  have pairs :
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1 ∧
          (x.1 ∩ x.2).card = 2)) =
      _root_.W08PairAggregation.SharedEdgePairs X color := by
    unfold _root_.W08PairAggregation.SharedEdgePairs
    apply filter_transport
    · rfl
    · intro x hx
      rfl
  calc
    _ = (X.powersetCard 4).filter
        (fun Q => 6 ≤ ((_root_.W08PairAggregation.SharedEdgePairs X color).filter
          (fun x => x.1 ∪ x.2 = Q)).card) := by
      apply filter_transport
      · rfl
      · intro Q hQ
        apply iff_of_eq
        apply congrArg (fun n : ℕ => 6 ≤ n)
        apply congrArg Finset.card
        apply filter_transport
        · exact pairs
        · intro x hx
          rfl
    _ = (X.powersetCard 4).filter
        (fun Q => _root_.W08Multiplicity.AllEqual (Q.powersetCard 3) color) :=
      _root_.W08PairAggregation.rich_foursets_eq_all_equal X color closed
    _ = _ := by
      apply filter_transport
      · rfl
      · intro Q hQ
        rfl

end W08PairAggregationGuards

#print axioms _root_.W08PairAggregation.union_mem_foursets
#print axioms _root_.W08PairAggregation.union_fiber_eq
#print axioms _root_.W08PairAggregation.shared_edge_count_eq_sum
#print axioms _root_.W08PairAggregation.four_face_card
#print axioms _root_.W08PairAggregation.global_count_identity
#print axioms _root_.W08PairAggregation.rich_foursets_eq_all_equal
#print axioms _root_.W08PairAggregationGuards.decomposition_explicit
#print axioms _root_.W08PairAggregationGuards.global_identity_explicit
#print axioms _root_.W08PairAggregationGuards.rich_family_explicit
