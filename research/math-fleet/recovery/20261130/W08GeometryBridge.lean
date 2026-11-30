import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1
import W08FaceClosure
import W08PairAggregation

/-!
# Geometric closure and exact aggregation for the existing radius coloring

UNCOMPILED until an exact-file hosted check and actual axiom reports are recorded.
This complementary bridge proves no catalogue target and makes no new geometric
assumption. It uses the original Erdos827.OnCircleOfRadius and the original
EuclideanGeometry.InGeneralPosition, with no replacement definitions.

Pinned project source: tharunekam/open-math-agents at
9022c04362ddea54f83818720ab39cf3251986c7.
Geometry reduction: Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean,
Git blob e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f.
That one generated module exports both Erdos827Fan.complete_block and
Erdos827Fan.radius_coloring. No R1.H3.R3 module is needed here.

The imported source retains its original credits: @bnb9001, with fixed-chord
geometry and radius coloring by @ivillar (#4882), reusing @Genbox (#1550).
This file supplies the explicit composition with W08FaceClosure and
W08PairAggregation. See W08GeometryBridge-notes.md for the import and audit
boundaries. All statements apply to any finite planar set in general position.
-/

open Finset EuclideanGeometry
open scoped Classical EuclideanGeometry

namespace W08GeometryBridge

/-- The original geometric completion theorem supplies the closure input for
any coloring that realizes the actual circumradius predicate on triples of X. -/
theorem threeClosed_of_radius_realization
    (X Q : Finset ℝ²) (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hQ : Q.card = 4) (hQX : Q ⊆ X)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    _root_.W08Multiplicity.ThreeClosed (Q.powersetCard 3) color := by
  classical
  apply _root_.W08FaceClosure.threeClosed_of_realized_completion
    X Q color _root_.Erdos827.OnCircleOfRadius hQ hQX realizes
  intro a b c d m ab ac ad bc bd cd r hABC hABD hACD
  exact _root_.Erdos827Fan.complete_block gp m ab ac ad bc bd cd hABC hABD hACD

/-- The existing radius coloring simultaneously has its exact realization
equivalence, its fixed-edge cap, and closure on every four-set inside X. -/
theorem radius_coloring_threeClosed (X : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²)) :
    ∃ color : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r,
        color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) ∧
      (∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => color (insert z B) = r)).card ≤ 2) ∧
      (∀ Q ∈ X.powersetCard 4,
        _root_.W08Multiplicity.ThreeClosed (Q.powersetCard 3) color) := by
  classical
  obtain ⟨color, realizes, edges⟩ := _root_.Erdos827Fan.radius_coloring X gp
  refine ⟨color, realizes, edges, ?_⟩
  intro Q hQ
  obtain ⟨hQX, hQ4⟩ := Finset.mem_powersetCard.mp hQ
  exact _root_.W08GeometryBridge.threeClosed_of_radius_realization
    X Q color gp hQ4 hQX realizes

/-- Genuine geometric instantiation of the global pair identity and rich
four-set equality. Every conjunct concerns the same existing radius coloring.
No separate closure or counting hypothesis is assumed. -/
theorem radius_coloring_count_identity (X : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²)) :
    ∃ color : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r,
        color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) ∧
      (∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => color (insert z B) = r)).card ≤ 2) ∧
      (∀ Q ∈ X.powersetCard 4,
        _root_.W08Multiplicity.ThreeClosed (Q.powersetCard 3) color) ∧
      ((_root_.W08PairAggregation.SharedEdgePairs X color).card =
        2 * ((X.powersetCard 4).filter
          (fun Q => _root_.W08Multiplicity.Bad (Q.powersetCard 3) color)).card +
        2 * ((X.powersetCard 4).filter
          (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color)).card +
        10 * ((X.powersetCard 4).filter
          (fun Q => _root_.W08Multiplicity.AllEqual (Q.powersetCard 3) color)).card) ∧
      ((X.powersetCard 4).filter
          (fun Q => 6 ≤ ((_root_.W08PairAggregation.SharedEdgePairs X color).filter
            (fun x => x.1 ∪ x.2 = Q)).card) =
        (X.powersetCard 4).filter
          (fun Q => _root_.W08Multiplicity.AllEqual (Q.powersetCard 3) color)) := by
  classical
  obtain ⟨color, realizes, edges, closed⟩ :=
    _root_.W08GeometryBridge.radius_coloring_threeClosed X gp
  exact ⟨color, realizes, edges, closed,
    _root_.W08PairAggregation.global_count_identity X color closed,
    _root_.W08PairAggregation.rich_foursets_eq_all_equal X color closed⟩

end W08GeometryBridge

/-!
Independently expanded guards. The local closure and all counting predicates
are written out; the geometric predicates retain their original rooted names.
No target theorem's type or candidate theorem's type is used as a specification.
-/
namespace W08GeometryBridgeGuards

/-- Transport the exact filters while retaining both decision procedures as
ordinary arguments, as in the checked PairAggregation guard repair. -/
private theorem filter_transport {β : Type*} (s t : Finset β)
    (p q : β → Prop) (dp : DecidablePred p) (dq : DecidablePred q)
    (sets : s = t) (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter β p dp s = @Finset.filter β q dq t := by
  subst t
  exact @_root_.Finset.filter_congr β p q dp dq s h

theorem realization_closure_explicit
    (X Q : Finset ℝ²) (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hQ : Q.card = 4) (hQX : Q ⊆ X)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    ∀ A ∈ Q.powersetCard 3, ∀ B ∈ Q.powersetCard 3, ∀ C ∈ Q.powersetCard 3,
      A ≠ B → A ≠ C → B ≠ C → color A = color B → color A = color C →
      ∀ D ∈ Q.powersetCard 3, color A = color D := by
  classical
  simpa only [_root_.W08Multiplicity.ThreeClosed] using
    (_root_.W08GeometryBridge.threeClosed_of_radius_realization
      X Q color gp hQ hQX realizes)

theorem coloring_closure_explicit (X : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²)) :
    ∃ color : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r,
        color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) ∧
      (∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => color (insert z B) = r)).card ≤ 2) ∧
      (∀ Q ∈ X.powersetCard 4,
        ∀ A ∈ Q.powersetCard 3, ∀ B ∈ Q.powersetCard 3, ∀ C ∈ Q.powersetCard 3,
          A ≠ B → A ≠ C → B ≠ C → color A = color B → color A = color C →
          ∀ D ∈ Q.powersetCard 3, color A = color D) := by
  classical
  simpa only [_root_.W08Multiplicity.ThreeClosed] using
    (_root_.W08GeometryBridge.radius_coloring_threeClosed X gp)

theorem geometry_aggregation_explicit (X : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²)) :
    ∃ color : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r,
        color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) ∧
      (∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => color (insert z B) = r)).card ≤ 2) ∧
      (∀ Q ∈ X.powersetCard 4,
        ∀ A ∈ Q.powersetCard 3, ∀ B ∈ Q.powersetCard 3, ∀ C ∈ Q.powersetCard 3,
          A ≠ B → A ≠ C → B ≠ C → color A = color B → color A = color C →
          ∀ D ∈ Q.powersetCard 3, color A = color D) ∧
      (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1 ∧
          (x.1 ∩ x.2).card = 2)).card =
        2 * ((X.powersetCard 4).filter
          (fun Q => ¬ _root_.Set.InjOn color (Q.powersetCard 3 : Set (Finset ℝ²)))).card +
        2 * ((X.powersetCard 4).filter
          (fun Q => ∀ A ∈ Q.powersetCard 3,
            ((Q.powersetCard 3).filter (fun B => color B = color A)).card = 2)).card +
        10 * ((X.powersetCard 4).filter
          (fun Q => ∀ A ∈ Q.powersetCard 3, ∀ B ∈ Q.powersetCard 3,
            color A = color B)).card) ∧
      ((X.powersetCard 4).filter
          (fun Q => 6 ≤ (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
            (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1 ∧
              (x.1 ∩ x.2).card = 2)).filter (fun x => x.1 ∪ x.2 = Q)).card) =
        (X.powersetCard 4).filter
          (fun Q => ∀ A ∈ Q.powersetCard 3, ∀ B ∈ Q.powersetCard 3,
            color A = color B)) := by
  obtain ⟨color, realizes, edges, closed, count, rich⟩ :=
    _root_.W08GeometryBridge.radius_coloring_count_identity X gp
  have pairs : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1 ∧ (x.1 ∩ x.2).card = 2)) =
      _root_.W08PairAggregation.SharedEdgePairs X color := by
    unfold _root_.W08PairAggregation.SharedEdgePairs
    apply filter_transport
    · rfl
    · intro x hx
      rfl
  refine ⟨color, realizes, edges, ?_, ?_, ?_⟩
  · simpa only [_root_.W08Multiplicity.ThreeClosed] using closed
  · calc
      _ = (_root_.W08PairAggregation.SharedEdgePairs X color).card :=
        congrArg Finset.card pairs
      _ =
          2 * ((X.powersetCard 4).filter
            (fun Q => _root_.W08Multiplicity.Bad (Q.powersetCard 3) color)).card +
          2 * ((X.powersetCard 4).filter
            (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color)).card +
          10 * ((X.powersetCard 4).filter
            (fun Q => _root_.W08Multiplicity.AllEqual (Q.powersetCard 3) color)).card := count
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
              intro A
              apply forall_congr'
              intro hA
              apply iff_of_eq
              apply congrArg (fun n : ℕ => n = 2)
              apply congrArg Finset.card
              apply filter_transport
              · rfl
              · intro B hB
                rfl
        · apply congrArg (fun n : ℕ => 10 * n)
          apply congrArg Finset.card
          apply filter_transport
          · rfl
          · intro Q hQ
            rfl
  · calc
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
          (fun Q => _root_.W08Multiplicity.AllEqual (Q.powersetCard 3) color) := rich
      _ = _ := by
        apply filter_transport
        · rfl
        · intro Q hQ
          rfl

end W08GeometryBridgeGuards

#print axioms _root_.Erdos827Fan.complete_block
#print axioms _root_.Erdos827Fan.radius_coloring
#print axioms _root_.W08GeometryBridge.threeClosed_of_radius_realization
#print axioms _root_.W08GeometryBridge.radius_coloring_threeClosed
#print axioms _root_.W08GeometryBridge.radius_coloring_count_identity
#print axioms _root_.W08GeometryBridgeGuards.realization_closure_explicit
#print axioms _root_.W08GeometryBridgeGuards.coloring_closure_explicit
#print axioms _root_.W08GeometryBridgeGuards.geometry_aggregation_explicit
