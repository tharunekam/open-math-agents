/-! UNCOMPILED literal guards for source-specific allowed-incidence counts. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetAllowedIncidenceGuard

theorem row_card_eq_intersection_guard {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A : K → Finset V) (x : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x)).card = (D ∩ A (label x)).card := by
  exact _root_.FleetAllowedIncidence.row_card_eq_intersection label D A x

theorem codegree_card_eq_intersection_guard {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A : K → Finset V) (x x' : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x) ∧ y.val ∈ A (label x')).card =
        (D ∩ A (label x) ∩ A (label x')).card := by
  exact _root_.FleetAllowedIncidence.codegree_card_eq_intersection label D A x x'

theorem column_card_eq_sum_label_fibers_guard {X K V : Type*}
    [Fintype X] [Fintype K]
    (label : X → K) (D : Finset V) (A : K → Finset V)
    (y : {y : V // y ∈ D}) :
    (((Finset.univ : Finset X).filter fun x => y.val ∈ A (label x)).card : ℝ) =
      ∑ k, if y.val ∈ A k then
        (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
  exact _root_.FleetAllowedIncidence.column_card_eq_sum_label_fibers label D A y

theorem lost_row_card_eq_intersection_guard {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A used : K → Finset V) (x : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x) ∧
        ¬ (y.val ∈ A (label x) ∧ y.val ∉ used (label x))).card =
      (D ∩ A (label x) ∩ used (label x)).card := by
  exact _root_.FleetAllowedIncidence.lost_row_card_eq_intersection label D A used x

theorem lost_column_card_eq_sum_label_fibers_guard {X K V : Type*}
    [Fintype X] [Fintype K]
    (label : X → K) (D : Finset V) (A used : K → Finset V)
    (y : {y : V // y ∈ D}) :
    (((Finset.univ : Finset X).filter
      fun x => y.val ∈ A (label x) ∧
        ¬ (y.val ∈ A (label x) ∧ y.val ∉ used (label x))).card : ℝ) =
      ∑ k, if y.val ∈ A k ∧ y.val ∈ used k then
        (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
  exact _root_.FleetAllowedIncidence.lost_column_card_eq_sum_label_fibers label D A used y

theorem h2_host_fiber_counts_and_positive_guard (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n) :
    (∀ (u : Fin n) (k : Set.Icc 2 n),
      ((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter fun t => t.val.1 = k).card =
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}) ∧
    (∀ (u : Fin n)
      (t : {token : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
        host token.1 token.2 = u}),
      0 < Nat.card
        {x : {v : Fin t.val.1 // v ∉ C t.val.1} // host t.val.1 x = u}) := by
  exact _root_.FleetAllowedIncidence.h2_host_fiber_counts_and_positive n C host

end FleetAllowedIncidenceGuard

end

#print axioms FleetAllowedIncidence.row_card_eq_intersection
#print axioms FleetAllowedIncidenceGuard.row_card_eq_intersection_guard

#print axioms FleetAllowedIncidence.codegree_card_eq_intersection
#print axioms FleetAllowedIncidenceGuard.codegree_card_eq_intersection_guard

#print axioms FleetAllowedIncidence.column_card_eq_sum_label_fibers
#print axioms FleetAllowedIncidenceGuard.column_card_eq_sum_label_fibers_guard

#print axioms FleetAllowedIncidence.lost_row_card_eq_intersection
#print axioms FleetAllowedIncidenceGuard.lost_row_card_eq_intersection_guard

#print axioms FleetAllowedIncidence.lost_column_card_eq_sum_label_fibers
#print axioms FleetAllowedIncidenceGuard.lost_column_card_eq_sum_label_fibers_guard

#print axioms FleetAllowedIncidence.h2_host_fiber_counts_and_positive
#print axioms FleetAllowedIncidenceGuard.h2_host_fiber_counts_and_positive_guard
