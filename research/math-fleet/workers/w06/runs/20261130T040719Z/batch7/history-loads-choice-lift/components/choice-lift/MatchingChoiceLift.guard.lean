/-! UNCOMPILED literal original-statement guards. The eq_some and chosen-membership
equivalences pin the full operational meaning of liftChoice and chosenDestinations.
Only theorem names and qualification of liftChoice differ from source heads. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetMatchingLiftGuard

theorem liftChoice_eq_some_iff_guard {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (t : Token) (y : Destination) :
    _root_.FleetMatchingLift.liftChoice host u D f t = some y ↔
      ∃ h : host t = u, (f ⟨t, h⟩).val = y :=
  _root_.FleetMatchingLift.liftChoice_eq_some_iff host u D f t y

theorem liftChoice_injective_guard {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination) :
    Function.Injective (_root_.FleetMatchingLift.liftChoice host u D) :=
  _root_.FleetMatchingLift.liftChoice_injective host u D

theorem liftChoice_structure_guard {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D}) :
    (∀ t, (∃ y, _root_.FleetMatchingLift.liftChoice host u D f t = some y) ↔ host t = u) ∧
    (∀ t, host t ≠ u → _root_.FleetMatchingLift.liftChoice host u D f t = none) ∧
    (∀ t y, _root_.FleetMatchingLift.liftChoice host u D f t = some y → y ∈ D) ∧
    (∀ t t' y, _root_.FleetMatchingLift.liftChoice host u D f t = some y →
      _root_.FleetMatchingLift.liftChoice host u D f t' = some y → t = t') :=
  _root_.FleetMatchingLift.liftChoice_structure host u D f

theorem liftChoice_allowed_fresh_guard {Token Host Guest Destination : Type*}
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination) (A used : Guest → Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (hlegal : ∀ x, (f x).val ∈ A (label x.val) ∧
      (f x).val ∉ used (label x.val)) :
    ∀ t y, _root_.FleetMatchingLift.liftChoice host u D f t = some y →
      y ∈ A (label t) ∧ y ∉ used (label t) :=
  _root_.FleetMatchingLift.liftChoice_allowed_fresh host label u D A used f hlegal

theorem lift_pool_card_sum_guard {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (P : Finset ({t : Token // host t = u} ≃ {y : Destination // y ∈ D})) :
    (P.image (_root_.FleetMatchingLift.liftChoice host u D)).card = P.card ∧
    ((P.image (_root_.FleetMatchingLift.liftChoice host u D)).Nonempty ↔ P.Nonempty) ∧
    ∀ test : (Token → Option Destination) → ℝ,
      (∑ choice ∈ P.image (_root_.FleetMatchingLift.liftChoice host u D), test choice) =
        ∑ f ∈ P, test (_root_.FleetMatchingLift.liftChoice host u D f) :=
  _root_.FleetMatchingLift.lift_pool_card_sum host u D P

theorem mem_chosen_destinations_iff_guard
    {Token Host Guest Destination : Type*} [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (k : Guest) (y : Destination) :
    y ∈ FleetHostHistory.chosenDestinations host label u (_root_.FleetMatchingLift.liftChoice host u D f) k ↔
      ∃ x : {t : Token // host t = u}, label x.val = k ∧ (f x).val = y :=
  _root_.FleetMatchingLift.mem_chosen_destinations_iff host label u D f k y

theorem chosen_intersection_card_eq_local_count_guard
    {Token Host Guest Destination : Type*} [Fintype Token] [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (k : Guest) (R : Finset Destination) :
    ((FleetHostHistory.chosenDestinations host label u (_root_.FleetMatchingLift.liftChoice host u D f) k) ∩ R).card =
      ((Finset.univ : Finset {t : Token // host t = u}).filter
        fun x => label x.val = k ∧ (f x).val ∈ R).card :=
  _root_.FleetMatchingLift.chosen_intersection_card_eq_local_count host label u D f k R

theorem weighted_chosen_indicator_eq_local_sum_guard
    {Token Host Guest Destination : Type*}
    [Fintype Token] [Fintype Guest] [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (y : Destination) (weight : Guest → ℝ)
    (eligible : Guest → Prop) [DecidablePred eligible]
    (hlegal : ∀ x, (f x).val = y → eligible (label x.val)) :
    (∑ k, if eligible k ∧
      y ∈ FleetHostHistory.chosenDestinations host label u (_root_.FleetMatchingLift.liftChoice host u D f) k
      then weight k else 0) =
    ∑ x : {t : Token // host t = u}, if (f x).val = y then weight (label x.val) else 0 :=
  _root_.FleetMatchingLift.weighted_chosen_indicator_eq_local_sum host label u D f y weight eligible hlegal

theorem h2_lift_pool_operations_guard (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A used : Set.Icc 2 n → Finset (Fin n))
    (u : Fin n)
    (P : Finset
      ({t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u} ≃
        {y : Fin n // y ∈ D u}))
    (hlegal : ∀ f ∈ P, ∀ x,
      (f x).val ∈ A x.val.1 ∧ (f x).val ∉ used x.val.1) :
    (P.image (_root_.FleetMatchingLift.liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u))).card = P.card ∧
    ((P.image (_root_.FleetMatchingLift.liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u))).Nonempty ↔ P.Nonempty) ∧
    (∀ choice ∈ P.image (_root_.FleetMatchingLift.liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u)),
      (∀ t, (∃ y, choice t = some y) ↔ host t.1 t.2 = u) ∧
      (∀ t, host t.1 t.2 ≠ u → choice t = none) ∧
      (∀ t y, choice t = some y → y ∈ D u ∧ y ∈ A t.1 ∧ y ∉ used t.1) ∧
      (∀ t t' y, choice t = some y → choice t' = some y → t = t')) ∧
    ∀ test : ((Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Option (Fin n)) → ℝ,
      (∑ choice ∈ P.image (_root_.FleetMatchingLift.liftChoice
        (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
        u (D u)), test choice) =
      ∑ f ∈ P, test (_root_.FleetMatchingLift.liftChoice
        (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
        u (D u) f) :=
  _root_.FleetMatchingLift.h2_lift_pool_operations n C host D A used u P hlegal

end FleetMatchingLiftGuard

#print axioms FleetMatchingLift.liftChoice_eq_some_iff
#print axioms FleetMatchingLiftGuard.liftChoice_eq_some_iff_guard
#print axioms FleetMatchingLift.liftChoice_injective
#print axioms FleetMatchingLiftGuard.liftChoice_injective_guard
#print axioms FleetMatchingLift.liftChoice_structure
#print axioms FleetMatchingLiftGuard.liftChoice_structure_guard
#print axioms FleetMatchingLift.liftChoice_allowed_fresh
#print axioms FleetMatchingLiftGuard.liftChoice_allowed_fresh_guard
#print axioms FleetMatchingLift.lift_pool_card_sum
#print axioms FleetMatchingLiftGuard.lift_pool_card_sum_guard
#print axioms FleetMatchingLift.mem_chosen_destinations_iff
#print axioms FleetMatchingLiftGuard.mem_chosen_destinations_iff_guard
#print axioms FleetMatchingLift.chosen_intersection_card_eq_local_count
#print axioms FleetMatchingLiftGuard.chosen_intersection_card_eq_local_count_guard
#print axioms FleetMatchingLift.weighted_chosen_indicator_eq_local_sum
#print axioms FleetMatchingLiftGuard.weighted_chosen_indicator_eq_local_sum_guard
#print axioms FleetMatchingLift.h2_lift_pool_operations
#print axioms FleetMatchingLiftGuard.h2_lift_pool_operations_guard

end
