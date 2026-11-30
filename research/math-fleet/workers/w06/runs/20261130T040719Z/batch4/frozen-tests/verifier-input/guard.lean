/-! Literal guards for four uncompiled frozen-test history statements. -/

noncomputable section
open scoped Classical BigOperators

namespace FleetFrozenTestsGuard

theorem restrict_before_unchanged_of_not_lt_guard
    {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (u v : Host)
    (old choice : Token → Option Destination) (huv : ¬ u < v) :
    (fun x => if host x < v then (if host x = u then choice x else old x) else none) =
      (fun x => if host x < v then old x else none) := by
  simpa only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost] using
    (_root_.FleetFrozenTests.restrict_before_unchanged_of_not_lt host u v old choice huv)

theorem restrict_before_assign_of_lt_guard
    {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (u v : Host)
    (old choice : Token → Option Destination) (huv : u < v) :
    (fun x => if host x < v then (if host x = u then choice x else old x) else none) =
      (fun x => if host x = u then choice x else (if host x < v then old x else none)) := by
  simpa only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost] using
    (_root_.FleetFrozenTests.restrict_before_assign_of_lt host u v old choice huv)

theorem frozen_row_card_increment_guard
    {Token Host Guest Destination : Type*} [LinearOrder Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u v : Host)
    (old choice : Token → Option Destination) (k : Guest) (R : Finset Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ((Finset.univ.filter fun y => ∃ x, label x = k ∧
      (if host x < v then (if host x = u then choice x else old x) else none) = some y)
        ∩ R).card =
      ((Finset.univ.filter fun y => ∃ x, label x = k ∧
        (if host x < v then old x else none) = some y) ∩ R).card +
      (if u < v then
        ((Finset.univ.filter fun y => ∃ x, label x = k ∧
          host x = u ∧ choice x = some y) ∩ R).card
      else 0) := by
  simpa only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
    FleetHostHistory.usedDestinations, FleetHostHistory.chosenDestinations] using
    (_root_.FleetFrozenTests.frozen_row_card_increment
      host label u v old choice k R hunassigned hfresh)

theorem frozen_column_weight_increment_guard
    {Token Host Guest Destination : Type*} [LinearOrder Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u v : Host)
    (old choice : Token → Option Destination) (K : Finset Guest)
    (weight : Guest → ℝ) (y : Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' z, host x = u → label x = label x' →
      choice x = some z → old x' = some z → False) :
    (∑ k ∈ K, weight k *
      (if y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
        (if host x < v then (if host x = u then choice x else old x) else none) = some z)
      then (1 : ℝ) else 0)) =
      (∑ k ∈ K, weight k *
        (if y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
          (if host x < v then old x else none) = some z)
        then (1 : ℝ) else 0)) +
      (if u < v then
        ∑ k ∈ K, weight k *
          (if y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
            host x = u ∧ choice x = some z)
          then (1 : ℝ) else 0)
      else 0) := by
  simpa only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
    FleetHostHistory.usedDestinations, FleetHostHistory.chosenDestinations] using
    (_root_.FleetFrozenTests.frozen_column_weight_increment
      host label u v old choice K weight y hunassigned hfresh)

end FleetFrozenTestsGuard
