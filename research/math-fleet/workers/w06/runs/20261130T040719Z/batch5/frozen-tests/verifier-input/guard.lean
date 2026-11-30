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
  funext x
  have h := congrFun
    (_root_.FleetFrozenTests.restrict_before_unchanged_of_not_lt host u v old choice huv) x
  by_cases hxv : host x < v
  · by_cases hxu : host x = u
    · simpa only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
        if_pos hxv, if_pos hxu] using h
    · simpa only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
        if_pos hxv, if_neg hxu] using h
  · simpa only [FleetFrozenTests.restrictBefore, if_neg hxv] using h

theorem restrict_before_assign_of_lt_guard
    {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (u v : Host)
    (old choice : Token → Option Destination) (huv : u < v) :
    (fun x => if host x < v then (if host x = u then choice x else old x) else none) =
      (fun x => if host x = u then choice x else (if host x < v then old x else none)) := by
  funext x
  have h := congrFun
    (_root_.FleetFrozenTests.restrict_before_assign_of_lt host u v old choice huv) x
  by_cases hxv : host x < v
  · by_cases hxu : host x = u
    · simpa only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
        if_pos hxv, if_pos hxu] using h
    · simpa only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
        if_pos hxv, if_neg hxu] using h
  · by_cases hxu : host x = u
    · simpa only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
        if_neg hxv, if_pos hxu] using h
    · simpa only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
        if_neg hxv, if_neg hxu] using h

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
  have hnew :
      FleetFrozenTests.restrictBefore host v (FleetHostHistory.assignHost host u old choice) =
        (fun x => if host x < v then (if host x = u then choice x else old x) else none) := by
    funext x
    by_cases hxv : host x < v
    · by_cases hxu : host x = u
      · simp only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
          if_pos hxv, if_pos hxu]
      · simp only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
          if_pos hxv, if_neg hxu]
    · simp only [FleetFrozenTests.restrictBefore, if_neg hxv]
  have hold : FleetFrozenTests.restrictBefore host v old =
      (fun x => if host x < v then old x else none) := by
    funext x
    by_cases hxv : host x < v
    · simp only [FleetFrozenTests.restrictBefore, if_pos hxv]
    · simp only [FleetFrozenTests.restrictBefore, if_neg hxv]
  have hused (history : Token → Option Destination) :
      (FleetHostHistory.usedDestinations label history k ∩ R).card =
        ((Finset.univ.filter fun y => ∃ x, label x = k ∧ history x = some y) ∩ R).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro y
    simp only [FleetHostHistory.usedDestinations, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hchosen :
      (FleetHostHistory.chosenDestinations host label u choice k ∩ R).card =
        ((Finset.univ.filter fun y => ∃ x, label x = k ∧
          host x = u ∧ choice x = some y) ∩ R).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro y
    simp only [FleetHostHistory.chosenDestinations, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have h := _root_.FleetFrozenTests.frozen_row_card_increment
    host label u v old choice k R hunassigned hfresh
  rw [hnew, hold] at h
  by_cases huv : u < v
  · simpa only [hused, hchosen, if_pos huv] using h
  · simpa only [hused, hchosen, if_neg huv] using h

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
  have hnew :
      FleetFrozenTests.restrictBefore host v (FleetHostHistory.assignHost host u old choice) =
        (fun x => if host x < v then (if host x = u then choice x else old x) else none) := by
    funext x
    by_cases hxv : host x < v
    · by_cases hxu : host x = u
      · simp only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
          if_pos hxv, if_pos hxu]
      · simp only [FleetFrozenTests.restrictBefore, FleetHostHistory.assignHost,
          if_pos hxv, if_neg hxu]
    · simp only [FleetFrozenTests.restrictBefore, if_neg hxv]
  have hold : FleetFrozenTests.restrictBefore host v old =
      (fun x => if host x < v then old x else none) := by
    funext x
    by_cases hxv : host x < v
    · simp only [FleetFrozenTests.restrictBefore, if_pos hxv]
    · simp only [FleetFrozenTests.restrictBefore, if_neg hxv]
  have husedMem (history : Token → Option Destination) (k : Guest) :
      y ∈ FleetHostHistory.usedDestinations label history k ↔
        y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧ history x = some z) := by
    simp only [FleetHostHistory.usedDestinations, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hchosenMem (k : Guest) :
      y ∈ FleetHostHistory.chosenDestinations host label u choice k ↔
        y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
          host x = u ∧ choice x = some z) := by
    simp only [FleetHostHistory.chosenDestinations, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have husedSum (history : Token → Option Destination) :
      (∑ k ∈ K, weight k *
        (if y ∈ FleetHostHistory.usedDestinations label history k then (1 : ℝ) else 0)) =
        (∑ k ∈ K, weight k *
          (if y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧ history x = some z)
          then (1 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hy : y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧ history x = some z)
    · have hy' := (husedMem history k).mpr hy
      simp only [if_pos hy, if_pos hy']
    · have hy' : y ∉ FleetHostHistory.usedDestinations label history k :=
        fun hmem => hy ((husedMem history k).mp hmem)
      simp only [if_neg hy, if_neg hy']
  have hchosenSum :
      (∑ k ∈ K, weight k *
        (if y ∈ FleetHostHistory.chosenDestinations host label u choice k then (1 : ℝ) else 0)) =
        (∑ k ∈ K, weight k *
          (if y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
            host x = u ∧ choice x = some z) then (1 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hy : y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
        host x = u ∧ choice x = some z)
    · have hy' := (hchosenMem k).mpr hy
      simp only [if_pos hy, if_pos hy']
    · have hy' : y ∉ FleetHostHistory.chosenDestinations host label u choice k :=
        fun hmem => hy ((hchosenMem k).mp hmem)
      simp only [if_neg hy, if_neg hy']
  have h := _root_.FleetFrozenTests.frozen_column_weight_increment
    host label u v old choice K weight y hunassigned hfresh
  rw [hnew, hold] at h
  by_cases huv : u < v
  · simpa only [husedSum, hchosenSum, if_pos huv] using h
  · simpa only [husedSum, hchosenSum, if_neg huv] using h

end FleetFrozenTestsGuard
