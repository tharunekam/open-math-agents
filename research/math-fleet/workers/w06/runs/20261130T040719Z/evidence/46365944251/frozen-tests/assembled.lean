import Mathlib

/-!
Concrete host-by-host history updates for the H2 matching application.
This candidate is uncompiled. The choice is a partial destination function;
only entries at the current host are installed. Public guards expand the
history and used-destination definitions. No successful schedule is assumed.
-/

noncomputable section
open scoped Classical

namespace FleetHostHistory

def assignHost {Token Host Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (u : Host)
    (old choice : Token → Option Destination) (x : Token) : Option Destination :=
  if host x = u then choice x else old x

def usedDestinations {Token Guest Destination : Type*} [Fintype Destination]
    (label : Token → Guest) (history : Token → Option Destination) (k : Guest) :
    Finset Destination := by
  classical
  exact Finset.univ.filter fun y => ∃ x, label x = k ∧ history x = some y

def chosenDestinations {Token Host Guest Destination : Type*} [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (choice : Token → Option Destination) (k : Guest) : Finset Destination := by
  classical
  exact Finset.univ.filter fun y =>
    ∃ x, label x = k ∧ host x = u ∧ choice x = some y

theorem assigned_domain_after_step {Token Host Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (u : Host) (done : Host → Prop)
    (old choice : Token → Option Destination)
    (hold : ∀ x, (∃ y, old x = some y) ↔ done (host x))
    (hchoice : ∀ x, host x = u → ∃ y, choice x = some y) :
    ∀ x, (∃ y, assignHost host u old choice x = some y) ↔
      done (host x) ∨ host x = u := by
  intro x
  by_cases hx : host x = u
  · simp only [assignHost, if_pos hx]
    exact ⟨fun _ => Or.inr hx, fun _ => hchoice x hx⟩
  · simp only [assignHost, if_neg hx]
    constructor
    · intro h
      exact Or.inl ((hold x).mp h)
    · intro h
      rcases h with hdone | heq
      · exact (hold x).mpr hdone
      · exact (hx heq).elim

theorem legality_and_injectivity_after_step
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (label : Token → Guest)
    (admissible : Token → Destination → Prop) (u : Host)
    (old choice : Token → Option Destination)
    (hold_legal : ∀ x y, old x = some y → admissible x y)
    (hold_guest : ∀ x x' y, label x = label x' →
      old x = some y → old x' = some y → x = x')
    (hold_host : ∀ x x' y, host x = host x' →
      old x = some y → old x' = some y → x = x')
    (hchoice_legal : ∀ x y, host x = u → choice x = some y → admissible x y)
    (hchoice_inj : ∀ x x' y, host x = u → host x' = u →
      choice x = some y → choice x' = some y → x = x')
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    (∀ x y, assignHost host u old choice x = some y → admissible x y) ∧
    (∀ x x' y, label x = label x' →
      assignHost host u old choice x = some y →
      assignHost host u old choice x' = some y → x = x') ∧
    (∀ x x' y, host x = host x' →
      assignHost host u old choice x = some y →
      assignHost host u old choice x' = some y → x = x') := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : host x = u
    · exact hchoice_legal x y hx (by simpa only [assignHost, if_pos hx] using hxy)
    · exact hold_legal x y (by simpa only [assignHost, if_neg hx] using hxy)
  · intro x x' y hlabel hxy hx'y
    by_cases hx : host x = u
    · by_cases hx' : host x' = u
      · exact hchoice_inj x x' y hx hx'
          (by simpa only [assignHost, if_pos hx] using hxy)
          (by simpa only [assignHost, if_pos hx'] using hx'y)
      · exact (hfresh x x' y hx hlabel
          (by simpa only [assignHost, if_pos hx] using hxy)
          (by simpa only [assignHost, if_neg hx'] using hx'y)).elim
    · by_cases hx' : host x' = u
      · exact (hfresh x' x y hx' hlabel.symm
          (by simpa only [assignHost, if_pos hx'] using hx'y)
          (by simpa only [assignHost, if_neg hx] using hxy)).elim
      · exact hold_guest x x' y hlabel
          (by simpa only [assignHost, if_neg hx] using hxy)
          (by simpa only [assignHost, if_neg hx'] using hx'y)
  · intro x x' y hhost hxy hx'y
    by_cases hx : host x = u
    · have hx' : host x' = u := hhost.symm.trans hx
      exact hchoice_inj x x' y hx hx'
        (by simpa only [assignHost, if_pos hx] using hxy)
        (by simpa only [assignHost, if_pos hx'] using hx'y)
    · have hx' : host x' ≠ u := fun h => hx (hhost.trans h)
      exact hold_host x x' y hhost
        (by simpa only [assignHost, if_neg hx] using hxy)
        (by simpa only [assignHost, if_neg hx'] using hx'y)

theorem used_destinations_after_step
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest)
    (hunassigned : ∀ x, host x = u → old x = none) :
    usedDestinations label (assignHost host u old choice) k =
      usedDestinations label old k ∪ chosenDestinations host label u choice k := by
  classical
  ext y
  simp only [usedDestinations, chosenDestinations, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨x, hxk, hxy⟩
    by_cases hx : host x = u
    · exact Or.inr ⟨x, hxk, hx, by simpa only [assignHost, if_pos hx] using hxy⟩
    · exact Or.inl ⟨x, hxk, by simpa only [assignHost, if_neg hx] using hxy⟩
  · rintro (⟨x, hxk, hxy⟩ | ⟨x, hxk, hx, hxy⟩)
    · have hx : host x ≠ u := by
        intro h
        rw [hunassigned x h] at hxy
        cases hxy
      exact ⟨x, hxk, by simpa only [assignHost, if_neg hx] using hxy⟩
    · exact ⟨x, hxk, by simpa only [assignHost, if_pos hx] using hxy⟩

theorem used_and_chosen_disjoint
    {Token Host Guest Destination : Type*} [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    Disjoint (usedDestinations label old k) (chosenDestinations host label u choice k) := by
  classical
  apply Finset.disjoint_left.mpr
  intro y hyold hychoice
  obtain ⟨x', hx'k, hx'y⟩ := (Finset.mem_filter.mp hyold).2
  obtain ⟨x, hxk, hx, hxy⟩ := (Finset.mem_filter.mp hychoice).2
  exact hfresh x x' y hx (hxk.trans hx'k.symm) hxy hx'y

theorem restricted_card_increment
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest) (R : Finset Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ((usedDestinations label (assignHost host u old choice) k) ∩ R).card =
      ((usedDestinations label old k) ∩ R).card +
      ((chosenDestinations host label u choice k) ∩ R).card := by
  classical
  rw [used_destinations_after_step host label u old choice k hunassigned,
    Finset.union_inter_distrib_right]
  apply Finset.card_union_of_disjoint
  exact (used_and_chosen_disjoint host label u old choice k hfresh).mono
    Finset.inter_subset_left Finset.inter_subset_left

end FleetHostHistory

/-!
Frozen-test semantics for concrete host-by-host partial histories.

This is a separate append to the frozen HostHistory candidate. A test at host
v sees exactly the assignments at hosts strictly below v. Updating host u
therefore changes this test only when u < v. The identities below do not
assume that a full schedule exists. The weighted identity permits arbitrary
real weights, including eligibility masks, and counts distinct destinations.

This candidate has not been compiled.
-/

namespace FleetFrozenTests

open FleetHostHistory
open scoped BigOperators

def restrictBefore {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (v : Host)
    (history : Token → Option Destination) (x : Token) : Option Destination :=
  if host x < v then history x else none

theorem restrict_before_unchanged_of_not_lt
    {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (u v : Host)
    (old choice : Token → Option Destination) (huv : ¬ u < v) :
    restrictBefore host v (assignHost host u old choice) =
      restrictBefore host v old := by
  funext x
  by_cases hxv : host x < v
  · have hxu : host x ≠ u := by
      intro hxu
      apply huv
      simpa only [hxu] using hxv
    simp only [restrictBefore, if_pos hxv, assignHost, if_neg hxu]
  · simp only [restrictBefore, if_neg hxv]

theorem restrict_before_assign_of_lt
    {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (u v : Host)
    (old choice : Token → Option Destination) (huv : u < v) :
    restrictBefore host v (assignHost host u old choice) =
      assignHost host u (restrictBefore host v old) choice := by
  funext x
  by_cases hxu : host x = u
  · have hxv : host x < v := by simpa only [hxu] using huv
    simp only [restrictBefore, assignHost, if_pos hxu, if_pos hxv]
  · simp only [restrictBefore, assignHost, if_neg hxu]

private theorem restrict_before_eq_some_iff
    {Token Host Destination : Type*} [LinearOrder Host]
    (host : Token → Host) (v : Host) (history : Token → Option Destination)
    (x : Token) (y : Destination) :
    restrictBefore host v history x = some y ↔
      host x < v ∧ history x = some y := by
  by_cases hxv : host x < v <;> simp [restrictBefore, hxv]

theorem frozen_row_card_increment
    {Token Host Guest Destination : Type*} [LinearOrder Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u v : Host)
    (old choice : Token → Option Destination) (k : Guest) (R : Finset Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    (usedDestinations label
      (restrictBefore host v (assignHost host u old choice)) k ∩ R).card =
      (usedDestinations label (restrictBefore host v old) k ∩ R).card +
      (if u < v then (chosenDestinations host label u choice k ∩ R).card else 0) := by
  classical
  by_cases huv : u < v
  · rw [restrict_before_assign_of_lt host u v old choice huv, if_pos huv]
    apply restricted_card_increment host label u
      (restrictBefore host v old) choice k R
    · intro x hx
      simp only [restrictBefore, hunassigned x hx, ite_self]
    · intro x x' y hx hlabel hchoice hold
      exact hfresh x x' y hx hlabel hchoice
        ((restrict_before_eq_some_iff host v old x' y).mp hold).2
  · rw [restrict_before_unchanged_of_not_lt host u v old choice huv,
      if_neg huv, Nat.add_zero]

theorem frozen_column_weight_increment
    {Token Host Guest Destination : Type*} [LinearOrder Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u v : Host)
    (old choice : Token → Option Destination) (K : Finset Guest)
    (weight : Guest → ℝ) (y : Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' z, host x = u → label x = label x' →
      choice x = some z → old x' = some z → False) :
    (∑ k ∈ K, weight k *
      (if y ∈ usedDestinations label
        (restrictBefore host v (assignHost host u old choice)) k then (1 : ℝ) else 0)) =
      (∑ k ∈ K, weight k *
        (if y ∈ usedDestinations label (restrictBefore host v old) k then (1 : ℝ) else 0)) +
      (if u < v then
        ∑ k ∈ K, weight k *
          (if y ∈ chosenDestinations host label u choice k then (1 : ℝ) else 0)
      else 0) := by
  classical
  by_cases huv : u < v
  · have hunassigned' : ∀ x, host x = u → restrictBefore host v old x = none := by
      intro x hx
      simp only [restrictBefore, hunassigned x hx, ite_self]
    have hfresh' : ∀ x x' z, host x = u → label x = label x' →
        choice x = some z → restrictBefore host v old x' = some z → False := by
      intro x x' z hx hlabel hchoice hold
      exact hfresh x x' z hx hlabel hchoice
        ((restrict_before_eq_some_iff host v old x' z).mp hold).2
    rw [restrict_before_assign_of_lt host u v old choice huv,
      if_pos huv, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [used_destinations_after_step host label u
      (restrictBefore host v old) choice k hunassigned']
    have hdisjoint := used_and_chosen_disjoint host label u
      (restrictBefore host v old) choice k hfresh'
    by_cases hyold : y ∈ usedDestinations label (restrictBefore host v old) k
    · have hynew : y ∉ chosenDestinations host label u choice k := by
        intro hynew
        exact (Finset.disjoint_left.mp hdisjoint) hyold hynew
      simp [hyold, hynew]
    · by_cases hynew : y ∈ chosenDestinations host label u choice k
      · simp [hyold, hynew]
      · simp [hyold, hynew]
  · rw [restrict_before_unchanged_of_not_lt host u v old choice huv,
      if_neg huv, add_zero]

end FleetFrozenTests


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


#print axioms _root_.FleetFrozenTests.restrict_before_unchanged_of_not_lt
#print axioms _root_.FleetFrozenTestsGuard.restrict_before_unchanged_of_not_lt_guard
#print axioms _root_.FleetFrozenTests.restrict_before_assign_of_lt
#print axioms _root_.FleetFrozenTestsGuard.restrict_before_assign_of_lt_guard
#print axioms _root_.FleetFrozenTests.frozen_row_card_increment
#print axioms _root_.FleetFrozenTestsGuard.frozen_row_card_increment_guard
#print axioms _root_.FleetFrozenTests.frozen_column_weight_increment
#print axioms _root_.FleetFrozenTestsGuard.frozen_column_weight_increment_guard
