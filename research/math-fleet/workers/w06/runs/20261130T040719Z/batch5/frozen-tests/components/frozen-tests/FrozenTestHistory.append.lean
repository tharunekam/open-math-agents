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
