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


/-!
Concrete H2 frozen-history accounting. These are uncompiled proof attempts.
The public statements use the literal finite sets and optional assignments.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2HistoryLoads

private theorem frozen_used_literal {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (v : Fin n) (old : Token → Option (Fin n)) (k : Set.Icc 2 n) :
    FleetHostHistory.usedDestinations label (FleetFrozenTests.restrictBefore host v old) k =
      (Finset.univ.filter fun y => ∃ x, label x = k ∧
        (if host x < v then old x else none) = some y) := by
  apply Finset.ext
  intro y
  simp only [FleetHostHistory.usedDestinations, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    by_cases hv : host x < v <;>
      simpa only [FleetFrozenTests.restrictBefore, hv, if_true, if_false] using hxy
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    by_cases hv : host x < v <;>
      simpa only [FleetFrozenTests.restrictBefore, hv, if_true, if_false] using hxy

private theorem chosen_literal {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (k : Set.Icc 2 n) :
    FleetHostHistory.chosenDestinations host label u choice k =
      (Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y) := by
  apply Finset.ext
  intro y
  simp only [FleetHostHistory.chosenDestinations, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem assign_literal {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (u : Fin n) (old choice : Token → Option (Fin n)) :
    FleetHostHistory.assignHost host u old choice =
      (fun x => if host x = u then choice x else old x) := by
  funext x
  by_cases hx : host x = u <;>
    simp only [FleetHostHistory.assignHost, hx, if_true, if_false]

private theorem rotate_intersection {n : ℕ} (R S U : Finset (Fin n)) :
    U ∩ (R ∩ S) = R ∩ S ∩ U := by
  ext y
  simp only [Finset.mem_inter]
  tauto

/-- At the next chronological host, freezing the valid previous history does
not change it, and all tokens at that host are still unassigned. -/
theorem current_history_is_frozen {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (u : Fin n) (old : Token → Option (Fin n))
    (hdomain : ∀ x, (∃ y, old x = some y) ↔ host x < u) :
    (fun x => if host x < u then old x else none) = old ∧
      ∀ x, host x = u → old x = none := by
  constructor
  · funext x
    by_cases hx : host x < u
    · simp only [if_pos hx]
    · simp only [if_neg hx]
      cases he : old x with
      | none => rfl
      | some y => exact (hx ((hdomain x).mp ⟨y, he⟩)).elim
  · intro x hx
    cases he : old x with
    | none => rfl
    | some y =>
      have hlt := (hdomain x).mp ⟨y, he⟩
      have huu : u < u := by simpa only [hx] using hlt
      exact (lt_irrefl u huu).elim

/-- Every frozen used set of the empty initial history is empty. -/
theorem empty_frozen_used {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (v : Fin n) (k : Set.Icc 2 n) :
    (Finset.univ.filter fun y : Fin n => ∃ x, label x = k ∧
      (if host x < v then (none : Option (Fin n)) else none) = some y) = ∅ := by
  ext y
  simp

/-- The exact literal row loss changes by the selected destinations in its
allowed row, and its increment is zero from the test host onward. -/
theorem row_loss_increment {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n) (u v : Fin n)
    (old choice : Token → Option (Fin n)) (k : Set.Icc 2 n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x, label x = k ∧
      (if host x < v then (if host x = u then choice x else old x) else none) = some y)).card : ℝ) =
      ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x, label x = k ∧
        (if host x < v then old x else none) = some y)).card : ℝ) +
      (if u < v then
        ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x, label x = k ∧
          host x = u ∧ choice x = some y)).card : ℝ) else 0) := by
  have h := FleetFrozenTests.frozen_row_card_increment
    host label u v old choice k (D v ∩ A k) hunassigned hfresh
  rw [assign_literal] at h
  simp only [frozen_used_literal, chosen_literal, rotate_intersection] at h
  by_cases huv : u < v
  · simp only [if_pos huv] at h ⊢
    exact_mod_cast h
  · simp only [if_neg huv, Nat.add_zero, add_zero] at h ⊢
    exact_mod_cast h

/-- The exact literal eligible weighted column loss has the frozen increment
used by the potential argument. No eligibility factor is dropped. -/
theorem column_loss_increment {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n) (u v y : Fin n)
    (old choice : Token → Option (Fin n))
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' z, host x = u → label x = label x' →
      choice x = some z → old x' = some z → False) :
    (if y ∈ D v then
      ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
        (if host x < v then (if host x = u then choice x else old x) else none) = some z)
        then (w v k : ℝ) else 0
    else 0) =
      (if y ∈ D v then
        ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
          (if host x < v then old x else none) = some z)
          then (w v k : ℝ) else 0
      else 0) +
      (if u < v ∧ y ∈ D v then
        ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ (Finset.univ.filter fun z => ∃ x, label x = k ∧
          host x = u ∧ choice x = some z)
          then (w v k : ℝ) else 0
      else 0) := by
  have h := FleetFrozenTests.frozen_column_weight_increment
    host label u v old choice (Finset.univ : Finset (Set.Icc 2 n))
    (fun k => if y ∈ A k then (w v k : ℝ) else 0) y hunassigned hfresh
  rw [assign_literal] at h
  simp only [frozen_used_literal, chosen_literal] at h
  have hmask (S : Set.Icc 2 n → Finset (Fin n)) :
      (∑ k : Set.Icc 2 n,
        (if y ∈ A k then (w v k : ℝ) else 0) * (if y ∈ S k then (1 : ℝ) else 0)) =
        ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ S k then (w v k : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hA : y ∈ A k <;> by_cases hS : y ∈ S k <;> simp only [hA, hS,
      if_true, if_false, true_and, false_and, and_true, and_false, mul_one, mul_zero, zero_mul]
  simp only [hmask] at h
  by_cases hy : y ∈ D v
  · simpa only [hy, if_true, and_true] using h
  · simp only [hy, if_false, and_false, zero_add]

end FleetH2HistoryLoads

end
