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


/-!
UNCOMPILED matching-to-history-choice transport. Append after FleetHostHistory.
A local matching assigns exactly its host's actual global tokens and returns
none elsewhere. Cardinalities and sums are transported exactly, not averaged
by assumption. No complete history or schedule is assumed.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetMatchingLift

def liftChoice {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (t : Token) : Option Destination :=
  if h : host t = u then some (f ⟨t, h⟩).val else none

/-- The lifted option is some y exactly when t is a current-host token and
its local matching image is y. -/
theorem liftChoice_eq_some_iff {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (t : Token) (y : Destination) :
    liftChoice host u D f t = some y ↔
      ∃ h : host t = u, (f ⟨t, h⟩).val = y := by
  classical
  by_cases ht : host t = u
  · constructor
    · intro h
      refine ⟨ht, ?_⟩
      simpa [liftChoice, ht] using h
    · rintro ⟨ht', hy⟩
      simpa [liftChoice, ht] using hy
  · simp [liftChoice, ht]

/-- Distinct local matchings give distinct global optional choices. -/
theorem liftChoice_injective {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination) :
    Function.Injective (liftChoice host u D) := by
  classical
  intro f g hfg
  apply Equiv.ext
  intro x
  apply Subtype.ext
  have h := congrFun hfg x.val
  simpa [liftChoice, x.property] using h

/-- Domain, off-host value, destination membership and injection on assigned
tokens. The destination-membership field is independent of label eligibility. -/
theorem liftChoice_structure {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D}) :
    (∀ t, (∃ y, liftChoice host u D f t = some y) ↔ host t = u) ∧
    (∀ t, host t ≠ u → liftChoice host u D f t = none) ∧
    (∀ t y, liftChoice host u D f t = some y → y ∈ D) ∧
    (∀ t t' y, liftChoice host u D f t = some y →
      liftChoice host u D f t' = some y → t = t') := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨y, hy⟩
      exact ((liftChoice_eq_some_iff host u D f t y).mp hy).choose
    · intro ht
      refine ⟨(f ⟨t, ht⟩).val, ?_⟩
      exact (liftChoice_eq_some_iff host u D f t _).mpr ⟨ht, rfl⟩
  · intro t ht
    simp [liftChoice, ht]
  · intro t y hy
    obtain ⟨ht, himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hy
    rw [← himage]
    exact (f ⟨t, ht⟩).property
  · intro t t' y hy hy'
    obtain ⟨ht, himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hy
    obtain ⟨ht', himage'⟩ := (liftChoice_eq_some_iff host u D f t' y).mp hy'
    have hsame : f ⟨t, ht⟩ = f ⟨t', ht'⟩ :=
      Subtype.ext (himage.trans himage'.symm)
    exact congrArg Subtype.val (f.injective hsame)

/-- Actual allowed and unused images remain allowed and unused after lifting. -/
theorem liftChoice_allowed_fresh {Token Host Guest Destination : Type*}
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination) (A used : Guest → Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (hlegal : ∀ x, (f x).val ∈ A (label x.val) ∧
      (f x).val ∉ used (label x.val)) :
    ∀ t y, liftChoice host u D f t = some y →
      y ∈ A (label t) ∧ y ∉ used (label t) := by
  classical
  intro t y hy
  obtain ⟨ht, himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hy
  rw [← himage]
  exact hlegal ⟨t, ht⟩

/-- Passing to the image pool preserves its exact cardinality, nonemptiness,
and every real finite test sum. -/
theorem lift_pool_card_sum {Token Host Destination : Type*}
    (host : Token → Host) (u : Host) (D : Finset Destination)
    (P : Finset ({t : Token // host t = u} ≃ {y : Destination // y ∈ D})) :
    (P.image (liftChoice host u D)).card = P.card ∧
    ((P.image (liftChoice host u D)).Nonempty ↔ P.Nonempty) ∧
    ∀ test : (Token → Option Destination) → ℝ,
      (∑ choice ∈ P.image (liftChoice host u D), test choice) =
        ∑ f ∈ P, test (liftChoice host u D f) := by
  classical
  have hinj := liftChoice_injective host u D
  refine ⟨Finset.card_image_of_injective P hinj, ?_, ?_⟩
  · constructor
    · rintro ⟨choice, hchoice⟩
      obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp hchoice
      exact ⟨f, hf⟩
    · rintro ⟨f, hf⟩
      exact ⟨liftChoice host u D f, Finset.mem_image.mpr ⟨f, hf, rfl⟩⟩
  · intro test
    exact Finset.sum_image hinj.injOn

/-- Concrete chosenDestinations membership is an actual local-token image. -/
theorem mem_chosen_destinations_iff
    {Token Host Guest Destination : Type*} [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (k : Guest) (y : Destination) :
    y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k ↔
      ∃ x : {t : Token // host t = u}, label x.val = k ∧ (f x).val = y := by
  classical
  constructor
  · intro hy
    obtain ⟨t, hk, ht, hchoice⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨ht', himage⟩ := (liftChoice_eq_some_iff host u D f t y).mp hchoice
    exact ⟨⟨t, ht⟩, hk, himage⟩
  · rintro ⟨x, hk, himage⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.val, hk, x.property,
      (liftChoice_eq_some_iff host u D f x.val y).mpr ⟨x.property, himage⟩⟩

/-- For every destination test set R, chosen-set cardinality is exactly the
number of local tokens carrying the label and landing in R. -/
theorem chosen_intersection_card_eq_local_count
    {Token Host Guest Destination : Type*} [Fintype Token] [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (k : Guest) (R : Finset Destination) :
    ((FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k) ∩ R).card =
      ((Finset.univ : Finset {t : Token // host t = u}).filter
        fun x => label x.val = k ∧ (f x).val ∈ R).card := by
  classical
  symm
  apply Finset.card_bij (fun x _ => (f x).val)
  · intro x hx
    obtain ⟨hk, hR⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_inter.mpr
      ⟨(mem_chosen_destinations_iff host label u D f k _).mpr ⟨x, hk, rfl⟩, hR⟩
  · intro x hx x' hx' heq
    exact f.injective (Subtype.ext heq)
  · intro y hy
    obtain ⟨hchosen, hR⟩ := Finset.mem_inter.mp hy
    obtain ⟨x, hk, himage⟩ :=
      (mem_chosen_destinations_iff host label u D f k y).mp hchosen
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, ?_⟩, himage⟩
    simpa only [himage] using hR

/-- Eligible chosen-destination weight is exactly local-token weight. Eligibility
is required only for tokens whose actual matching image is the fixed y; the
weight may be any real number. In H2, use eligible k := y ∈ A k. -/
theorem weighted_chosen_indicator_eq_local_sum
    {Token Host Guest Destination : Type*}
    [Fintype Token] [Fintype Guest] [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (D : Finset Destination)
    (f : {t : Token // host t = u} ≃ {y : Destination // y ∈ D})
    (y : Destination) (weight : Guest → ℝ)
    (eligible : Guest → Prop) [DecidablePred eligible]
    (hlegal : ∀ x, (f x).val = y → eligible (label x.val)) :
    (∑ k, if eligible k ∧
      y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k
      then weight k else 0) =
    ∑ x : {t : Token // host t = u}, if (f x).val = y then weight (label x.val) else 0 := by
  classical
  by_cases hyD : y ∈ D
  · let x0 : {t : Token // host t = u} := f.symm ⟨y, hyD⟩
    have himage0 : (f x0).val = y := by
      exact congrArg Subtype.val (f.apply_symm_apply ⟨y, hyD⟩)
    have hunique : ∀ x, (f x).val = y → x = x0 := by
      intro x hxy
      exact f.injective (Subtype.ext (hxy.trans himage0.symm))
    have hchosen0 : y ∈ FleetHostHistory.chosenDestinations
        host label u (liftChoice host u D f) (label x0.val) :=
      (mem_chosen_destinations_iff host label u D f (label x0.val) y).mpr
        ⟨x0, rfl, himage0⟩
    have hleft : (∑ k, if eligible k ∧
        y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k
        then weight k else 0) = weight (label x0.val) := by
      calc
        _ = (if eligible (label x0.val) ∧
            y ∈ FleetHostHistory.chosenDestinations host label u
              (liftChoice host u D f) (label x0.val)
            then weight (label x0.val) else 0) := by
          apply Finset.sum_eq_single_of_mem (label x0.val) (Finset.mem_univ _)
          intro k hk hne
          apply if_neg
          rintro ⟨helig, hchosen⟩
          obtain ⟨x, hlabel, hxy⟩ :=
            (mem_chosen_destinations_iff host label u D f k y).mp hchosen
          have hxx0 := hunique x hxy
          subst x
          exact hne hlabel.symm
        _ = weight (label x0.val) := if_pos ⟨hlegal x0 himage0, hchosen0⟩
    have hright : (∑ x : {t : Token // host t = u},
        if (f x).val = y then weight (label x.val) else 0) =
        weight (label x0.val) := by
      calc
        _ = (if (f x0).val = y then weight (label x0.val) else 0) := by
          apply Finset.sum_eq_single_of_mem x0 (Finset.mem_univ _)
          intro x hx hne
          exact if_neg (fun hxy => hne (hunique x hxy))
        _ = weight (label x0.val) := if_pos himage0
    exact hleft.trans hright.symm
  · have hnotimage : ∀ x, (f x).val ≠ y := by
      intro x hxy
      exact hyD (hxy ▸ (f x).property)
    have hleft : (∑ k, if eligible k ∧
        y ∈ FleetHostHistory.chosenDestinations host label u (liftChoice host u D f) k
        then weight k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      apply if_neg
      rintro ⟨helig, hchosen⟩
      obtain ⟨x, hlabel, hxy⟩ :=
        (mem_chosen_destinations_iff host label u D f k y).mp hchosen
      exact hnotimage x hxy
    have hright : (∑ x : {t : Token // host t = u},
        if (f x).val = y then weight (label x.val) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact if_neg (hnotimage x)
    exact hleft.trans hright.symm

set_option maxHeartbeats 800000 in
/-- Direct original-H2-domain adapter. The input is only a pool of legal local
matchings; no schedule, completed embedding, or averaged count is assumed.
Its exact image pool has the same size and every real test sum, while each
lifted option assigns exactly the original omitted-leaf tokens at host u. -/
theorem h2_lift_pool_operations (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A used : Set.Icc 2 n → Finset (Fin n))
    (u : Fin n)
    (P : Finset
      ({t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u} ≃
        {y : Fin n // y ∈ D u}))
    (hlegal : ∀ f ∈ P, ∀ x,
      (f x).val ∈ A x.val.1 ∧ (f x).val ∉ used x.val.1) :
    (P.image (liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u))).card = P.card ∧
    ((P.image (liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u))).Nonempty ↔ P.Nonempty) ∧
    (∀ choice ∈ P.image (liftChoice
      (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
      u (D u)),
      (∀ t, (∃ y, choice t = some y) ↔ host t.1 t.2 = u) ∧
      (∀ t, host t.1 t.2 ≠ u → choice t = none) ∧
      (∀ t y, choice t = some y → y ∈ D u ∧ y ∈ A t.1 ∧ y ∉ used t.1) ∧
      (∀ t t' y, choice t = some y → choice t' = some y → t = t')) ∧
    ∀ test : ((Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Option (Fin n)) → ℝ,
      (∑ choice ∈ P.image (liftChoice
        (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
        u (D u)), test choice) =
      ∑ f ∈ P, test (liftChoice
        (fun t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) => host t.1 t.2)
        u (D u) f) := by
  classical
  let h : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n :=
    fun t => host t.1 t.2
  let label : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Set.Icc 2 n :=
    fun t => t.1
  have hpool := lift_pool_card_sum h u (D u) P
  refine ⟨hpool.1, hpool.2.1, ?_, hpool.2.2⟩
  intro choice hchoice
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hchoice
  have hstructure := liftChoice_structure h u (D u) f
  have hfresh := liftChoice_allowed_fresh h label u (D u) A used f (hlegal f hf)
  refine ⟨hstructure.1, hstructure.2.1, ?_, hstructure.2.2.2⟩
  intro t y hty
  exact ⟨hstructure.2.2.1 t y hty, hfresh t y hty⟩

end FleetMatchingLift

end


noncomputable section
open scoped BigOperators Classical
namespace FleetH2HistoryLoadsGuard

theorem current_history_is_frozen_guard {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (u : Fin n) (old : Token → Option (Fin n))
    (hdomain : ∀ x, (∃ y, old x = some y) ↔ host x < u) :
    (fun x => if host x < u then old x else none) = old ∧
      ∀ x, host x = u → old x = none := by
  exact _root_.FleetH2HistoryLoads.current_history_is_frozen host u old hdomain

theorem empty_frozen_used_guard {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (v : Fin n) (k : Set.Icc 2 n) :
    (Finset.univ.filter fun y : Fin n => ∃ x, label x = k ∧
      (if host x < v then (none : Option (Fin n)) else none) = some y) = ∅ := by
  exact _root_.FleetH2HistoryLoads.empty_frozen_used host label v k

theorem row_loss_increment_guard {Token : Type*} {n : ℕ}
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
  exact _root_.FleetH2HistoryLoads.row_loss_increment host label u v old choice k D A hunassigned hfresh

theorem column_loss_increment_guard {Token : Type*} {n : ℕ}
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
  exact _root_.FleetH2HistoryLoads.column_loss_increment host label u v y old choice D A w hunassigned hfresh

end FleetH2HistoryLoadsGuard
end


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


end


#print axioms _root_.FleetH2HistoryLoads.current_history_is_frozen
#print axioms _root_.FleetH2HistoryLoadsGuard.current_history_is_frozen_guard
#print axioms _root_.FleetH2HistoryLoads.empty_frozen_used
#print axioms _root_.FleetH2HistoryLoadsGuard.empty_frozen_used_guard
#print axioms _root_.FleetH2HistoryLoads.row_loss_increment
#print axioms _root_.FleetH2HistoryLoadsGuard.row_loss_increment_guard
#print axioms _root_.FleetH2HistoryLoads.column_loss_increment
#print axioms _root_.FleetH2HistoryLoadsGuard.column_loss_increment_guard
#print axioms _root_.FleetMatchingLift.liftChoice_eq_some_iff
#print axioms _root_.FleetMatchingLiftGuard.liftChoice_eq_some_iff_guard
#print axioms _root_.FleetMatchingLift.liftChoice_injective
#print axioms _root_.FleetMatchingLiftGuard.liftChoice_injective_guard
#print axioms _root_.FleetMatchingLift.liftChoice_structure
#print axioms _root_.FleetMatchingLiftGuard.liftChoice_structure_guard
#print axioms _root_.FleetMatchingLift.liftChoice_allowed_fresh
#print axioms _root_.FleetMatchingLiftGuard.liftChoice_allowed_fresh_guard
#print axioms _root_.FleetMatchingLift.lift_pool_card_sum
#print axioms _root_.FleetMatchingLiftGuard.lift_pool_card_sum_guard
#print axioms _root_.FleetMatchingLift.mem_chosen_destinations_iff
#print axioms _root_.FleetMatchingLiftGuard.mem_chosen_destinations_iff_guard
#print axioms _root_.FleetMatchingLift.chosen_intersection_card_eq_local_count
#print axioms _root_.FleetMatchingLiftGuard.chosen_intersection_card_eq_local_count_guard
#print axioms _root_.FleetMatchingLift.weighted_chosen_indicator_eq_local_sum
#print axioms _root_.FleetMatchingLiftGuard.weighted_chosen_indicator_eq_local_sum_guard
#print axioms _root_.FleetMatchingLift.h2_lift_pool_operations
#print axioms _root_.FleetMatchingLiftGuard.h2_lift_pool_operations_guard
