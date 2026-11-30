/-! Literal statement guards for the uncompiled host-history candidate. -/


noncomputable section
open scoped Classical

namespace FleetHostHistoryGuard


theorem assigned_domain_after_step_guard {Token Host Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (u : Host) (done : Host → Prop)
    (old choice : Token → Option Destination)
    (hold : ∀ x, (∃ y, old x = some y) ↔ done (host x))
    (hchoice : ∀ x, host x = u → ∃ y, choice x = some y) :
    ∀ x, (∃ y, (if host x = u then choice x else old x) = some y) ↔
      done (host x) ∨ host x = u := by
  classical
  simpa only [FleetHostHistory.assignHost, FleetHostHistory.usedDestinations,
    FleetHostHistory.chosenDestinations] using
    (_root_.FleetHostHistory.assigned_domain_after_step host u done old choice hold hchoice)


theorem legality_and_injectivity_after_step_guard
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
    (∀ x y, (if host x = u then choice x else old x) = some y → admissible x y) ∧
    (∀ x x' y, label x = label x' →
      (if host x = u then choice x else old x) = some y →
      (if host x' = u then choice x' else old x') = some y → x = x') ∧
    (∀ x x' y, host x = host x' →
      (if host x = u then choice x else old x) = some y →
      (if host x' = u then choice x' else old x') = some y → x = x') := by
  classical
  simpa only [FleetHostHistory.assignHost, FleetHostHistory.usedDestinations,
    FleetHostHistory.chosenDestinations] using
    (_root_.FleetHostHistory.legality_and_injectivity_after_step host label admissible u old choice hold_legal hold_guest hold_host hchoice_legal hchoice_inj hfresh)


theorem used_destinations_after_step_guard
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest)
    (hunassigned : ∀ x, host x = u → old x = none) :
    (Finset.univ.filter fun y => ∃ x, label x = k ∧ (if host x = u then choice x else old x) = some y) =
      (Finset.univ.filter fun y => ∃ x, label x = k ∧ old x = some y) ∪ (Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y) := by
  have hassign : FleetHostHistory.assignHost host u old choice =
      (fun x => if host x = u then choice x else old x) := by
    funext x
    by_cases hx : host x = u <;>
      simp only [FleetHostHistory.assignHost, hx, if_true, if_false]
  have h := _root_.FleetHostHistory.used_destinations_after_step
    host label u old choice k hunassigned
  rw [hassign] at h
  apply Finset.ext
  intro y
  simpa only [FleetHostHistory.usedDestinations, FleetHostHistory.chosenDestinations,
    Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and] using
    (Finset.ext_iff.mp h y)


theorem used_and_chosen_disjoint_guard
    {Token Host Guest Destination : Type*} [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    Disjoint ((Finset.univ.filter fun y => ∃ x, label x = k ∧ old x = some y)) ((Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y)) := by
  classical
  simpa only [FleetHostHistory.assignHost, FleetHostHistory.usedDestinations,
    FleetHostHistory.chosenDestinations] using
    (_root_.FleetHostHistory.used_and_chosen_disjoint host label u old choice k hfresh)


theorem restricted_card_increment_guard
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest) (R : Finset Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    (((Finset.univ.filter fun y => ∃ x, label x = k ∧ (if host x = u then choice x else old x) = some y)) ∩ R).card =
      (((Finset.univ.filter fun y => ∃ x, label x = k ∧ old x = some y)) ∩ R).card +
      (((Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y)) ∩ R).card := by
  have hassign : FleetHostHistory.assignHost host u old choice =
      (fun x => if host x = u then choice x else old x) := by
    funext x
    by_cases hx : host x = u <;>
      simp only [FleetHostHistory.assignHost, hx, if_true, if_false]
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
        ((Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧
          choice x = some y) ∩ R).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro y
    simp only [FleetHostHistory.chosenDestinations, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have h := _root_.FleetHostHistory.restricted_card_increment
    host label u old choice k R hunassigned hfresh
  rw [hassign] at h
  calc
    ((Finset.univ.filter fun y => ∃ x, label x = k ∧
        (if host x = u then choice x else old x) = some y) ∩ R).card =
      (FleetHostHistory.usedDestinations label
        (fun x => if host x = u then choice x else old x) k ∩ R).card :=
          (hused _).symm
    _ = (FleetHostHistory.usedDestinations label old k ∩ R).card +
        (FleetHostHistory.chosenDestinations host label u choice k ∩ R).card := h
    _ = ((Finset.univ.filter fun y => ∃ x, label x = k ∧ old x = some y) ∩ R).card +
        ((Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧
          choice x = some y) ∩ R).card := by rw [hused, hchosen]


end FleetHostHistoryGuard
