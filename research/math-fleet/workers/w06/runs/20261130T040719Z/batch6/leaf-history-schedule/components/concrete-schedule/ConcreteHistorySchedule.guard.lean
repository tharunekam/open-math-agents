/-! Literal guards: the complete history invariant, host update, and potential are expanded. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetConcreteHistoryScheduleGuard

theorem valid_history_initial_guard {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop) :
    ((∀ x, (∃ y, (fun _ : Token => (none : Option Destination)) x = some y) ↔ (host x).val < 0) ∧
      (∀ x y, (fun _ : Token => (none : Option Destination)) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (fun _ : Token => (none : Option Destination)) x = some y → (fun _ : Token => (none : Option Destination)) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (fun _ : Token => (none : Option Destination)) x = some y → (fun _ : Token => (none : Option Destination)) x' = some y → x = x')) := by
  simpa only [FleetConcreteHistorySchedule.ValidHistory,
    FleetHostHistory.assignHost, FleetPotential.potential] using
    (_root_.FleetConcreteHistorySchedule.valid_history_initial
      host label admissible)


theorem valid_history_after_step_guard {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (t : ℕ) (ht : t < n) (old choice : Token → Option Destination)
    (hvalid : ((∀ x, (∃ y, (old) x = some y) ↔ (host x).val < t) ∧
      (∀ x y, (old) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (old) x = some y → (old) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (old) x = some y → (old) x' = some y → x = x')))
    (hcover : ∀ x, host x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y)
    (hlegal : ∀ x y, host x = (⟨t, ht⟩ : Fin n) →
      choice x = some y → admissible x y)
    (hinj : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) →
      host x' = (⟨t, ht⟩ : Fin n) →
      choice x = some y → choice x' = some y → x = x')
    (hfresh : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ((∀ x, (∃ y, (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x = some y) ↔ (host x).val < (t + 1)) ∧
      (∀ x y, (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x = some y → (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x = some y → (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x' = some y → x = x')) := by
  simpa only [FleetConcreteHistorySchedule.ValidHistory,
    FleetHostHistory.assignHost, FleetPotential.potential] using
    (_root_.FleetConcreteHistorySchedule.valid_history_after_step
      host label admissible t ht old choice hvalid hcover hlegal hinj hfresh)


theorem total_destinations_of_valid_history_guard
    {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (history : Token → Option Destination)
    (hvalid : ((∀ x, (∃ y, (history) x = some y) ↔ (host x).val < n) ∧
      (∀ x y, (history) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (history) x = some y → (history) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (history) x = some y → (history) x' = some y → x = x'))) :
    ∃ dest : Token → Destination,
      (∀ x, history x = some (dest x)) ∧
      (∀ x, admissible x (dest x)) ∧
      (∀ x x', label x = label x' → dest x = dest x' → x = x') ∧
      (∀ x x', host x = host x' → dest x = dest x' → x = x') := by
  simpa only [FleetConcreteHistorySchedule.ValidHistory,
    FleetHostHistory.assignHost, FleetPotential.potential] using
    (_root_.FleetConcreteHistorySchedule.total_destinations_of_valid_history
      host label admissible history hvalid)


theorem exists_concrete_history_schedule_guard
    {Token Guest Destination Test : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (tests : Finset Test) (W : ℝ) (hW : 0 < W)
    (load credit : ℕ → (Token → Option Destination) → Test → ℝ)
    (pool : ℕ → (Token → Option Destination) → Finset (Token → Option Destination))
    (allowance : ℕ → (Token → Option Destination) → Test → ℝ)
    (increment : ℕ → (Token → Option Destination) →
      (Token → Option Destination) → Test → ℝ)
    (havailable : ∀ t, t < n → ∀ old,
      ((∀ x, (∃ y, (old) x = some y) ↔ (host x).val < t) ∧
      (∀ x y, (old) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (old) x = some y → (old) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (old) x = some y → (old) x' = some y → x = x')) →
      (∑ i ∈ tests, Real.exp ((load t old i - 2 * credit t old i) / W)) ≤
        (∑ i ∈ tests, Real.exp ((load 0 (fun _ => none) i - 2 * credit 0 (fun _ => none) i) / W)) →
      (pool t old).Nonempty ∧
      (∀ i ∈ tests, 0 ≤ allowance t old i) ∧
      (∀ choice ∈ pool t old, ∀ i ∈ tests,
        0 ≤ increment t old choice i ∧ increment t old choice i ≤ W) ∧
      (∀ i ∈ tests,
        (∑ choice ∈ pool t old, increment t old choice i) ≤
          ((pool t old).card : ℝ) * allowance t old i))
    (hchoices : ∀ t (ht : t < n) old,
      ((∀ x, (∃ y, (old) x = some y) ↔ (host x).val < t) ∧
      (∀ x y, (old) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (old) x = some y → (old) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (old) x = some y → (old) x' = some y → x = x')) → ∀ choice ∈ pool t old,
      (∀ x, host x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y) ∧
      (∀ x y, host x = (⟨t, ht⟩ : Fin n) →
        choice x = some y → admissible x y) ∧
      (∀ x x' y, host x = (⟨t, ht⟩ : Fin n) →
        host x' = (⟨t, ht⟩ : Fin n) →
        choice x = some y → choice x' = some y → x = x') ∧
      (∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
        choice x = some y → old x' = some y → False))
    (haccount : ∀ t (ht : t < n) old,
      ((∀ x, (∃ y, (old) x = some y) ↔ (host x).val < t) ∧
      (∀ x y, (old) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (old) x = some y → (old) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (old) x = some y → (old) x' = some y → x = x')) → ∀ choice ∈ pool t old,
      (∀ i ∈ tests,
        load (t + 1) (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) i =
          load t old i + increment t old choice i) ∧
      (∀ i ∈ tests,
        credit (t + 1) (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) i =
          credit t old i + allowance t old i)) :
    ∃ histories : ℕ → (Token → Option Destination), ∃ dest : Token → Destination,
      histories 0 = (fun _ => none) ∧
      (∀ t, t ≤ n → ((∀ x, (∃ y, (histories t) x = some y) ↔ (host x).val < t) ∧
      (∀ x y, (histories t) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (histories t) x = some y → (histories t) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (histories t) x = some y → (histories t) x' = some y → x = x'))) ∧
      (∀ t, t ≤ n →
        (∑ i ∈ tests, Real.exp ((load t (histories t) i - 2 * credit t (histories t) i) / W)) ≤
          (∑ i ∈ tests, Real.exp ((load 0 (fun _ => none) i - 2 * credit 0 (fun _ => none) i) / W))) ∧
      (∀ t (ht : t < n), ∃ choice ∈ pool t (histories t),
        histories (t + 1) = (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else histories t x)) ∧
      (∀ x, histories n x = some (dest x)) ∧
      (∀ x, admissible x (dest x)) ∧
      (∀ x x', label x = label x' → dest x = dest x' → x = x') ∧
      (∀ x x', host x = host x' → dest x = dest x' → x = x') := by
  have hassign (t : ℕ) (ht : t < n)
      (history choice : Token → Option Destination) :
      FleetHostHistory.assignHost host (⟨t, ht⟩ : Fin n) history choice =
        (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else history x) := by
    funext x
    by_cases hx : host x = (⟨t, ht⟩ : Fin n)
    · simp only [FleetHostHistory.assignHost, if_pos hx]
    · simp only [FleetHostHistory.assignHost, if_neg hx]
  simpa only [FleetConcreteHistorySchedule.ValidHistory,
    FleetPotential.potential, hassign] using
    (_root_.FleetConcreteHistorySchedule.exists_concrete_history_schedule
      host label admissible tests W hW load credit pool allowance increment havailable hchoices haccount)

end FleetConcreteHistoryScheduleGuard
