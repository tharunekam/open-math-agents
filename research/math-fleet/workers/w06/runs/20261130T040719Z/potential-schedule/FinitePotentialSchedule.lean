import Mathlib

/-!
A finite-horizon adaptive schedule from an invariant-preserving choice.
This is a generic helper for the reviewed H2 scheduling argument.
The pool and update may depend on the entire current state.
-/

namespace FleetPotentialSchedule

universe u v

/--
Build a complete finite schedule. The one-step premise is required only at
stage-valid states whose potential is bounded by its initial value. Availability
outside these hypotheses is not required. The stage predicate can encode legal
histories, so the potential bound need not certify their validity on its own.
After the requested horizon the state is held fixed.
-/
theorem exists_adaptive_schedule
    {State : Type u} {Choice : Type v}
    (horizon : ℕ) (initial : State)
    (potential : State → ℝ)
    (valid : ℕ → State → Prop) (hinitial : valid 0 initial)
    (pool : ℕ → State → Finset Choice)
    (update : ℕ → State → Choice → State)
    (hstep : ∀ t, t < horizon → ∀ state,
      valid t state →
      potential state ≤ potential initial →
      ∃ choice ∈ pool t state,
        valid (t + 1) (update t state choice) ∧
          potential (update t state choice) ≤ potential state) :
    ∃ path : ℕ → State,
      path 0 = initial ∧
      (∀ t, potential (path t) ≤ potential initial) ∧
      (∀ t, t ≤ horizon → valid t (path t)) ∧
      (∀ t, t < horizon →
        ∃ choice ∈ pool t (path t),
          path (t + 1) = update t (path t) choice) := by
  classical
  let Good (t : ℕ) := {state : State //
    potential state ≤ potential initial ∧ (t ≤ horizon → valid t state)}
  let advance (t : ℕ) (state : Good t) : Good (t + 1) :=
    if ht : t < horizon then
      let hc := hstep t ht state.val
        (state.property.2 (Nat.le_of_lt ht)) state.property.1
      ⟨update t state.val (Classical.choose hc),
        le_trans (Classical.choose_spec hc).2.2 state.property.1,
        fun _ => (Classical.choose_spec hc).2.1⟩
    else
      ⟨state.val, state.property.1, fun hnext => False.elim (ht (by omega))⟩
  let path : (t : ℕ) → Good t :=
    Nat.rec (motive := Good) ⟨initial, le_refl (potential initial), fun _ => hinitial⟩
      (fun t state => advance t state)
  refine ⟨fun t => (path t).val, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro t
    exact (path t).property.1
  · intro t ht
    exact (path t).property.2 ht
  · intro t ht
    let hc := hstep t ht (path t).val
      ((path t).property.2 (Nat.le_of_lt ht)) (path t).property.1
    refine ⟨Classical.choose hc, (Classical.choose_spec hc).1, ?_⟩
    change (advance t (path t)).val =
      update t (path t).val (Classical.choose hc)
    simp only [advance, dif_pos ht]

end FleetPotentialSchedule

section ExactStatementGuard

universe u v

theorem FleetPotentialScheduleGuard.exists_adaptive_schedule_guard
    {State : Type u} {Choice : Type v}
    (horizon : ℕ) (initial : State)
    (potential : State → ℝ)
    (valid : ℕ → State → Prop) (hinitial : valid 0 initial)
    (pool : ℕ → State → Finset Choice)
    (update : ℕ → State → Choice → State)
    (hstep : ∀ t, t < horizon → ∀ state,
      valid t state →
      potential state ≤ potential initial →
      ∃ choice ∈ pool t state,
        valid (t + 1) (update t state choice) ∧
          potential (update t state choice) ≤ potential state) :
    ∃ path : ℕ → State,
      path 0 = initial ∧
      (∀ t, potential (path t) ≤ potential initial) ∧
      (∀ t, t ≤ horizon → valid t (path t)) ∧
      (∀ t, t < horizon →
        ∃ choice ∈ pool t (path t),
          path (t + 1) = update t (path t) choice) :=
  _root_.FleetPotentialSchedule.exists_adaptive_schedule
    horizon initial potential valid hinitial pool update hstep

end ExactStatementGuard

#print axioms FleetPotentialSchedule.exists_adaptive_schedule
#print axioms FleetPotentialScheduleGuard.exists_adaptive_schedule_guard
