/-!
This extension is concatenated after FinitePotentialChoice.lean and
FinitePotentialSchedule.lean in the generated standalone audit.
-/

namespace FleetPotentialSchedule

/--
The one-step analytic estimate yields an entire adaptive schedule. The
availability premises are required only for stage-valid states within the
initial potential bound. Every option's update preserves the stage invariant.
-/
theorem exists_adaptive_potential_schedule
    {State Choice Test : Type*}
    (horizon : ℕ) (initial : State)
    (tests : Finset Test) (W : ℝ) (hW : 0 < W)
    (load credit : State → Test → ℝ)
    (valid : ℕ → State → Prop) (hinitial : valid 0 initial)
    (pool : ℕ → State → Finset Choice)
    (update : ℕ → State → Choice → State)
    (allowance : ℕ → State → Test → ℝ)
    (increment : ℕ → State → Choice → Test → ℝ)
    (havailable : ∀ t, t < horizon → ∀ state,
      valid t state →
      FleetPotential.potential tests W (load state) (credit state) ≤
        FleetPotential.potential tests W (load initial) (credit initial) →
      (pool t state).Nonempty ∧
      (∀ i ∈ tests, 0 ≤ allowance t state i) ∧
      (∀ choice ∈ pool t state, ∀ i ∈ tests,
        0 ≤ increment t state choice i ∧ increment t state choice i ≤ W) ∧
      (∀ i ∈ tests,
        (∑ choice ∈ pool t state, increment t state choice i) ≤
          ((pool t state).card : ℝ) * allowance t state i))
    (hupdate : ∀ t, t < horizon → ∀ state,
      valid t state → ∀ choice ∈ pool t state,
      valid (t + 1) (update t state choice) ∧
      (∀ i ∈ tests,
        load (update t state choice) i =
          load state i + increment t state choice i) ∧
      (∀ i ∈ tests,
        credit (update t state choice) i =
          credit state i + allowance t state i)) :
    ∃ path : ℕ → State,
      path 0 = initial ∧
      (∀ t,
        FleetPotential.potential tests W (load (path t)) (credit (path t)) ≤
          FleetPotential.potential tests W (load initial) (credit initial)) ∧
      (∀ t, t ≤ horizon → valid t (path t)) ∧
      (∀ t, t < horizon →
        ∃ choice ∈ pool t (path t),
          path (t + 1) = update t (path t) choice) := by
  apply exists_adaptive_schedule horizon initial
    (fun state => FleetPotential.potential tests W (load state) (credit state))
    valid hinitial pool update
  intro t ht state hvalid hpotential
  obtain ⟨hpool, hallowance, hincrement, hmean⟩ :=
    havailable t ht state hvalid hpotential
  obtain ⟨choice, hchoice, hchosen⟩ :=
    FleetPotential.exists_nonincreasing_choice
      (pool t state) tests hpool W hW (load state) (credit state)
      (allowance t state) (increment t state)
      hallowance hincrement hmean
  obtain ⟨hvalidNext, hload, hcredit⟩ :=
    hupdate t ht state hvalid choice hchoice
  refine ⟨choice, hchoice, hvalidNext, ?_⟩
  calc
    FleetPotential.potential tests W
        (load (update t state choice)) (credit (update t state choice)) =
      FleetPotential.potential tests W
        (fun i => load state i + increment t state choice i)
        (fun i => credit state i + allowance t state i) := by
      unfold FleetPotential.potential
      apply Finset.sum_congr rfl
      intro i hi
      rw [hload i hi, hcredit i hi]
    _ ≤ FleetPotential.potential tests W (load state) (credit state) := hchosen

end FleetPotentialSchedule

#print axioms FleetPotentialSchedule.exists_adaptive_potential_schedule


theorem FleetPotentialScheduleGuard.exists_adaptive_potential_schedule_guard
    {State Choice Test : Type*}
    (horizon : ℕ) (initial : State)
    (tests : Finset Test) (W : ℝ) (hW : 0 < W)
    (load credit : State → Test → ℝ)
    (valid : ℕ → State → Prop) (hinitial : valid 0 initial)
    (pool : ℕ → State → Finset Choice)
    (update : ℕ → State → Choice → State)
    (allowance : ℕ → State → Test → ℝ)
    (increment : ℕ → State → Choice → Test → ℝ)
    (havailable : ∀ t, t < horizon → ∀ state,
      valid t state →
      FleetPotential.potential tests W (load state) (credit state) ≤
        FleetPotential.potential tests W (load initial) (credit initial) →
      (pool t state).Nonempty ∧
      (∀ i ∈ tests, 0 ≤ allowance t state i) ∧
      (∀ choice ∈ pool t state, ∀ i ∈ tests,
        0 ≤ increment t state choice i ∧ increment t state choice i ≤ W) ∧
      (∀ i ∈ tests,
        (∑ choice ∈ pool t state, increment t state choice i) ≤
          ((pool t state).card : ℝ) * allowance t state i))
    (hupdate : ∀ t, t < horizon → ∀ state,
      valid t state → ∀ choice ∈ pool t state,
      valid (t + 1) (update t state choice) ∧
      (∀ i ∈ tests,
        load (update t state choice) i =
          load state i + increment t state choice i) ∧
      (∀ i ∈ tests,
        credit (update t state choice) i =
          credit state i + allowance t state i)) :
    ∃ path : ℕ → State,
      path 0 = initial ∧
      (∀ t,
        FleetPotential.potential tests W (load (path t)) (credit (path t)) ≤
          FleetPotential.potential tests W (load initial) (credit initial)) ∧
      (∀ t, t ≤ horizon → valid t (path t)) ∧
      (∀ t, t < horizon →
        ∃ choice ∈ pool t (path t),
          path (t + 1) = update t (path t) choice) :=
  _root_.FleetPotentialSchedule.exists_adaptive_potential_schedule
    horizon initial tests W hW load credit valid hinitial pool update
    allowance increment havailable hupdate

#print axioms FleetPotentialScheduleGuard.exists_adaptive_potential_schedule_guard
