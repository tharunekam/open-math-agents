/-!
Concrete host histories from the adaptive finite-potential schedule theorem.

This append retains a counter in the state so stage-dependent load and credit
functions are genuine functions of that state. It derives the assigned
domain, legality, and both injectivity invariants from local choices. The
conclusion includes an actual total destination function, not an assumed
completed assignment. Availability, local choice correctness, and exact
accounting remain explicit interfaces for the H2 application.

This candidate has not been compiled.
-/

namespace FleetConcreteHistorySchedule

open FleetHostHistory
open scoped BigOperators Classical

def ValidHistory {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (t : ℕ) (old : Token → Option Destination) : Prop :=
  (∀ x, (∃ y, old x = some y) ↔ (host x).val < t) ∧
  (∀ x y, old x = some y → admissible x y) ∧
  (∀ x x' y, label x = label x' →
    old x = some y → old x' = some y → x = x') ∧
  (∀ x x' y, host x = host x' →
    old x = some y → old x' = some y → x = x')

theorem valid_history_initial {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop) :
    ValidHistory host label admissible 0 (fun _ => none) := by
  unfold ValidHistory
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x y hxy
    cases hxy
  · intro x x' y hlabel hxy hx'y
    cases hxy
  · intro x x' y hhost hxy hx'y
    cases hxy

theorem valid_history_after_step {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (t : ℕ) (ht : t < n) (old choice : Token → Option Destination)
    (hvalid : ValidHistory host label admissible t old)
    (hcover : ∀ x, host x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y)
    (hlegal : ∀ x y, host x = (⟨t, ht⟩ : Fin n) →
      choice x = some y → admissible x y)
    (hinj : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) →
      host x' = (⟨t, ht⟩ : Fin n) →
      choice x = some y → choice x' = some y → x = x')
    (hfresh : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ValidHistory host label admissible (t + 1)
      (assignHost host (⟨t, ht⟩ : Fin n) old choice) := by
  rcases hvalid with ⟨hdomain, holdLegal, holdGuest, holdHost⟩
  have hnewDomain := assigned_domain_after_step host (⟨t, ht⟩ : Fin n)
    (fun u : Fin n => u.val < t) old choice hdomain hcover
  have hnewInvariant := legality_and_injectivity_after_step
    host label admissible (⟨t, ht⟩ : Fin n) old choice
    holdLegal holdGuest holdHost hlegal hinj hfresh
  refine ⟨?_, hnewInvariant.1, hnewInvariant.2.1, hnewInvariant.2.2⟩
  intro x
  apply (hnewDomain x).trans
  constructor
  · rintro (hbefore | heq)
    · omega
    · have hval : (host x).val = t := congrArg (fun u : Fin n => u.val) heq
      omega
  · intro hnext
    by_cases hbefore : (host x).val < t
    · exact Or.inl hbefore
    · apply Or.inr
      apply Fin.ext
      change (host x).val = t
      omega

theorem total_destinations_of_valid_history
    {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (history : Token → Option Destination)
    (hvalid : ValidHistory host label admissible n history) :
    ∃ dest : Token → Destination,
      (∀ x, history x = some (dest x)) ∧
      (∀ x, admissible x (dest x)) ∧
      (∀ x x', label x = label x' → dest x = dest x' → x = x') ∧
      (∀ x x', host x = host x' → dest x = dest x' → x = x') := by
  rcases hvalid with ⟨hdomain, hlegal, hguest, hhost⟩
  have hassigned : ∀ x, ∃ y, history x = some y :=
    fun x => (hdomain x).mpr (host x).isLt
  let dest : Token → Destination := fun x => Classical.choose (hassigned x)
  have hdest : ∀ x, history x = some (dest x) :=
    fun x => Classical.choose_spec (hassigned x)
  refine ⟨dest, hdest, ?_, ?_, ?_⟩
  · intro x
    exact hlegal x (dest x) (hdest x)
  · intro x x' hlabel heq
    exact hguest x x' (dest x) hlabel (hdest x)
      ((hdest x').trans (congrArg some heq.symm))
  · intro x x' hsameHost heq
    exact hhost x x' (dest x) hsameHost (hdest x)
      ((hdest x').trans (congrArg some heq.symm))

theorem exists_concrete_history_schedule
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
      ValidHistory host label admissible t old →
      FleetPotential.potential tests W (load t old) (credit t old) ≤
        FleetPotential.potential tests W
          (load 0 (fun _ => none)) (credit 0 (fun _ => none)) →
      (pool t old).Nonempty ∧
      (∀ i ∈ tests, 0 ≤ allowance t old i) ∧
      (∀ choice ∈ pool t old, ∀ i ∈ tests,
        0 ≤ increment t old choice i ∧ increment t old choice i ≤ W) ∧
      (∀ i ∈ tests,
        (∑ choice ∈ pool t old, increment t old choice i) ≤
          ((pool t old).card : ℝ) * allowance t old i))
    (hchoices : ∀ t (ht : t < n) old,
      ValidHistory host label admissible t old → ∀ choice ∈ pool t old,
      (∀ x, host x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y) ∧
      (∀ x y, host x = (⟨t, ht⟩ : Fin n) →
        choice x = some y → admissible x y) ∧
      (∀ x x' y, host x = (⟨t, ht⟩ : Fin n) →
        host x' = (⟨t, ht⟩ : Fin n) →
        choice x = some y → choice x' = some y → x = x') ∧
      (∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
        choice x = some y → old x' = some y → False))
    (haccount : ∀ t (ht : t < n) old,
      ValidHistory host label admissible t old → ∀ choice ∈ pool t old,
      (∀ i ∈ tests,
        load (t + 1) (assignHost host (⟨t, ht⟩ : Fin n) old choice) i =
          load t old i + increment t old choice i) ∧
      (∀ i ∈ tests,
        credit (t + 1) (assignHost host (⟨t, ht⟩ : Fin n) old choice) i =
          credit t old i + allowance t old i)) :
    ∃ histories : ℕ → (Token → Option Destination), ∃ dest : Token → Destination,
      histories 0 = (fun _ => none) ∧
      (∀ t, t ≤ n → ValidHistory host label admissible t (histories t)) ∧
      (∀ t, t ≤ n →
        FleetPotential.potential tests W (load t (histories t)) (credit t (histories t)) ≤
          FleetPotential.potential tests W
            (load 0 (fun _ => none)) (credit 0 (fun _ => none))) ∧
      (∀ t (ht : t < n), ∃ choice ∈ pool t (histories t),
        histories (t + 1) = assignHost host (⟨t, ht⟩ : Fin n) (histories t) choice) ∧
      (∀ x, histories n x = some (dest x)) ∧
      (∀ x, admissible x (dest x)) ∧
      (∀ x x', label x = label x' → dest x = dest x' → x = x') ∧
      (∀ x x', host x = host x' → dest x = dest x' → x = x') := by
  let initial : ℕ × (Token → Option Destination) := (0, fun _ => none)
  let valid : ℕ → (ℕ × (Token → Option Destination)) → Prop :=
    fun t state => state.1 = t ∧ ValidHistory host label admissible t state.2
  let update : ℕ → (ℕ × (Token → Option Destination)) →
      (Token → Option Destination) → (ℕ × (Token → Option Destination)) :=
    fun t state choice =>
      (t + 1, if ht : t < n then assignHost host (⟨t, ht⟩ : Fin n) state.2 choice
        else state.2)
  obtain ⟨path, hzero, hpotential, hvalid, hpath⟩ :=
    FleetPotentialSchedule.exists_adaptive_potential_schedule
      n initial tests W hW
      (fun state : ℕ × (Token → Option Destination) => load state.1 state.2)
      (fun state : ℕ × (Token → Option Destination) => credit state.1 state.2)
      valid
      (show valid 0 initial from ⟨rfl, valid_history_initial host label admissible⟩)
      (fun t state => pool t state.2)
      update
      (fun t state => allowance t state.2)
      (fun t state choice => increment t state.2 choice)
      (by
        intro t ht state hstate hpotential
        rcases hstate with ⟨hclock, hold⟩
        exact havailable t ht state.2 hold
          (by simpa only [initial, hclock] using hpotential))
      (by
        intro t ht state hstate choice hchoice
        rcases hstate with ⟨hclock, hold⟩
        obtain ⟨hcover, hlegal, hinj, hfresh⟩ :=
          hchoices t ht state.2 hold choice hchoice
        have hnext := valid_history_after_step host label admissible
          t ht state.2 choice hold hcover hlegal hinj hfresh
        obtain ⟨hload, hcredit⟩ := haccount t ht state.2 hold choice hchoice
        refine ⟨?_, ?_, ?_⟩
        · change (update t state choice).1 = t + 1 ∧
            ValidHistory host label admissible (t + 1) (update t state choice).2
          refine ⟨rfl, ?_⟩
          simpa only [update, dif_pos ht] using hnext
        · intro i hi
          simpa only [update, dif_pos ht, hclock] using hload i hi
        · intro i hi
          simpa only [update, dif_pos ht, hclock] using hcredit i hi)
  have hfinal : ValidHistory host label admissible n (path n).2 :=
    (hvalid n le_rfl).2
  obtain ⟨dest, hdest, hlegal, hguest, hhost⟩ :=
    total_destinations_of_valid_history host label admissible (path n).2 hfinal
  refine ⟨fun t => (path t).2, dest, ?_, ?_, ?_, ?_, hdest, hlegal, hguest, hhost⟩
  · have hproject := congrArg
      (fun state : ℕ × (Token → Option Destination) => state.2) hzero
    simpa only [initial] using hproject
  · intro t ht
    exact (hvalid t ht).2
  · intro t ht
    have hclock : (path t).1 = t := (hvalid t ht).1
    simpa only [initial, hclock] using hpotential t
  · intro t ht
    obtain ⟨choice, hchoice, hstep⟩ := hpath t ht
    refine ⟨choice, hchoice, ?_⟩
    have hproject := congrArg
      (fun state : ℕ × (Token → Option Destination) => state.2) hstep
    simpa only [update, dif_pos ht] using hproject

end FleetConcreteHistorySchedule
