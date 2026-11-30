/-!
UNCOMPILED named guards. Append after LeafTokenReconstruction.lean.
The local-token subtypes and original omitted-leaf domains are expanded here.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetLeafTokensGuard

def host_fiber_equiv_guard {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) :
    {t : Sigma Leaf // host t.1 t.2 = u} ≃
      (Σ k : K, {x : Leaf k // host k x = u}) :=
  _root_.FleetLeafTokens.host_fiber_equiv Leaf host u

def guest_fiber_equiv_guard {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) (k : K) :
    {t : {token : Sigma Leaf // host token.1 token.2 = u} // t.val.1 = k} ≃
      {x : Leaf k // host k x = u} :=
  _root_.FleetLeafTokens.guest_fiber_equiv Leaf host u k

theorem token_fiber_card_data_guard {K H : Type*} [Fintype K]
    (Leaf : K → Type*) [∀ k, Fintype (Leaf k)]
    (host : (k : K) → Leaf k → H) :
    (∀ u, Nat.card {t : Sigma Leaf // host t.1 t.2 = u} =
      ∑ k, Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u k, Nat.card
      {t : {token : Sigma Leaf // host token.1 token.2 = u} // t.val.1 = k} =
      Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u (Q : Finset {t : Sigma Leaf // host t.1 t.2 = u}) k,
      (Q.filter fun t => t.val.1 = k).card ≤
        Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ k (x : Leaf k), 0 < Nat.card {y : Leaf k // host k y = host k x}) :=
  _root_.FleetLeafTokens.token_fiber_card_data Leaf host

theorem reconstruct_embeddings_guard {K H V : Type*} [LinearOrder H]
    (Leaf : K → Type*) (host : (k : K) → Leaf k → H)
    (dest : Sigma Leaf → V) (D : H → Finset V) (A : K → Finset V)
    (hlocal : ∀ u, Function.Injective
      (fun t : {token : Sigma Leaf // host token.1 token.2 = u} => dest t.val))
    (hallowed : ∀ t : Sigma Leaf, dest t ∈ D (host t.1 t.2) ∩ A t.1)
    (hfresh : ∀ k (x y : Leaf k), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : K) → Leaf k ↪ V,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l :=
  _root_.FleetLeafTokens.reconstruct_embeddings
    Leaf host dest D A hlocal hallowed hfresh

theorem h2_token_fibers_guard (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n) :
    let w (u : Fin n) (k : Set.Icc 2 n) :=
      Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
    (∀ u, Nat.card
      {t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u} =
      ∑ k, w u k) ∧
    (∀ u k, Nat.card
      {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
        host token.1 token.2 = u} // t.val.1 = k} = w u k) ∧
    (∀ u (Q : Finset
      {t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u}) k,
      (Q.filter fun t => t.val.1 = k).card ≤ w u k) ∧
    (∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}), 0 < w (host k x) k) :=
  _root_.FleetLeafTokens.h2_token_fibers n C host

theorem h2_output_of_legal_schedule_guard (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (dest : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n)
    (hlocal : ∀ u, Function.Injective
      (fun t : {token : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
        host token.1 token.2 = u} => dest t.val))
    (hallowed : ∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}),
      dest ⟨k, x⟩ ∈ D (host k x) ∩ A k)
    (hfresh : ∀ (k : Set.Icc 2 n) (x y : {v : Fin k // v ∉ C k}), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l :=
  _root_.FleetLeafTokens.h2_output_of_legal_schedule
    n C host D A dest hlocal hallowed hfresh

end FleetLeafTokensGuard


end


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
