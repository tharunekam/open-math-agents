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
