/-!
Actual H2 test loads and deterministic credit accounting.
The optional history and selected choice remain concrete token maps. These
definitions do not assume a full schedule or a completed embedding.
This append contains complete proof attempts and has not been compiled.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2Construction

abbrev Test (n : ℕ) := FleetH2TestBudget.Test n

def usedAt {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (old : Token → Option (Fin n)) (v : Fin n) (k : Set.Icc 2 n) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∃ x, label x = k ∧
    (if host x < v then old x else none) = some y

def chosenAt {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (k : Set.Icc 2 n) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y

def load {Token : Type*} {n : ℕ}
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (old : Token → Option (Fin n)) (test : Test n) : ℝ :=
  match test with
  | Sum.inl (v, k) => ((D v ∩ A k ∩ usedAt host label old v k).card : ℝ)
  | Sum.inr (v, y) => if y ∈ D v then
      ∑ k : Set.Icc 2 n,
        if y ∈ A k ∧ y ∈ usedAt host label old v k then (w v k : ℝ) else 0
    else 0

def allowance {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (u : Fin n) (test : Test n) : ℝ :=
  match test with
  | Sum.inl (v, k) => if u < v then
      (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * ((D u ∩ D v).card : ℝ)
    else 0
  | Sum.inr (v, y) => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
    else 0

def credit {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (t : ℕ) (test : Test n) : ℝ :=
  ∑ u : Fin n, if u.val < t then allowance μ p D A w u test else 0

def increment {Token : Type*} {n : ℕ}
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (test : Test n) : ℝ :=
  match test with
  | Sum.inl (v, k) => if u < v then
      ((D v ∩ A k ∩ chosenAt host label u choice k).card : ℝ)
    else 0
  | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
      ∑ k : Set.Icc 2 n,
        if y ∈ A k ∧ y ∈ chosenAt host label u choice k then (w v k : ℝ) else 0
    else 0

private theorem row_allowance_eq {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (u v : Fin n) (k : Set.Icc 2 n) :
    allowance μ p D A w u (Sum.inl (v, k)) =
      FleetCreditPrefixes.rowAllowance D (fun u k => (w u k : ℝ)) μ p v k u := by
  by_cases huv : u < v
  · simp only [allowance, FleetCreditPrefixes.rowAllowance, if_pos huv] <;>
      (apply congrArg (fun c : ℕ => (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * (c : ℝ))
       apply congrArg Finset.card
       apply Finset.ext
       intro z
       simp only [Finset.mem_inter])
  · simp only [allowance, FleetCreditPrefixes.rowAllowance, if_neg huv]

private theorem column_allowance_eq {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (u v y : Fin n) :
    allowance μ p D A w u (Sum.inr (v, y)) =
      FleetCreditPrefixes.columnAllowance D A (fun u k => (w u k : ℝ)) μ p v y u := by
  by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
  · simp only [allowance, FleetCreditPrefixes.columnAllowance, if_pos hactive] <;>
      (apply congrArg (fun r : ℝ => (4 / (μ * p * (n : ℝ))) * r)
       apply Finset.sum_congr rfl
       intro k hk
       by_cases hA : y ∈ A k
       · simp only [if_pos hA]
       · simp only [if_neg hA])
  · simp only [allowance, FleetCreditPrefixes.columnAllowance, if_neg hactive]

private theorem row_credit_eq {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (v : Fin n) (k : Set.Icc 2 n) (t : ℕ) :
    credit μ p D A w t (Sum.inl (v, k)) =
      FleetCreditPrefixes.creditPrefix
        (FleetCreditPrefixes.rowAllowance D (fun u k => (w u k : ℝ)) μ p v k) t := by
  unfold credit FleetCreditPrefixes.creditPrefix
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hut : u.val < t
  · simp only [if_pos hut]
    exact row_allowance_eq μ p D A w u v k
  · simp only [if_neg hut]

private theorem column_credit_eq {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (v y : Fin n) (t : ℕ) :
    credit μ p D A w t (Sum.inr (v, y)) =
      FleetCreditPrefixes.creditPrefix
        (FleetCreditPrefixes.columnAllowance D A (fun u k => (w u k : ℝ)) μ p v y) t := by
  unfold credit FleetCreditPrefixes.creditPrefix
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hut : u.val < t
  · simp only [if_pos hut]
    exact column_allowance_eq μ p D A w u v y
  · simp only [if_neg hut]

theorem initial_accounting {Token : Type*} {n : ℕ} (μ p W : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n) :
    (∀ test, load D A w host label (fun _ => none) test = 0) ∧
    (∀ test, credit μ p D A w 0 test = 0) ∧
    FleetPotential.potential (Finset.univ : Finset (Test n)) W
      (load D A w host label (fun _ => none)) (credit μ p D A w 0) =
        (Fintype.card (Test n) : ℝ) := by
  have hempty (v : Fin n) (k : Set.Icc 2 n) :
      usedAt host label (fun _ => none) v k = ∅ := by
    simpa only [usedAt, ite_self] using
      (FleetH2HistoryLoads.empty_frozen_used host label v k)
  have hload : ∀ test, load D A w host label (fun _ => none) test = 0 := by
    intro test
    cases test with
    | inl pair =>
      rcases pair with ⟨v, k⟩
      simp only [load, hempty, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
    | inr pair =>
      rcases pair with ⟨v, y⟩
      by_cases hy : y ∈ D v
      · simp only [load, if_pos hy]
        apply Finset.sum_eq_zero
        intro k hk
        simp only [hempty, Finset.not_mem_empty, and_false, if_false]
      · simp only [load, if_neg hy]
  have hcredit : ∀ test, credit μ p D A w 0 test = 0 := by
    intro test
    simp [credit]
  refine ⟨hload, hcredit, ?_⟩
  simp [FleetPotential.potential, hload, hcredit]

theorem load_accounting_step {Token : Type*} {n : ℕ}
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (admissible : Token → Fin n → Prop) (t : ℕ) (ht : t < n)
    (old choice : Token → Option (Fin n))
    (hvalid : FleetConcreteHistorySchedule.ValidHistory host label admissible t old)
    (hfresh : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ∀ test,
      load D A w host label (FleetHostHistory.assignHost host (⟨t, ht⟩ : Fin n) old choice) test =
        load D A w host label old test +
          increment D A w host label (⟨t, ht⟩ : Fin n) choice test := by
  have hdomain : ∀ x, (∃ y, old x = some y) ↔ host x < (⟨t, ht⟩ : Fin n) := by
    intro x
    exact hvalid.1 x
  have hunassigned :=
    (FleetH2HistoryLoads.current_history_is_frozen host (⟨t, ht⟩ : Fin n) old hdomain).2
  have hassign : FleetHostHistory.assignHost host (⟨t, ht⟩ : Fin n) old choice =
      (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) := by
    funext x
    by_cases hx : host x = (⟨t, ht⟩ : Fin n)
    · simp only [FleetHostHistory.assignHost, if_pos hx]
    · simp only [FleetHostHistory.assignHost, if_neg hx]
  intro test
  rw [hassign]
  cases test with
  | inl pair =>
    rcases pair with ⟨v, k⟩
    simpa only [load, increment, usedAt, chosenAt] using
      (FleetH2HistoryLoads.row_loss_increment
        host label (⟨t, ht⟩ : Fin n) v old choice k D A hunassigned hfresh)
  | inr pair =>
    rcases pair with ⟨v, y⟩
    simpa only [load, increment, usedAt, chosenAt] using
      (FleetH2HistoryLoads.column_loss_increment
        host label (⟨t, ht⟩ : Fin n) v y old choice D A w hunassigned hfresh)

theorem credit_accounting_step {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (t : ℕ) (ht : t < n) :
    ∀ test, credit μ p D A w (t + 1) test =
      credit μ p D A w t test + allowance μ p D A w (⟨t, ht⟩ : Fin n) test := by
  intro test
  simpa only [credit, FleetCreditPrefixes.creditPrefix] using
    (FleetCreditPrefixes.credit_prefix_step
      (fun u => allowance μ p D A w u test) t ht)

theorem credit_allowance_bounds {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hμOne : μ ≤ 1) (hpQuarter : p ≤ 1 / 4)
    (hoverlap : ∀ u v, u ≠ v →
      ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ))
    (hmass : ∀ k, (∑ u, (w u k : ℝ)) ≤ p * (n : ℝ) / μ)
    (hincoming : ∀ k, ∀ y ∈ A k,
      (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ)
    (hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) else 0) ≤
        (1 + p) * μ * (p * (n : ℝ) / 2)) :
    (∀ u test, 0 ≤ allowance μ p D A w u test) ∧
    (∀ t test, 0 ≤ credit μ p D A w t test ∧
      credit μ p D A w t test ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2) := by
  let wR : Fin n → Set.Icc 2 n → ℝ := fun u k => (w u k : ℝ)
  have hwR : ∀ u k, 0 ≤ wR u k := by
    intro u k
    dsimp [wR]
    positivity
  have hrow (v : Fin n) (k : Set.Icc 2 n) :=
    FleetCreditPrefixes.row_credit_prefix_bundle
      D wR μ p hμ hp hn hwR
      (by
        intro u v huv
        convert hoverlap u v huv using 1 <;>
          (apply congrArg (fun c : ℕ => (c : ℝ))
           apply congrArg Finset.card
           apply Finset.ext
           intro y
           simp only [Finset.mem_inter]))
      hmass v k
  have hcolumn (v y : Fin n) :=
    FleetCreditPrefixes.column_credit_prefix_bundle
      D A wR μ p hμ hp hn hμOne hpQuarter hwR
      (by
        intro k y hy
        convert hincoming k y hy using 1 <;>
          (apply Finset.sum_congr rfl
           intro u hu
           by_cases hD : y ∈ D u
           · simp only [wR, if_pos hD]
           · simp only [if_neg hD]))
      (by
        intro v y hy
        convert hdegree v y hy using 1 <;>
          (apply Finset.sum_congr rfl
           intro k hk
           by_cases hA : y ∈ A k
           · simp only [wR, if_pos hA]
           · simp only [if_neg hA]))
      v y
  have hEightTwentyFive : 8 * p ^ 2 * (n : ℝ) / μ ^ 2 ≤
      25 * p ^ 2 * (n : ℝ) / μ ^ 2 := by
    have hnonneg : 0 ≤ p ^ 2 * (n : ℝ) / μ ^ 2 := by positivity
    nlinarith only [hnonneg]
  constructor
  · intro u test
    cases test with
    | inl pair =>
      rcases pair with ⟨v, k⟩
      rw [row_allowance_eq]
      exact (hrow v k).1 u
    | inr pair =>
      rcases pair with ⟨v, y⟩
      rw [column_allowance_eq]
      exact (hcolumn v y).1 u
  · intro t test
    cases test with
    | inl pair =>
      rcases pair with ⟨v, k⟩
      rw [row_credit_eq]
      have hbound := (hrow v k).2.2.1 t
      exact ⟨hbound.1, hbound.2.trans hEightTwentyFive⟩
    | inr pair =>
      rcases pair with ⟨v, y⟩
      rw [column_credit_eq]
      exact (hcolumn v y).2.2.1 t

end FleetH2Construction

end
