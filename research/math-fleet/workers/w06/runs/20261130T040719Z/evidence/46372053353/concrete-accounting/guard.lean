/-!
Literal guards for the actual H2 accounting definitions. The local let values
below are explicit formulas, not freely supplied functions or assumptions.
The complete ValidHistory conjunction and initial exponential sum are expanded.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2ConstructionGuard

theorem initial_accounting_guard {Token : Type*} {n : ℕ} (μ p W : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n) :
    let U := fun (history : Token → Option (Fin n)) (v : Fin n) (k : Set.Icc 2 n) =>
      Finset.univ.filter fun y : Fin n => ∃ x, label x = k ∧
        (if host x < v then history x else none) = some y
    let L := fun (history : Token → Option (Fin n))
        (test : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) =>
      match test with
      | Sum.inl (v, k) => ((D v ∩ A k ∩ U history v k).card : ℝ)
      | Sum.inr (v, y) => if y ∈ D v then
          ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ U history v k then (w v k : ℝ) else 0
        else 0
    let a := fun (u : Fin n)
        (test : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) =>
      match test with
      | Sum.inl (v, k) => if u < v then
          (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * ((D u ∩ D v).card : ℝ)
        else 0
      | Sum.inr (v, y) => if u < v ∧ y ∈ D v ∧ y ∈ D u then
          (4 / (μ * p * (n : ℝ))) *
            (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
        else 0
    let C := fun (stage : ℕ)
        (test : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) =>
      ∑ u : Fin n, if u.val < stage then a u test else 0
    (∀ test, L (fun _ : Token => (none : Option (Fin n))) test = 0) ∧
    (∀ test, C 0 test = 0) ∧
    (∑ test : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)),
      Real.exp ((L (fun _ : Token => (none : Option (Fin n))) test - 2 * C 0 test) / W)) =
        (Fintype.card ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)) : ℝ) := by
  dsimp only
  simpa only [FleetH2Construction.load, FleetH2Construction.usedAt,
    FleetH2Construction.credit, FleetH2Construction.allowance, FleetPotential.potential] using
    (_root_.FleetH2Construction.initial_accounting μ p W D A w host label)


theorem load_accounting_step_guard {Token : Type*} {n : ℕ}
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (admissible : Token → Fin n → Prop) (t : ℕ) (ht : t < n)
    (old choice : Token → Option (Fin n))
    (hvalid :
      (∀ x, (∃ y, old x = some y) ↔ (host x).val < t) ∧
      (∀ x y, old x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' → old x = some y → old x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' → old x = some y → old x' = some y → x = x'))
    (hfresh : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
      choice x = some y → old x' = some y → False) :
    let U := fun (history : Token → Option (Fin n)) (v : Fin n) (k : Set.Icc 2 n) =>
      Finset.univ.filter fun y : Fin n => ∃ x, label x = k ∧
        (if host x < v then history x else none) = some y
    let Ch := fun (u : Fin n) (choice : Token → Option (Fin n)) (k : Set.Icc 2 n) =>
      Finset.univ.filter fun y : Fin n => ∃ x,
        label x = k ∧ host x = u ∧ choice x = some y
    let L := fun (history : Token → Option (Fin n))
        (test : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) =>
      match test with
      | Sum.inl (v, k) => ((D v ∩ A k ∩ U history v k).card : ℝ)
      | Sum.inr (v, y) => if y ∈ D v then
          ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ U history v k then (w v k : ℝ) else 0
        else 0
    let inc := fun (u : Fin n) (choice : Token → Option (Fin n))
        (test : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) =>
      match test with
      | Sum.inl (v, k) => if u < v then
          ((D v ∩ A k ∩ Ch u choice k).card : ℝ)
        else 0
      | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
          ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ Ch u choice k then (w v k : ℝ) else 0
        else 0
    ∀ test,
      L (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) test =
        L old test + inc (⟨t, ht⟩ : Fin n) choice test := by
  dsimp only
  have hassign : FleetHostHistory.assignHost host (⟨t, ht⟩ : Fin n) old choice =
      (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) := by
    funext x
    by_cases hx : host x = (⟨t, ht⟩ : Fin n)
    · simp only [FleetHostHistory.assignHost, if_pos hx]
    · simp only [FleetHostHistory.assignHost, if_neg hx]
  have h := _root_.FleetH2Construction.load_accounting_step
    D A w host label admissible t ht old choice hvalid hfresh
  rw [hassign] at h
  simpa only [FleetH2Construction.load, FleetH2Construction.usedAt,
    FleetH2Construction.increment, FleetH2Construction.chosenAt] using h


theorem credit_accounting_step_guard {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (t : ℕ) (ht : t < n) :
    let a := fun (u : Fin n)
        (test : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) =>
      match test with
      | Sum.inl (v, k) => if u < v then
          (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * ((D u ∩ D v).card : ℝ)
        else 0
      | Sum.inr (v, y) => if u < v ∧ y ∈ D v ∧ y ∈ D u then
          (4 / (μ * p * (n : ℝ))) *
            (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
        else 0
    let C := fun (stage : ℕ)
        (test : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) =>
      ∑ u : Fin n, if u.val < stage then a u test else 0
    ∀ test, C (t + 1) test = C t test + a (⟨t, ht⟩ : Fin n) test := by
  dsimp only
  simpa only [FleetH2Construction.credit, FleetH2Construction.allowance] using
    (_root_.FleetH2Construction.credit_accounting_step μ p D A w t ht)


theorem credit_allowance_bounds_guard {n : ℕ} (μ p : ℝ)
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
    let a := fun (u : Fin n)
        (test : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) =>
      match test with
      | Sum.inl (v, k) => if u < v then
          (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * ((D u ∩ D v).card : ℝ)
        else 0
      | Sum.inr (v, y) => if u < v ∧ y ∈ D v ∧ y ∈ D u then
          (4 / (μ * p * (n : ℝ))) *
            (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
        else 0
    let C := fun (stage : ℕ)
        (test : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) =>
      ∑ u : Fin n, if u.val < stage then a u test else 0
    (∀ u test, 0 ≤ a u test) ∧
    (∀ stage test, 0 ≤ C stage test ∧
      C stage test ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2) := by
  dsimp only
  simpa only [FleetH2Construction.credit, FleetH2Construction.allowance] using
    (_root_.FleetH2Construction.credit_allowance_bounds
      μ p D A w hμ hp hn hμOne hpQuarter hoverlap hmass hincoming hdegree)


end FleetH2ConstructionGuard

end
