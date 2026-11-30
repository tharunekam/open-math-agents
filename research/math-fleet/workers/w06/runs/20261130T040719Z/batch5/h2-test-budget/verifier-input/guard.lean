open scoped BigOperators Classical

namespace FleetH2TestBudgetGuard

theorem test_card_le_guard (n : ℕ) : Fintype.card (((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) ≤ 2 * n ^ 2 := by
  exact _root_.FleetH2TestBudget.test_card_le n

theorem loads_below_deletion_budget_guard (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hp : 0 < p)
    (hpq : p < μ ^ 4 / 65536)
    (load credit : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)) → ℝ)
    (hcredit : ∀ i, credit i ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2)
    (hpotential :
      (∑ i : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)),
        Real.exp ((load i - 2 * credit i) /
          ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)))) ≤
        (Fintype.card (((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) : ℝ)) :
    ∀ i, load i < μ ^ 2 * (p * (n : ℝ) / 2) / 128 := by
  exact _root_.FleetH2TestBudget.loads_below_deletion_budget n μ p hn hμ hp hpq load credit hcredit hpotential

theorem row_column_losses_below_budget_guard (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hp : 0 < p)
    (hpq : p < μ ^ 4 / 65536)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (used : Fin n → Set.Icc 2 n → Finset (Fin n))
    (credit : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)) → ℝ)
    (hcredit : ∀ i, credit i ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2)
    (hpotential :
      (∑ i : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)),
        Real.exp (((match i with
          | Sum.inl (u, k) => ((D u ∩ A k ∩ used u k).card : ℝ)
          | Sum.inr (u, y) => if y ∈ D u then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0
            else 0) - 2 * credit i) /
          ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)))) ≤
        (Fintype.card (((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) : ℝ)) :
    ∀ u,
      (∀ k, ((D u ∩ A k ∩ used u k).card : ℝ) <
        μ ^ 2 * (p * (n : ℝ) / 2) / 128) ∧
      (∀ y ∈ D u,
        (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0) <
          μ ^ 2 * (p * (n : ℝ) / 2) / 128) := by
  exact _root_.FleetH2TestBudget.row_column_losses_below_budget n μ p hn hμ hp hpq D A w used credit hcredit hpotential

end FleetH2TestBudgetGuard
