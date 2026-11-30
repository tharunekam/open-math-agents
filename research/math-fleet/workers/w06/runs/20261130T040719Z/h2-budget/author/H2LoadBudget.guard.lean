/-! UNCOMPILED named exact-statement guards. Append after H2LoadBudget.lean. -/

namespace FleetH2BudgetGuard

theorem scalar_load_budget_margin_guard (μ p n credit scaleLog : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hpq : p < μ^4 / 65536)
    (hcredit : credit ≤ 25 * p^2 * n / μ^2)
    (hscale : scaleLog ≤ 3 * μ^2 * p * n / 4096) :
    2 * credit + scaleLog < (49 / 128 : ℝ) * (μ^2 * p * n / 256) ∧
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) < μ^2 * p * n / 256 :=
  _root_.FleetH2Budget.scalar_load_budget_margin hμ hp hn hpq hcredit hscale

theorem log_two_mul_sq_le_three_log_guard (n : ℝ) (hn : 2 ≤ n) :
    Real.log (2 * n^2) ≤ 3 * Real.log n :=
  _root_.FleetH2Budget.log_two_mul_sq_le_three_log n hn

theorem logarithmic_scale_bound_guard (μ p n : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 2 ≤ n) :
    0 < (μ^2 * p / 4096) * n / Real.log n ∧
      ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) ≤
        3 * μ^2 * p * n / 4096 :=
  _root_.FleetH2Budget.logarithmic_scale_bound hμ hp hn

theorem load_budget_margin_of_logarithmic_scale_guard (μ p n credit : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 2 ≤ n)
    (hpq : p < μ^4 / 65536)
    (hcredit : credit ≤ 25 * p^2 * n / μ^2) :
    2 * credit +
        ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) <
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) ∧
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) < μ^2 * p * n / 256 :=
  _root_.FleetH2Budget.load_budget_margin_of_logarithmic_scale hμ hp hn hpq hcredit

end FleetH2BudgetGuard

#print axioms FleetH2Budget.scalar_load_budget_margin
#print axioms FleetH2Budget.log_two_mul_sq_le_three_log
#print axioms FleetH2Budget.logarithmic_scale_bound
#print axioms FleetH2Budget.load_budget_margin_of_logarithmic_scale
#print axioms FleetH2BudgetGuard.scalar_load_budget_margin_guard
#print axioms FleetH2BudgetGuard.log_two_mul_sq_le_three_log_guard
#print axioms FleetH2BudgetGuard.logarithmic_scale_bound_guard
#print axioms FleetH2BudgetGuard.load_budget_margin_of_logarithmic_scale_guard
