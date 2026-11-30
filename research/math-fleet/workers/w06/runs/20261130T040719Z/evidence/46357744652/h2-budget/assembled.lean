import Mathlib

/-!
Exact numerical load-budget bridge for section 6(B) of H2_MATH_PROOF_AUDIT.md.

The constants are q = mu^4/65536, d = mu^2*p/4096, and
B = mu^2*p*n/256. This source is an isolated UNCOMPILED candidate.
It supplies a strict numerical margin, not a graph schedule or H2 proof.
No sign assumption on credit or scaleLog and no upper bound on mu is needed.
-/

namespace FleetH2Budget

/-- The credit and logarithmic allowances together use strictly less than
49/128 of the deletion budget. All constants are stated explicitly. -/
theorem scalar_load_budget_margin {μ p n credit scaleLog : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hpq : p < μ^4 / 65536)
    (hcredit : credit ≤ 25 * p^2 * n / μ^2)
    (hscale : scaleLog ≤ 3 * μ^2 * p * n / 4096) :
    2 * credit + scaleLog < (49 / 128 : ℝ) * (μ^2 * p * n / 256) ∧
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) < μ^2 * p * n / 256 := by
  have hμ2 : 0 < μ^2 := by positivity
  have hsmall : p * 65536 < μ^4 :=
    (lt_div_iff₀ (show (0 : ℝ) < 65536 by norm_num)).mp hpq
  have hscaled : (p * 65536) * (25 * p * n) < μ^4 * (25 * p * n) :=
    mul_lt_mul_of_pos_right hsmall (by positivity)
  have hcreditBound : 25 * p^2 * n / μ^2 < 25 * μ^2 * p * n / 65536 := by
    apply (div_lt_iff₀ hμ2).2
    nlinarith only [hscaled]
  have hcreditStrict : credit < 25 * μ^2 * p * n / 65536 :=
    hcredit.trans_lt hcreditBound
  have hbudget : 0 < μ^2 * p * n / 256 := by positivity
  constructor
  · nlinarith only [hcreditStrict, hscale]
  · nlinarith only [hbudget]

/-- The logarithmic test-count allowance for every real n at least two. -/
theorem log_two_mul_sq_le_three_log (n : ℝ) (hn : 2 ≤ n) :
    Real.log (2 * n^2) ≤ 3 * Real.log n := by
  have hnpos : 0 < n := by linarith
  have hargpos : 0 < 2 * n^2 := by positivity
  have hcube : 2 * n^2 ≤ n^3 := by
    have h := mul_le_mul_of_nonneg_right hn (sq_nonneg n)
    nlinarith only [h]
  calc
    Real.log (2 * n^2) ≤ Real.log (n^3) := Real.log_le_log hargpos hcube
    _ = 3 * Real.log n := by rw [Real.log_pow] <;> norm_num

/-- Substituting d = mu^2*p/4096 and W = d*n/log n gives a positive scale
and the exact logarithmic allowance used by the scalar budget bridge. -/
theorem logarithmic_scale_bound {μ p n : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (hn : 2 ≤ n) :
    0 < (μ^2 * p / 4096) * n / Real.log n ∧
      ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) ≤
        3 * μ^2 * p * n / 4096 := by
  have hnpos : 0 < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hW : 0 < (μ^2 * p / 4096) * n / Real.log n := by positivity
  refine ⟨hW, ?_⟩
  calc
    ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) ≤
        ((μ^2 * p / 4096) * n / Real.log n) * (3 * Real.log n) :=
      mul_le_mul_of_nonneg_left (log_two_mul_sq_le_three_log n hn) (le_of_lt hW)
    _ = 3 * μ^2 * p * n / 4096 := by
      field_simp [ne_of_gt hlog] <;> ring

/-- The complete strict budget margin after the actual H2 scale substitution.
This is the numerical implication needed before selecting the next local pool. -/
theorem load_budget_margin_of_logarithmic_scale {μ p n credit : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (hn : 2 ≤ n)
    (hpq : p < μ^4 / 65536)
    (hcredit : credit ≤ 25 * p^2 * n / μ^2) :
    2 * credit +
        ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) <
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) ∧
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) < μ^2 * p * n / 256 := by
  exact scalar_load_budget_margin hμ hp (by linarith) hpq hcredit
    (logarithmic_scale_bound hμ hp hn).2

end FleetH2Budget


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



#print axioms _root_.FleetH2Budget.scalar_load_budget_margin
#print axioms _root_.FleetH2BudgetGuard.scalar_load_budget_margin_guard
#print axioms _root_.FleetH2Budget.log_two_mul_sq_le_three_log
#print axioms _root_.FleetH2BudgetGuard.log_two_mul_sq_le_three_log_guard
#print axioms _root_.FleetH2Budget.logarithmic_scale_bound
#print axioms _root_.FleetH2BudgetGuard.logarithmic_scale_bound_guard
#print axioms _root_.FleetH2Budget.load_budget_margin_of_logarithmic_scale
#print axioms _root_.FleetH2BudgetGuard.load_budget_margin_of_logarithmic_scale_guard
