/-! Literal guards for exact finite H2 credit-prefix accounting. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetCreditPrefixesGuard

theorem credit_prefix_zero_guard {n : ℕ} (allowance : Fin n → ℝ) :
    (∑ u : Fin n, if u.val < (0) then (allowance) u else 0) = 0 := by
  simpa only [FleetCreditPrefixes.creditPrefix, FleetCreditPrefixes.rowAllowance,
    FleetCreditPrefixes.columnAllowance] using
    (_root_.FleetCreditPrefixes.credit_prefix_zero
      allowance)


theorem credit_prefix_step_guard {n : ℕ} (allowance : Fin n → ℝ)
    (t : ℕ) (ht : t < n) :
    (∑ u : Fin n, if u.val < ((t + 1)) then (allowance) u else 0) =
      (∑ u : Fin n, if u.val < (t) then (allowance) u else 0) + allowance (⟨t, ht⟩ : Fin n) := by
  simpa only [FleetCreditPrefixes.creditPrefix, FleetCreditPrefixes.rowAllowance,
    FleetCreditPrefixes.columnAllowance] using
    (_root_.FleetCreditPrefixes.credit_prefix_step
      allowance t ht)


theorem credit_prefix_bounds_guard {n : ℕ} (allowance : Fin n → ℝ)
    (hnonneg : ∀ u, 0 ≤ allowance u) (t : ℕ) :
    0 ≤ (∑ u : Fin n, if u.val < (t) then (allowance) u else 0) ∧
      (∑ u : Fin n, if u.val < (t) then (allowance) u else 0) ≤ ∑ u, allowance u := by
  simpa only [FleetCreditPrefixes.creditPrefix, FleetCreditPrefixes.rowAllowance,
    FleetCreditPrefixes.columnAllowance] using
    (_root_.FleetCreditPrefixes.credit_prefix_bounds
      allowance hnonneg t)


theorem row_credit_prefix_bundle_guard {K Y : Type*} {n : ℕ}
    (D : Fin n → Finset Y) (w : Fin n → K → ℝ) (μ p : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hw : ∀ u k, 0 ≤ w u k)
    (hoverlap : ∀ u v, u ≠ v →
      ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ))
    (hmass : ∀ k, (∑ u, w u k) ≤ p * (n : ℝ) / μ)
    (v : Fin n) (k : K) :
    (∀ u, 0 ≤ (fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0) u) ∧
    (∑ u : Fin n, if u.val < (0) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) = 0 ∧
    (∀ t, 0 ≤ (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) ∧
      (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) ≤
        8 * p ^ 2 * (n : ℝ) / μ ^ 2) ∧
    (∀ t (ht : t < n),
      (∑ u : Fin n, if u.val < ((t + 1)) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) =
        (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) +
          (fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0) (⟨t, ht⟩ : Fin n)) ∧
    (∀ t, v.val ≤ t →
      (∑ u : Fin n, if u.val < ((t + 1)) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) =
        (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0)) := by
  simpa only [FleetCreditPrefixes.creditPrefix, FleetCreditPrefixes.rowAllowance,
    FleetCreditPrefixes.columnAllowance] using
    (_root_.FleetCreditPrefixes.row_credit_prefix_bundle
      D w μ p hμ hp hn hw hoverlap hmass v k)


theorem column_credit_prefix_bundle_guard {K Y : Type*} [Fintype K] {n : ℕ}
    (D : Fin n → Finset Y) (A : K → Finset Y) (w : Fin n → K → ℝ)
    (μ p : ℝ) (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hμOne : μ ≤ 1) (hpQuarter : p ≤ 1 / 4)
    (hw : ∀ u k, 0 ≤ w u k)
    (hincoming : ∀ k, ∀ y ∈ A k,
      (∑ u, if y ∈ D u then w u k else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ)
    (hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k, if y ∈ A k then w v k else 0) ≤
        (1 + p) * μ * (p * (n : ℝ) / 2))
    (v : Fin n) (y : Y) :
    (∀ u, 0 ≤ (fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0) u) ∧
    (∑ u : Fin n, if u.val < (0) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) = 0 ∧
    (∀ t, 0 ≤ (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) ∧
      (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) ≤
        25 * p ^ 2 * (n : ℝ) / μ ^ 2) ∧
    (∀ t (ht : t < n),
      (∑ u : Fin n, if u.val < ((t + 1)) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) =
        (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) +
          (fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0) (⟨t, ht⟩ : Fin n)) ∧
    (∀ t, v.val ≤ t →
      (∑ u : Fin n, if u.val < ((t + 1)) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) =
        (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0)) := by
  simpa only [FleetCreditPrefixes.creditPrefix, FleetCreditPrefixes.rowAllowance,
    FleetCreditPrefixes.columnAllowance] using
    (_root_.FleetCreditPrefixes.column_credit_prefix_bundle
      D A w μ p hμ hp hn hμOne hpQuarter hw hincoming hdegree v y)

end FleetCreditPrefixesGuard

end
