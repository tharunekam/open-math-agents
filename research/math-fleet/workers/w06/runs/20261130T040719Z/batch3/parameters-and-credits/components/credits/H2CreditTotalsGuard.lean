/-! UNCOMPILED exact named guards. Both credit formulas are literal, including
their zero branches and every eligibility/degree premise. Append after source. -/

open scoped BigOperators Classical

namespace FleetH2CreditsGuard

theorem row_credit_total_le_guard {U K Y : Type*} [Fintype U] [LinearOrder U]
    (D : U → Finset Y) (w : U → K → ℝ) (μ p n : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hw : ∀ u k, 0 ≤ w u k)
    (hoverlap : ∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * n)
    (hmass : ∀ k, (∑ u, w u k) ≤ p * n / μ)
    (v : U) (k : K) :
    (∑ u, if u < v then
      (4 / (μ * p * n)) * w u k * ((D u ∩ D v).card : ℝ) else 0) ≤
      8 * p ^ 2 * n / μ ^ 2 :=
  _root_.FleetH2Credits.row_credit_total_le
    D w μ p n hμ hp hn hw hoverlap hmass v k

theorem column_credit_total_le_guard {U K Y : Type*}
    [Fintype U] [LinearOrder U] [Fintype K]
    (D : U → Finset Y) (A : K → Finset Y) (w : U → K → ℝ)
    (μ p n : ℝ) (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hμOne : μ ≤ 1) (hpQuarter : p ≤ 1 / 4)
    (hw : ∀ u k, 0 ≤ w u k)
    (hincoming : ∀ k, ∀ y ∈ A k,
      (∑ u, if y ∈ D u then w u k else 0) ≤ 10 * p ^ 2 * n / μ)
    (hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k, if y ∈ A k then w v k else 0) ≤
        (1 + p) * μ * (p * n / 2))
    (v : U) (y : Y) :
    (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * n)) *
        (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
      25 * p ^ 2 * n / μ ^ 2 :=
  _root_.FleetH2Credits.column_credit_total_le
    D A w μ p n hμ hp hn hμOne hpQuarter hw hincoming hdegree v y

end FleetH2CreditsGuard

#print axioms FleetH2Credits.row_credit_total_le
#print axioms FleetH2CreditsGuard.row_credit_total_le_guard
#print axioms FleetH2Credits.column_credit_total_le
#print axioms FleetH2CreditsGuard.column_credit_total_le_guard
