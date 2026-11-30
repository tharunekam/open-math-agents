/-! UNCOMPILED literal guards for the explicit H2 numerical parameter prefix. -/

open Filter

namespace FleetH2ParametersGuard

theorem parameter_choices_guard (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    0 < μ^4 / 65536 ∧
      ∀ p ∈ Set.Ioo 0 (μ^4 / 65536),
        0 < μ^2 * p / 4096 ∧ p ≤ μ / 4096 ∧
          p ≤ (1 / 8 : ℝ) ∧ p ≤ (1 / 4 : ℝ) :=
  _root_.FleetH2Parameters.parameter_choices μ hμ hμ1

theorem eventually_size_and_log_bounds_guard (μ p : ℝ) (hμ : 0 < μ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 16 ≤ μ * p * (n : ℝ) / 2 ∧
        8 / μ ≤ Real.log (n : ℝ) :=
  _root_.FleetH2Parameters.eventually_size_and_log_bounds μ p hμ hp

theorem increment_scale_bounds_guard (μ p n : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hlog : 8 / μ ≤ Real.log n) :
    0 < (μ^2 * p / 4096) * n / Real.log n ∧
      (μ^2 * p / 4096) * n / Real.log n ≤
        μ^3 * (p * n / 2) / 16384 :=
  _root_.FleetH2Parameters.increment_scale_bounds μ p n hμ hp hn hlog

theorem natural_ceil_pool_bounds_guard (μ m : ℝ) (hsize : 16 ≤ μ * m) :
    0 < ⌈μ * m / 2⌉₊ ∧
      μ * m / 2 ≤ (⌈μ * m / 2⌉₊ : ℝ) ∧
        (⌈μ * m / 2⌉₊ : ℝ) ≤ 9 * μ * m / 16 :=
  _root_.FleetH2Parameters.natural_ceil_pool_bounds μ m hsize

theorem explicit_h2_parameter_prefix_guard (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    ∃ q : ℝ, 0 < q ∧ q = μ^4 / 65536 ∧
      ∀ p ∈ Set.Ioo 0 q,
        ∃ d : ℝ, 0 < d ∧ d = μ^2 * p / 4096 ∧
          p ≤ μ / 4096 ∧ p ≤ (1 / 8 : ℝ) ∧ p ≤ (1 / 4 : ℝ) ∧
          ∀ᶠ n : ℕ in atTop,
            2 ≤ n ∧ 16 ≤ μ * (p * (n : ℝ) / 2) ∧
              8 / μ ≤ Real.log (n : ℝ) ∧
              0 < d * (n : ℝ) / Real.log (n : ℝ) ∧
              d * (n : ℝ) / Real.log (n : ℝ) ≤
                μ^3 * (p * (n : ℝ) / 2) / 16384 ∧
              0 < ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ ∧
              μ * (p * (n : ℝ) / 2) / 2 ≤
                (⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ : ℝ) ∧
              (⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ : ℝ) ≤
                9 * μ * (p * (n : ℝ) / 2) / 16 :=
  _root_.FleetH2Parameters.explicit_h2_parameter_prefix μ hμ hμ1

end FleetH2ParametersGuard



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

