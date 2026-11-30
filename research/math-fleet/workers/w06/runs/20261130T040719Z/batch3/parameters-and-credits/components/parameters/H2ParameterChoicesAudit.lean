import Mathlib

/-!
UNCOMPILED explicit numerical parameter instantiation for the H2 helpers.

This supplies q, d, eventual natural-size/logarithm thresholds, the increment
scale bound, and the natural ceiling pool size. It does not construct a
matching schedule or discharge the graph-specific H2 hypotheses.
-/

open Filter

namespace FleetH2Parameters

/-- The exact probability and increment constants, with the small-p bounds
used by the cut, minimum-degree, and column-credit arguments. -/
theorem parameter_choices (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    0 < μ^4 / 65536 ∧
      ∀ p ∈ Set.Ioo 0 (μ^4 / 65536),
        0 < μ^2 * p / 4096 ∧ p ≤ μ / 4096 ∧
          p ≤ (1 / 8 : ℝ) ∧ p ≤ (1 / 4 : ℝ) := by
  have hμ2 : μ^2 ≤ μ := by
    have h := mul_le_mul_of_nonneg_left hμ1 hμ.le
    nlinarith only [h]
  have hμ2one : μ^2 ≤ 1 := hμ2.trans hμ1
  have hμ4two : μ^4 ≤ μ^2 := by
    have h := mul_le_mul_of_nonneg_left hμ2one (sq_nonneg μ)
    nlinarith only [h]
  have hμ4 : μ^4 ≤ μ := hμ4two.trans hμ2
  refine ⟨by positivity, ?_⟩
  intro p hp
  have hp0 : 0 < p := hp.1
  have hpraw : p * 65536 < μ^4 :=
    (lt_div_iff₀ (show (0 : ℝ) < 65536 by norm_num)).mp hp.2
  have hpmu : p ≤ μ / 4096 := by
    nlinarith only [hp0, hpraw, hμ4]
  have hpeight : p ≤ (1 / 8 : ℝ) := by
    nlinarith only [hpraw, hμ4, hμ1]
  have hpfour : p ≤ (1 / 4 : ℝ) := by linarith only [hpeight]
  exact ⟨by positivity, hpmu, hpeight, hpfour⟩

/-- One threshold works for size, positive-degree slack, and the logarithm.
The proof takes a natural integer above the explicit real maximum. -/
theorem eventually_size_and_log_bounds (μ p : ℝ) (hμ : 0 < μ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ 16 ≤ μ * p * (n : ℝ) / 2 ∧
        8 / μ ≤ Real.log (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max (2 : ℝ) (max (32 / (μ * p)) (Real.exp (8 / μ))))
  refine eventually_atTop.mpr ⟨N, ?_⟩
  intro n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmax : max (2 : ℝ) (max (32 / (μ * p)) (Real.exp (8 / μ))) ≤
      (n : ℝ) := (le_of_lt hN).trans hNn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hmax
  have htail : max (32 / (μ * p)) (Real.exp (8 / μ)) ≤ (n : ℝ) :=
    (le_max_right _ _).trans hmax
  have hlinear : 32 / (μ * p) ≤ (n : ℝ) := (le_max_left _ _).trans htail
  have hexp : Real.exp (8 / μ) ≤ (n : ℝ) := (le_max_right _ _).trans htail
  have hsize : 16 ≤ μ * p * (n : ℝ) / 2 := by
    have hprod := (div_le_iff₀ (show 0 < μ * p by positivity)).mp hlinear
    nlinarith only [hprod]
  have hlog : 8 / μ ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (8 / μ)) hexp
    simpa only [Real.log_exp] using h
  exact ⟨by exact_mod_cast hn2, hsize, hlog⟩

/-- The logarithmic threshold makes the actual H2 increment scale positive
and bounds it by the exact small-fiber allowance used in the cut estimate. -/
theorem increment_scale_bounds (μ p n : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hlog : 8 / μ ≤ Real.log n) :
    0 < (μ^2 * p / 4096) * n / Real.log n ∧
      (μ^2 * p / 4096) * n / Real.log n ≤
        μ^3 * (p * n / 2) / 16384 := by
  have hlogpos : 0 < Real.log n :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 8 / μ) hlog
  have hW : 0 < (μ^2 * p / 4096) * n / Real.log n := by positivity
  have hprod : 8 ≤ Real.log n * μ := (div_le_iff₀ hμ).mp hlog
  have hscaled := mul_le_mul_of_nonneg_right hprod
    (show 0 ≤ μ^2 * p * n by positivity)
  refine ⟨hW, ?_⟩
  apply (div_le_iff₀ hlogpos).2
  nlinarith only [hscaled]

/-- The pool degree is a positive natural number with the exact rounded
bounds. Only the displayed product lower bound is needed. -/
theorem natural_ceil_pool_bounds (μ m : ℝ) (hsize : 16 ≤ μ * m) :
    0 < ⌈μ * m / 2⌉₊ ∧
      μ * m / 2 ≤ (⌈μ * m / 2⌉₊ : ℝ) ∧
        (⌈μ * m / 2⌉₊ : ℝ) ≤ 9 * μ * m / 16 := by
  have harg : 0 ≤ μ * m / 2 := by nlinarith only [hsize]
  have hlo := Nat.le_ceil (μ * m / 2)
  have hup := Nat.ceil_lt_add_one harg
  have hpos : (0 : ℝ) < (⌈μ * m / 2⌉₊ : ℝ) := by
    nlinarith only [hsize, hlo]
  refine ⟨by exact_mod_cast hpos, hlo, ?_⟩
  nlinarith only [hsize, hup]

/-- The explicit numerical existential prefix needed to instantiate the H2
helper chain. The equalities pin q and d to the displayed constants. -/
theorem explicit_h2_parameter_prefix (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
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
                9 * μ * (p * (n : ℝ) / 2) / 16 := by
  have hchoices := parameter_choices μ hμ hμ1
  refine ⟨μ^4 / 65536, hchoices.1, rfl, ?_⟩
  intro p hp
  obtain ⟨hd, hpmu, hpeight, hpfour⟩ := hchoices.2 p hp
  refine ⟨μ^2 * p / 4096, hd, rfl, hpmu, hpeight, hpfour, ?_⟩
  filter_upwards [eventually_size_and_log_bounds μ p hμ hp.1] with n hn
  obtain ⟨hn2, hsize, hlog⟩ := hn
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hsize' : 16 ≤ μ * (p * (n : ℝ) / 2) := by
    nlinarith only [hsize]
  obtain ⟨hW, hWupper⟩ := increment_scale_bounds μ p (n : ℝ) hμ hp.1 hnpos hlog
  obtain ⟨hK, hKlower, hKupper⟩ :=
    natural_ceil_pool_bounds μ (p * (n : ℝ) / 2) hsize'
  exact ⟨hn2, hsize', hlog, hW, hWupper, hK, hKlower, hKupper⟩

end FleetH2Parameters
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

#print axioms FleetH2Parameters.parameter_choices
#print axioms FleetH2Parameters.eventually_size_and_log_bounds
#print axioms FleetH2Parameters.increment_scale_bounds
#print axioms FleetH2Parameters.natural_ceil_pool_bounds
#print axioms FleetH2Parameters.explicit_h2_parameter_prefix
#print axioms FleetH2ParametersGuard.parameter_choices_guard
#print axioms FleetH2ParametersGuard.eventually_size_and_log_bounds_guard
#print axioms FleetH2ParametersGuard.increment_scale_bounds_guard
#print axioms FleetH2ParametersGuard.natural_ceil_pool_bounds_guard
#print axioms FleetH2ParametersGuard.explicit_h2_parameter_prefix_guard
