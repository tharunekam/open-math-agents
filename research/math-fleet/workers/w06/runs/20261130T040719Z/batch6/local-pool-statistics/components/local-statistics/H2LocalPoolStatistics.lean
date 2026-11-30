import Mathlib

/-!
UNCOMPILED aggregate damage bounds from a finite pool of bijections.

The multiplicity hypothesis is exactly the endpoint-pair bound returned by
FleetFactorBridge.exists_matching_pool_of_cut. No independence is assumed.
Eligibility is retained in the grouped column bounds, for the H9 interface.
This file supplies neither the pool nor a complete chronological schedule.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetMatchingDamage

private theorem indicator_sum_nat {Z : Type*}
    (S : Finset Z) (predicate : Z → Prop) [DecidablePred predicate] :
    (∑ z ∈ S, if predicate z then (1 : ℕ) else 0) =
      (S.filter predicate).card := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem weighted_indicator_sum {Z : Type*}
    (S : Finset Z) (predicate : Z → Prop) (weight : ℝ) :
    (∑ z ∈ S, if predicate z then weight else 0) =
      ((S.filter predicate).card : ℝ) * weight := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]

private theorem options_sending_into_le {X Y : Type*}
    (P : Finset (X ≃ Y)) (R : Finset Y) (x : X)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1) :
    (P.filter fun f => f x ∈ R).card ≤ R.card := by
  classical
  let Q := P.filter fun f => f x ∈ R
  have hinj : Set.InjOn (fun f : X ≃ Y => f x) Q := by
    intro f hf g hg hfg
    have hfP : f ∈ P := (Finset.mem_filter.mp hf).1
    have hgP : g ∈ P := (Finset.mem_filter.mp hg).1
    exact (Finset.card_le_one.mp (hsparse x (f x))) f
      (Finset.mem_filter.mpr ⟨hfP, rfl⟩) g
      (Finset.mem_filter.mpr ⟨hgP, hfg.symm⟩)
  have hsubset : Q.image (fun f : X ≃ Y => f x) ⊆ R := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hf).2
  change Q.card ≤ R.card
  calc
    Q.card = (Q.image (fun f : X ≃ Y => f x)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ R.card := Finset.card_le_card hsubset

private theorem total_le_card_mul_credit {Option : Type*}
    (P : Finset Option) (hP : P.Nonempty) (total bound β : ℝ)
    (hbound : 0 ≤ bound) (htotal : total ≤ bound)
    (hβ : 1 / (P.card : ℝ) ≤ β) :
    total ≤ (P.card : ℝ) * (β * bound) := by
  have hcard : 0 < (P.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hP
  have hscaled : 1 ≤ β * (P.card : ℝ) := (div_le_iff₀ hcard).mp hβ
  calc
    total ≤ bound := htotal
    _ ≤ (β * (P.card : ℝ)) * bound := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hscaled hbound
    _ = (P.card : ℝ) * (β * bound) := by ring

/-- Sum the exact row-label damage over every pool member. Each fixed token
can be sent to each destination by at most one member of the pool. -/
theorem row_damage_sum_le {X Y K : Type*}
    (P : Finset (X ≃ Y)) (S : Finset X) (label : X → K) (k : K)
    (R : Finset Y)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1) :
    (∑ f ∈ P, (S.filter fun x => label x = k ∧ f x ∈ R).card) ≤
      (S.filter fun x => label x = k).card * R.card := by
  classical
  let F := S.filter fun x => label x = k
  have hfilter (f : X ≃ Y) :
      (S.filter fun x => label x = k ∧ f x ∈ R) =
        F.filter (fun x => f x ∈ R) := by
    ext x
    simp only [F, Finset.mem_filter, and_assoc]
  calc
    (∑ f ∈ P, (S.filter fun x => label x = k ∧ f x ∈ R).card) =
        ∑ f ∈ P, ∑ x ∈ F, if f x ∈ R then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [hfilter]
      exact (indicator_sum_nat F (fun x => f x ∈ R)).symm
    _ = ∑ x ∈ F, ∑ f ∈ P, if f x ∈ R then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _x ∈ F, R.card := by
      apply Finset.sum_le_sum
      intro x hx
      rw [indicator_sum_nat]
      exact options_sending_into_le P R x hsparse
    _ = (S.filter fun x => label x = k).card * R.card := by
      simp [Finset.sum_const, nsmul_eq_mul, F]

/-- Row-damage form of the potential theorem's finite-average premise.
The bound β can be any upper bound on the reciprocal pool cardinality. -/
theorem row_damage_credit_bound {X Y K : Type*}
    (P : Finset (X ≃ Y)) (hP : P.Nonempty)
    (S : Finset X) (label : X → K) (k : K) (R : Finset Y) (β : ℝ)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hβ : 1 / (P.card : ℝ) ≤ β) :
    (∑ f ∈ P, ((S.filter fun x => label x = k ∧ f x ∈ R).card : ℝ)) ≤
      (P.card : ℝ) *
        (β * (((S.filter fun x => label x = k).card : ℝ) * (R.card : ℝ))) := by
  have htotal :
      (∑ f ∈ P, ((S.filter fun x => label x = k ∧ f x ∈ R).card : ℝ)) ≤
        ((S.filter fun x => label x = k).card : ℝ) * (R.card : ℝ) := by
    exact_mod_cast row_damage_sum_le P S label k R hsparse
  exact total_le_card_mul_credit P hP _ _ β (by positivity) htotal hβ

/-- Aggregate weighted column damage. Nonnegative label weights permit
multiplying the endpoint-pair multiplicity bound by each token's weight. -/
theorem weighted_column_damage_sum_le {X Y K : Type*}
    (P : Finset (X ≃ Y)) (S : Finset X) (label : X → K)
    (weight : K → ℝ) (y : Y)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hweight : ∀ k, 0 ≤ weight k) :
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) ≤
      ∑ x ∈ S, weight (label x) := by
  classical
  calc
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) =
        ∑ x ∈ S, ∑ f ∈ P, if f x = y then weight (label x) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ x ∈ S, weight (label x) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [weighted_indicator_sum]
      have hcount : ((P.filter fun f => f x = y).card : ℝ) ≤ 1 := by
        exact_mod_cast hsparse x y
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hcount (hweight (label x))

/-- For one bijection on the full token type, the column expression is
exactly the weight of the unique token sent to y. -/
theorem column_damage_eq_preimage_weight {X Y K : Type*} [Fintype X]
    (f : X ≃ Y) (label : X → K) (weight : K → ℝ) (y : Y) :
    (∑ x : X, if f x = y then weight (label x) else 0) =
      weight (label (f.symm y)) := by
  classical
  calc
    (∑ x : X, if f x = y then weight (label x) else 0) =
        (if f (f.symm y) = y then weight (label (f.symm y)) else 0) := by
      apply Finset.sum_eq_single_of_mem (f.symm y) (Finset.mem_univ _)
      intro x hx hne
      have hxy : f x ≠ y := by
        intro h
        exact hne (f.injective (h.trans (f.apply_symm_apply y).symm))
      simp only [if_neg hxy]
    _ = weight (label (f.symm y)) := by simp

/-- Exact finite label grouping, with the label-cover hypothesis explicit.
No sign assumption is needed for this identity. -/
theorem sum_label_weights_eq_sum_fibers {X K : Type*}
    (S : Finset X) (labels : Finset K) (label : X → K) (weight : K → ℝ)
    (hcover : ∀ x ∈ S, label x ∈ labels) :
    (∑ x ∈ S, weight (label x)) =
      ∑ k ∈ labels, ((S.filter fun x => label x = k).card : ℝ) * weight k := by
  classical
  symm
  calc
    (∑ k ∈ labels, ((S.filter fun x => label x = k).card : ℝ) * weight k) =
        ∑ k ∈ labels, ∑ x ∈ S, if label x = k then weight k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (weighted_indicator_sum S (fun x => label x = k) (weight k)).symm
    _ = ∑ x ∈ S, ∑ k ∈ labels, if label x = k then weight k else 0 :=
      Finset.sum_comm
    _ = ∑ x ∈ S, weight (label x) := by
      apply Finset.sum_congr rfl
      intro x hx
      calc
        (∑ k ∈ labels, if label x = k then weight k else 0) =
            (if label x = label x then weight (label x) else 0) := by
          apply Finset.sum_eq_single_of_mem (label x) (hcover x hx)
          intro k hk hne
          simp only [if_neg (Ne.symm hne)]
        _ = weight (label x) := by simp

/-- Eligibility-preserving column bound. In the H2 application eligibility
is y in A_k, so only the label terms satisfying H9's premise remain. -/
theorem eligible_weighted_column_damage_sum_le {X Y K : Type*}
    (P : Finset (X ≃ Y)) (S : Finset X) (labels : Finset K)
    (label : X → K) (weight : K → ℝ) (eligible : K → Prop) (y : Y)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hweight : ∀ k, 0 ≤ weight k)
    (hcover : ∀ x ∈ S, label x ∈ labels)
    (hlegal : ∀ f ∈ P, ∀ x ∈ S, f x = y → eligible (label x)) :
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) ≤
      ∑ k ∈ labels, if eligible k then
        ((S.filter fun x => label x = k).card : ℝ) * weight k else 0 := by
  classical
  let masked : K → ℝ := fun k => if eligible k then weight k else 0
  have hmasked (k : K) : 0 ≤ masked k := by
    by_cases hk : eligible k
    · simpa only [masked, if_pos hk] using hweight k
    · simp only [masked, if_neg hk, le_refl]
  have hreplace :
      (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) =
        ∑ f ∈ P, ∑ x ∈ S, if f x = y then masked (label x) else 0 := by
    apply Finset.sum_congr rfl
    intro f hf
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxy : f x = y
    · simp only [if_pos hxy, masked, if_pos (hlegal f hf x hx hxy)]
    · simp only [if_neg hxy]
  calc
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) =
        ∑ f ∈ P, ∑ x ∈ S, if f x = y then masked (label x) else 0 := hreplace
    _ ≤ ∑ x ∈ S, masked (label x) :=
      weighted_column_damage_sum_le P S label masked y hsparse hmasked
    _ = ∑ k ∈ labels, ((S.filter fun x => label x = k).card : ℝ) * masked k :=
      sum_label_weights_eq_sum_fibers S labels label masked hcover
    _ = ∑ k ∈ labels, if eligible k then
          ((S.filter fun x => label x = k).card : ℝ) * weight k else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases helig : eligible k
      · simp only [masked, if_pos helig]
      · simp only [masked, if_neg helig, mul_zero]

/-- The eligibility-preserving column premise for finite potential averaging.
No probability space or independence assertion is introduced. -/
theorem eligible_weighted_column_credit_bound {X Y K : Type*}
    (P : Finset (X ≃ Y)) (hP : P.Nonempty)
    (S : Finset X) (labels : Finset K) (label : X → K)
    (weight : K → ℝ) (eligible : K → Prop) (y : Y) (β : ℝ)
    (hsparse : ∀ x y, (P.filter fun f => f x = y).card ≤ 1)
    (hweight : ∀ k, 0 ≤ weight k)
    (hcover : ∀ x ∈ S, label x ∈ labels)
    (hlegal : ∀ f ∈ P, ∀ x ∈ S, f x = y → eligible (label x))
    (hβ : 1 / (P.card : ℝ) ≤ β) :
    (∑ f ∈ P, ∑ x ∈ S, if f x = y then weight (label x) else 0) ≤
      (P.card : ℝ) * (β *
        (∑ k ∈ labels, if eligible k then
          ((S.filter fun x => label x = k).card : ℝ) * weight k else 0)) := by
  have hbound : 0 ≤
      ∑ k ∈ labels, if eligible k then
        ((S.filter fun x => label x = k).card : ℝ) * weight k else 0 := by
    apply Finset.sum_nonneg
    intro k hk
    by_cases helig : eligible k
    · simp only [if_pos helig]
      exact mul_nonneg (Nat.cast_nonneg _) (hweight k)
    · simp only [if_neg helig, le_refl]
  have htotal := eligible_weighted_column_damage_sum_le
    P S labels label weight eligible y hsparse hweight hcover hlegal
  exact total_le_card_mul_credit P hP _ _ β hbound htotal hβ

end FleetMatchingDamage

end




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



/-!
UNCOMPILED across-host deterministic credit totals for the H2 potential.
The literal summands freeze at u >= v. Column credit is also zero outside
D v and D u, and eligibility y in A k is retained before invoking H9.
This file does not construct a legal schedule or prove the full H2 target.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2Credits

/-- Frozen row credits have total at most 8*p^2*n/mu^2. The overlap estimate
is only used for distinct hosts, because active credits require u < v. -/
theorem row_credit_total_le {U K Y : Type*} [Fintype U] [LinearOrder U]
    (D : U → Finset Y) (w : U → K → ℝ) (μ p n : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hw : ∀ u k, 0 ≤ w u k)
    (hoverlap : ∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * n)
    (hmass : ∀ k, (∑ u, w u k) ≤ p * n / μ)
    (v : U) (k : K) :
    (∑ u, if u < v then
      (4 / (μ * p * n)) * w u k * ((D u ∩ D v).card : ℝ) else 0) ≤
      8 * p ^ 2 * n / μ ^ 2 := by
  classical
  let β : ℝ := 4 / (μ * p * n)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hcoefficient : 0 ≤ β * (2 * p ^ 2 * n) := by positivity
  change (∑ u, if u < v then β * w u k * ((D u ∩ D v).card : ℝ) else 0) ≤
    8 * p ^ 2 * n / μ ^ 2
  calc
    (∑ u, if u < v then β * w u k * ((D u ∩ D v).card : ℝ) else 0) ≤
        ∑ u, β * w u k * (2 * p ^ 2 * n) := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases huv : u < v
      · simp only [if_pos huv]
        exact mul_le_mul_of_nonneg_left (hoverlap u v (ne_of_lt huv))
          (mul_nonneg hβ (hw u k))
      · simp only [if_neg huv]
        exact mul_nonneg (mul_nonneg hβ (hw u k)) (by positivity)
    _ = (β * (2 * p ^ 2 * n)) * (∑ u, w u k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ ≤ (β * (2 * p ^ 2 * n)) * (p * n / μ) :=
      mul_le_mul_of_nonneg_left (hmass k) hcoefficient
    _ = 8 * p ^ 2 * n / μ ^ 2 := by
      dsimp [β]
      field_simp [ne_of_gt hμ, ne_of_gt hp, ne_of_gt hn] <;> ring

/-- Frozen weighted column credits total at most 25*p^2*n/mu^2.
H9 remains conditional on y in A k, and the right-degree estimate remains
conditional on y in D v. The conclusion holds for every y, with zero credit
when y is outside D v. -/
theorem column_credit_total_le {U K Y : Type*}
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
      25 * p ^ 2 * n / μ ^ 2 := by
  classical
  let β : ℝ := 4 / (μ * p * n)
  let C : ℝ := 10 * p ^ 2 * n / μ
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
    β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
      25 * p ^ 2 * n / μ ^ 2
  by_cases hy : y ∈ D v
  · have hterm_nonneg (u : U) :
        0 ≤ ∑ k, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0 := by
      apply Finset.sum_nonneg
      intro k hk
      by_cases hA : y ∈ A k
      · simp only [if_pos hA]
        apply mul_nonneg (hw v k)
        by_cases hD : y ∈ D u
        · simpa only [if_pos hD] using hw u k
        · simp only [if_neg hD, le_refl]
      · simp only [if_neg hA, le_refl]
    have hremove (u : U) :
        (if u < v ∧ y ∈ D v ∧ y ∈ D u then
          β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
        β * (∑ k, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) := by
      by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
      · simp only [if_pos hactive, if_pos hactive.2.2, le_refl]
      · simp only [if_neg hactive]
        exact mul_nonneg hβ (hterm_nonneg u)
    have hgroup (k : K) :
        (∑ u, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) =
        if y ∈ A k then
          w v k * (∑ u, if y ∈ D u then w u k else 0) else 0 := by
      by_cases hA : y ∈ A k
      · simp only [if_pos hA, Finset.mul_sum]
      · simp only [if_neg hA, Finset.sum_const_zero]
    have hincoming_scaled :
        (∑ k, if y ∈ A k then
          w v k * (∑ u, if y ∈ D u then w u k else 0) else 0) ≤
        ∑ k, if y ∈ A k then w v k * C else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hA : y ∈ A k
      · simp only [if_pos hA]
        exact mul_le_mul_of_nonneg_left (hincoming k y hA) (hw v k)
      · simp only [if_neg hA, le_refl]
    have hlabels : (∑ k, if y ∈ A k then w v k * C else 0) =
        C * (∑ k, if y ∈ A k then w v k else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hA : y ∈ A k
      · simp only [if_pos hA]
        exact mul_comm _ _
      · simp only [if_neg hA, mul_zero]
    have hfactor : 20 * (1 + p) ≤ 25 := by linarith only [hpQuarter]
    have hmuFactor := mul_le_mul_of_nonneg_left hμOne
      (show 0 ≤ 20 * (1 + p) by positivity)
    have hcoef : 20 * (1 + p) * μ ≤ 25 := by
      nlinarith only [hfactor, hmuFactor]
    have hscaled := mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ p ^ 2 * n by positivity)
    have hfinal : 20 * (1 + p) * p ^ 2 * n / μ ≤
        25 * p ^ 2 * n / μ ^ 2 := by
      apply (le_div_iff₀ (show 0 < μ ^ 2 by positivity)).2
      calc
        (20 * (1 + p) * p ^ 2 * n / μ) * μ ^ 2 =
            20 * (1 + p) * μ * p ^ 2 * n := by
          field_simp [ne_of_gt hμ] <;> ring
        _ ≤ 25 * p ^ 2 * n := by nlinarith only [hscaled]
    calc
      (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
        β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
          ∑ u, β * (∑ k, if y ∈ A k then
            w v k * (if y ∈ D u then w u k else 0) else 0) :=
        Finset.sum_le_sum (fun u hu => hremove u)
      _ = β * (∑ u, ∑ k, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) := by
        rw [Finset.mul_sum]
      _ = β * (∑ k, ∑ u, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) := by
        rw [Finset.sum_comm]
      _ = β * (∑ k, if y ∈ A k then
          w v k * (∑ u, if y ∈ D u then w u k else 0) else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        exact hgroup k
      _ ≤ β * (∑ k, if y ∈ A k then w v k * C else 0) :=
        mul_le_mul_of_nonneg_left hincoming_scaled hβ
      _ = β * (C * (∑ k, if y ∈ A k then w v k else 0)) := by rw [hlabels]
      _ ≤ β * (C * ((1 + p) * μ * (p * n / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hdegree v y hy) hC) hβ
      _ = 20 * (1 + p) * p ^ 2 * n / μ := by
        dsimp [β, C]
        field_simp [ne_of_gt hμ, ne_of_gt hp, ne_of_gt hn] <;> ring
      _ ≤ 25 * p ^ 2 * n / μ ^ 2 := hfinal
  · calc
      (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
        β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        exact if_neg (fun hactive => hy hactive.2.1)
      _ ≤ 25 * p ^ 2 * n / μ ^ 2 := by positivity

end FleetH2Credits

end



/-!
UNCOMPILED complementary helpers for the actual omitted-leaf domain in
Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2.

The cardinality bridge identifies the source's Nat.card weights. The
reconstruction bridge starts from explicit completed-schedule outputs;
it does not assert that such a schedule exists or that H2 is proved.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetLeafTokens

abbrev AtHost {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) :=
  {t : Sigma Leaf // host t.1 t.2 = u}

/-- Host-local tokens are exactly the dependent sum of the original leaf
fibers at that host. No replacement or copying of the leaf domain occurs. -/
def host_fiber_equiv {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) :
    AtHost Leaf host u ≃ (Σ k : K, {x : Leaf k // host k x = u}) where
  toFun t := ⟨t.val.1, ⟨t.val.2, t.property⟩⟩
  invFun t := ⟨⟨t.1, t.2.val⟩, t.2.property⟩
  left_inv := by
    rintro ⟨⟨k, x⟩, hx⟩
    rfl
  right_inv := by
    rintro ⟨k, ⟨x, hx⟩⟩
    rfl

/-- Restricting host-local tokens to one guest recovers that guest's exact
original omitted-leaf host fiber. -/
def guest_fiber_equiv {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) (k : K) :
    {t : AtHost Leaf host u // t.val.1 = k} ≃
      {x : Leaf k // host k x = u} where
  toFun := by
    rintro ⟨⟨⟨l, x⟩, hx⟩, hl⟩
    change l = k at hl
    subst l
    exact ⟨x, hx⟩
  invFun x := ⟨⟨⟨k, x.val⟩, x.property⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨l, x⟩, hx⟩, hl⟩
    change l = k at hl
    subst l
    rfl
  right_inv := by
    rintro ⟨x, hx⟩
    rfl

/-- Total token counts, exact guest fibers, subset fiber bounds, and positive
weight from an actual token. These are the four source-facing count facts. -/
theorem token_fiber_card_data {K H : Type*} [Fintype K]
    (Leaf : K → Type*) [∀ k, Fintype (Leaf k)]
    (host : (k : K) → Leaf k → H) :
    (∀ u, Nat.card (AtHost Leaf host u) =
      ∑ k, Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u k, Nat.card {t : AtHost Leaf host u // t.val.1 = k} =
      Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u (Q : Finset (AtHost Leaf host u)) k,
      (Q.filter fun t => t.val.1 = k).card ≤
        Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ k (x : Leaf k), 0 < Nat.card {y : Leaf k // host k y = host k x}) := by
  classical
  have htotal (u : H) : Nat.card (AtHost Leaf host u) =
      ∑ k, Nat.card {x : Leaf k // host k x = u} := by
    rw [Nat.card_congr (host_fiber_equiv Leaf host u)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hguest (u : H) (k : K) :
      Nat.card {t : AtHost Leaf host u // t.val.1 = k} =
        Nat.card {x : Leaf k // host k x = u} :=
    Nat.card_congr (guest_fiber_equiv Leaf host u k)
  have hsubset (u : H) (Q : Finset (AtHost Leaf host u)) (k : K) :
      (Q.filter fun t => t.val.1 = k).card ≤
        Nat.card {x : Leaf k // host k x = u} := by
    have hsub : Q.filter (fun t => t.val.1 = k) ⊆
        (Finset.univ : Finset (AtHost Leaf host u)).filter (fun t => t.val.1 = k) := by
      intro t ht
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2⟩
    have hc := Finset.card_le_card hsub
    have hfull :
        ((Finset.univ : Finset (AtHost Leaf host u)).filter
          (fun t => t.val.1 = k)).card =
        Nat.card {t : AtHost Leaf host u // t.val.1 = k} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hfull, hguest u k] at hc
    exact hc
  have hpositive (k : K) (x : Leaf k) :
      0 < Nat.card {y : Leaf k // host k y = host k x} := by
    letI : Nonempty {y : Leaf k // host k y = host k x} := ⟨⟨x, rfl⟩⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  exact ⟨htotal, hguest, hsubset, hpositive⟩

/-- Reconstruct guest embeddings from a completed legal schedule. Local
injectivity handles equal hosts; chronological freshness handles unequal
hosts. The same local injectivity gives the required guest-label implication. -/
theorem reconstruct_embeddings {K H V : Type*} [LinearOrder H]
    (Leaf : K → Type*) (host : (k : K) → Leaf k → H)
    (dest : Sigma Leaf → V) (D : H → Finset V) (A : K → Finset V)
    (hlocal : ∀ u,
      Function.Injective (fun t : AtHost Leaf host u => dest t.val))
    (hallowed : ∀ t : Sigma Leaf, dest t ∈ D (host t.1 t.2) ∩ A t.1)
    (hfresh : ∀ k (x y : Leaf k), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : K) → Leaf k ↪ V,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  classical
  have equal_of_host_and_dest (t t' : Sigma Leaf)
      (hh : host t.1 t.2 = host t'.1 t'.2) (hd : dest t = dest t') : t = t' := by
    have he : (⟨t, rfl⟩ : AtHost Leaf host (host t.1 t.2)) =
        ⟨t', hh.symm⟩ := hlocal (host t.1 t.2) hd
    exact congrArg Subtype.val he
  have hinjective (k : K) : Function.Injective (fun x : Leaf k => dest ⟨k, x⟩) := by
    intro x y he
    by_cases hh : host k x = host k y
    · have ht := equal_of_host_and_dest ⟨k, x⟩ ⟨k, y⟩ hh he
      exact eq_of_heq (Sigma.mk.inj ht).2
    · rcases lt_or_gt_of_ne hh with hlt | hgt
      · exact False.elim (hfresh k x y hlt he)
      · exact False.elim (hfresh k y x hgt he.symm)
  let g (k : K) : Leaf k ↪ V := ⟨fun x => dest ⟨k, x⟩, hinjective k⟩
  refine ⟨g, ?_, ?_⟩
  · intro k x
    exact hallowed ⟨k, x⟩
  · intro k l x y hh hd
    exact congrArg (fun t : Sigma Leaf => t.1)
      (equal_of_host_and_dest ⟨k, x⟩ ⟨l, y⟩ hh hd)

/-- The counting bridge instantiated on exactly the source's omitted leaves
and Nat.card weight definition. In particular, an actual token establishes
the positive-weight premise of the source's conditional degree estimates. -/
theorem h2_token_fibers (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n) :
    let w (u : Fin n) (k : Set.Icc 2 n) :=
      Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
    (∀ u, Nat.card
      {t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u} =
      ∑ k, w u k) ∧
    (∀ u k, Nat.card
      {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
        host token.1 token.2 = u} // t.val.1 = k} = w u k) ∧
    (∀ u (Q : Finset
      {t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u}) k,
      (Q.filter fun t => t.val.1 = k).card ≤ w u k) ∧
    (∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}), 0 < w (host k x) k) := by
  classical
  obtain ⟨htotal, hguest, hsubset, hpositive⟩ :=
    token_fiber_card_data (fun k : Set.Icc 2 n => {v : Fin k // v ∉ C k}) host
  refine ⟨htotal, hguest, ?_, hpositive⟩
  intro u Q k
  have hsub : Q.filter (fun t => t.val.1 = k) ⊆
      (Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter (fun t => t.val.1 = k) := by
    intro t ht
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
  have hbound := Finset.card_le_card hsub
  have hfull :
      ((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter (fun t => t.val.1 = k)).card =
      Nat.card
        {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host token.1 token.2 = u} // t.val.1 = k} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hfull, hguest u k] at hbound
  exact hbound

/-- Exactly the concluding existential of H2, reconstructed on its original
dependent omitted-leaf domain from explicit completed-schedule outputs. -/
theorem h2_output_of_legal_schedule (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (dest : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n)
    (hlocal : ∀ u, Function.Injective
      (fun t : {token : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
        host token.1 token.2 = u} => dest t.val))
    (hallowed : ∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}),
      dest ⟨k, x⟩ ∈ D (host k x) ∩ A k)
    (hfresh : ∀ (k : Set.Icc 2 n) (x y : {v : Fin k // v ∉ C k}), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  classical
  obtain ⟨g, hg, hseparate⟩ :=
    reconstruct_embeddings (fun k : Set.Icc 2 n => {v : Fin k // v ∉ C k})
      host dest D A hlocal
      (by
        rintro ⟨k, x⟩
        simpa only [Finset.mem_inter] using hallowed k x)
      hfresh
  refine ⟨g, ?_, hseparate⟩
  intro k x
  simpa only [Finset.mem_inter] using hg k x

end FleetLeafTokens

end


/-!
UNCOMPILED actual-domain statistics for a local H2 bijection pool.
The two public statements use the original omitted-leaf Sigma type and
Nat.card weights. They do not assume a completed history or schedule.
Chronological and prospective-host masks belong to the outer accounting.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2LocalStatistics

private theorem pool_card_and_reciprocal {Z : Type*}
    (P : Finset Z) (n : ℕ) (μ p : ℝ)
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hcard : P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊) :
    P.Nonempty ∧ 0 ≤ 4 / (μ * p * (n : ℝ)) ∧
      1 / (P.card : ℝ) ≤ 4 / (μ * p * (n : ℝ)) := by
  have hb := FleetH2Parameters.natural_ceil_pool_bounds
    μ (p * (n : ℝ) / 2) hsize
  have hpos : 0 < P.card := by
    rw [hcard]
    exact hb.1
  have hposReal : 0 < (P.card : ℝ) := by exact_mod_cast hpos
  have hden : 0 < μ * p * (n : ℝ) := by nlinarith only [hsize]
  have hlo : μ * (p * (n : ℝ) / 2) / 2 ≤ (P.card : ℝ) := by
    rw [hcard]
    exact hb.2.1
  refine ⟨Finset.card_pos.mp hpos, div_nonneg (by norm_num) hden.le, ?_⟩
  apply (div_le_div_iff₀ hposReal hden).2
  nlinarith only [hlo]

private theorem actual_label_fiber_card (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (u : Fin n) (k : Set.Icc 2 n) :
    ((Finset.univ : Finset
      {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
        host t.1 t.2 = u}).filter fun t => t.val.1 = k).card =
      Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u} := by
  calc
    _ = Nat.card
        {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host token.1 token.2 = u} // t.val.1 = k} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.filter_congr_decidable]
    _ = _ := (FleetLeafTokens.h2_token_fibers n C host).2.1 u k

/-- Actual guest-row token damage is bounded by the original fiber cap;
its pool average has exactly the overlap-credit coefficient used by H2. -/
theorem row_pool_statistics (n : ℕ) (μ p W : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u v : Fin n) (k : Set.Icc 2 n)
    (P : Finset
      ({t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u} ≃ {y : Fin n // y ∈ D u}))
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hcard : P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊)
    (hsparse : ∀ t y, (P.filter fun f => f t = y).card ≤ 1)
    (hcap : ∀ (a : Fin n) (l : Set.Icc 2 n),
      (Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a} : ℝ) ≤ W) :
    (∀ f ∈ P,
      0 ≤ (((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u}).filter
            fun t => t.val.1 = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ∧
      (((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u}).filter
            fun t => t.val.1 = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤ W) ∧
    (∑ f ∈ P, (((Finset.univ : Finset
      {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host t.1 t.2 = u}).filter
          fun t => t.val.1 = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ)) ≤
      (P.card : ℝ) * ((4 / (μ * p * (n : ℝ))) *
        (Nat.card {x : {z : Fin k // z ∉ C k} // host k x = u} : ℝ) *
        ((D u ∩ D v).card : ℝ)) := by
  let X := {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
    host t.1 t.2 = u}
  let Y := {y : Fin n // y ∈ D u}
  let label : X → Set.Icc 2 n := fun t => t.val.1
  let R : Finset Y := Finset.univ.filter fun y => y.val ∈ D v
  let w : ℕ := Nat.card {x : {z : Fin k // z ∉ C k} // host k x = u}
  let β : ℝ := 4 / (μ * p * (n : ℝ))
  obtain ⟨hP, hβnonneg, hβ⟩ := pool_card_and_reciprocal P n μ p hsize hcard
  have hfiber : ((Finset.univ : Finset X).filter fun t => label t = k).card = w := by
    simpa only [X, label, w, Finset.filter_congr_decidable] using
      actual_label_fiber_card n C host u k
  have hRcard : R.card = (D u ∩ D v).card := by
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      exact Finset.mem_inter.mpr
        ⟨y.property, (Finset.mem_filter.mp hy).2⟩
    · intro y hy y' hy' heq
      exact Subtype.ext heq
    · intro y hy
      obtain ⟨hyu, hyv⟩ := Finset.mem_inter.mp hy
      exact ⟨⟨y, hyu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩, rfl⟩
  have hpoint (f : X ≃ Y) :
      (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤ W := by
    have hsub :
        (Finset.univ : Finset X).filter
          (fun t => label t = k ∧ (f t).val ∈ D v ∩ A k) ⊆
        (Finset.univ : Finset X).filter (fun t => label t = k) := by
      intro t ht
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
    have hc :
        (((Finset.univ : Finset X).filter
          fun t => label t = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤
          (((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [hfiber] at hc
    exact hc.trans (hcap u k)
  have hrowCompare (f : X ≃ Y) :
      (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤
      (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ f t ∈ R).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro t ht
    obtain ⟨htU, hlabel, hmem⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htU, hlabel,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hmem).1⟩⟩
  have hmean :
      (∑ f ∈ P, (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ f t ∈ R).card : ℝ)) ≤
        (P.card : ℝ) * (β *
          ((((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) *
            (R.card : ℝ))) := by
    simpa only [Finset.filter_congr_decidable] using
      FleetMatchingDamage.row_damage_credit_bound
        P hP (Finset.univ : Finset X) label k R β
        (by
          intro t y
          simpa only [Finset.filter_congr_decidable] using hsparse t y) hβ
  rw [hfiber, hRcard] at hmean
  refine ⟨?_, ?_⟩
  · intro f hf
    exact ⟨Nat.cast_nonneg _, hpoint f⟩
  · calc
      _ ≤ ∑ f ∈ P, (((Finset.univ : Finset X).filter
          fun t => label t = k ∧ f t ∈ R).card : ℝ) :=
        Finset.sum_le_sum (fun f hf => hrowCompare f)
      _ ≤ _ := by simpa only [β, w, mul_assoc] using hmean

/-- The actual weighted-column increment is the weight of at most one
token. Legality preserves the A(k) mask in its finite-pool mean credit. -/
theorem column_pool_statistics (n : ℕ) (μ p W : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u v : Fin n) (y : Fin n)
    (P : Finset
      ({t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u} ≃ {z : Fin n // z ∈ D u}))
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hcard : P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊)
    (hsparse : ∀ t z, (P.filter fun f => f t = z).card ≤ 1)
    (hlegal : ∀ f ∈ P, ∀ t, (f t).val ∈ A t.val.1)
    (hW : 0 ≤ W)
    (hcap : ∀ (a : Fin n) (l : Set.Icc 2 n),
      (Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a} : ℝ) ≤ W) :
    let w (a : Fin n) (l : Set.Icc 2 n) :=
      Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a}
    (∀ f ∈ P,
      0 ≤ (∑ t : {token : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host token.1 token.2 = u},
          if (f t).val = y then (w v t.val.1 : ℝ) else 0) ∧
      (∑ t : {token : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host token.1 token.2 = u},
          if (f t).val = y then (w v t.val.1 : ℝ) else 0) ≤ W) ∧
    (∑ f ∈ P, ∑ t :
      {token : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host token.1 token.2 = u},
          if (f t).val = y then (w v t.val.1 : ℝ) else 0) ≤
      (P.card : ℝ) *
        (if y ∈ D u then (4 / (μ * p * (n : ℝ))) *
          (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
        else 0) := by
  let X := {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
    host t.1 t.2 = u}
  let Y := {z : Fin n // z ∈ D u}
  let label : X → Set.Icc 2 n := fun t => t.val.1
  let w (a : Fin n) (l : Set.Icc 2 n) :=
    Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a}
  let weight : Set.Icc 2 n → ℝ := fun k => (w v k : ℝ)
  let β : ℝ := 4 / (μ * p * (n : ℝ))
  change
    (∀ f ∈ P,
      0 ≤ (∑ t : X, if (f t).val = y then weight (label t) else 0) ∧
      (∑ t : X, if (f t).val = y then weight (label t) else 0) ≤ W) ∧
    (∑ f ∈ P, ∑ t : X, if (f t).val = y then weight (label t) else 0) ≤
      (P.card : ℝ) * (if y ∈ D u then β *
        (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
      else 0)
  obtain ⟨hP, hβnonneg, hβ⟩ := pool_card_and_reciprocal P n μ p hsize hcard
  have hfiber (k : Set.Icc 2 n) :
      ((Finset.univ : Finset X).filter fun t => label t = k).card = w u k := by
    simpa only [X, label, w, Finset.filter_congr_decidable] using
      actual_label_fiber_card n C host u k
  by_cases hy : y ∈ D u
  · let z : Y := ⟨y, hy⟩
    have hcolumn (f : X ≃ Y) :
        (∑ t : X, if (f t).val = y then weight (label t) else 0) =
        (∑ t : X, if f t = z then weight (label t) else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases he : (f t).val = y
      · have he' : f t = z := Subtype.ext he
        simp only [if_pos he, if_pos he']
      · have he' : f t ≠ z := fun h => he (congrArg Subtype.val h)
        simp only [if_neg he, if_neg he']
    have hpoint (f : X ≃ Y) :
        (∑ t : X, if (f t).val = y then weight (label t) else 0) =
          weight (label (f.symm z)) := by
      rw [hcolumn]
      convert FleetMatchingDamage.column_damage_eq_preimage_weight f label weight z using 1
      all_goals
        first
        | rfl
        | (apply Finset.sum_congr rfl
           intro t ht
           by_cases he : f t = z
           · simp only [if_pos he]
           · simp only [if_neg he])
    have hgroup :
        (∑ k : Set.Icc 2 n, if y ∈ A k then
          (((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) *
            weight k else 0) =
        ∑ k : Set.Icc 2 n, if y ∈ A k then
          (w v k : ℝ) * (w u k : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hfiber k]
      by_cases hkA : y ∈ A k
      · simp only [if_pos hkA, weight]
        exact mul_comm _ _
      · simp only [if_neg hkA]
    have hmean :
        (∑ f ∈ P, ∑ t : X, if f t = z then weight (label t) else 0) ≤
          (P.card : ℝ) * (β *
            (∑ k : Set.Icc 2 n, if y ∈ A k then
              (((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) *
                weight k else 0)) := by
      convert
        FleetMatchingDamage.eligible_weighted_column_credit_bound
          P hP (Finset.univ : Finset X) (Finset.univ : Finset (Set.Icc 2 n))
          label weight (fun k => y ∈ A k) z β
          (by
            intro t a
            simpa only [Finset.filter_congr_decidable] using hsparse t a)
          (fun k => Nat.cast_nonneg _) (fun t ht => Finset.mem_univ _)
          (by
            intro f hf t ht he
            have hval : (f t).val = y := congrArg Subtype.val he
            exact hval ▸ hlegal f hf t) hβ using 1
      all_goals
        first
        | rfl
        | (apply Finset.sum_congr rfl
           intro f hf
           apply Finset.sum_congr rfl
           intro t ht
           by_cases he : f t = z
           · simp only [if_pos he]
           · simp only [if_neg he])
        | (apply congrArg (fun a : ℝ => (P.card : ℝ) * (β * a))
           apply Finset.sum_congr rfl
           intro k hk
           by_cases hkA : y ∈ A k
           · simp only [if_pos hkA]
             apply congrArg (fun a : ℕ => (a : ℝ) * weight k)
             apply congrArg Finset.card
             apply Finset.filter_congr_decidable
           · simp only [if_neg hkA])
    rw [hgroup] at hmean
    refine ⟨?_, ?_⟩
    · intro f hf
      constructor
      · rw [hpoint]
        exact Nat.cast_nonneg _
      · rw [hpoint]
        exact hcap v (label (f.symm z))
    · calc
        _ = ∑ f ∈ P, ∑ t : X, if f t = z then weight (label t) else 0 :=
          Finset.sum_congr rfl (fun f hf => hcolumn f)
        _ ≤ _ := by simpa only [if_pos hy] using hmean
  · have hzero (f : X ≃ Y) :
        (∑ t : X, if (f t).val = y then weight (label t) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have hne : (f t).val ≠ y := fun he => hy (he ▸ (f t).property)
      exact if_neg hne
    refine ⟨?_, ?_⟩
    · intro f hf
      constructor
      · simpa only [hzero] using (le_refl (0 : ℝ))
      · rw [hzero]
        exact hW
    · simp only [hzero, Finset.sum_const_zero, if_neg hy, mul_zero, le_refl]

end FleetH2LocalStatistics

end
