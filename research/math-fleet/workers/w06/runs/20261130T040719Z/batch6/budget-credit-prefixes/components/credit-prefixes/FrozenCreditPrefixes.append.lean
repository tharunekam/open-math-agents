/-!
Concrete finite prefixes of the checked H2 row and column allowances.

The prefix is indexed by the actual host value, starts at zero, and adds
the current host's frozen allowance at each stage. Both concrete bundles
include allowance nonnegativity, a uniform bound on every prefix, and exact
freezing at and after the prospective host, including beyond the horizon.
No history schedule or completed assignment is assumed.

This append has not been compiled.
-/

noncomputable section

namespace FleetCreditPrefixes

open scoped BigOperators Classical

def creditPrefix {n : ℕ} (allowance : Fin n → ℝ) (t : ℕ) : ℝ :=
  ∑ u : Fin n, if u.val < t then allowance u else 0

def rowAllowance {K Y : Type*} {n : ℕ}
    (D : Fin n → Finset Y) (w : Fin n → K → ℝ) (μ p : ℝ)
    (v : Fin n) (k : K) (u : Fin n) : ℝ :=
  if u < v then
    (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ)
  else 0

def columnAllowance {K Y : Type*} [Fintype K] {n : ℕ}
    (D : Fin n → Finset Y) (A : K → Finset Y) (w : Fin n → K → ℝ)
    (μ p : ℝ) (v : Fin n) (y : Y) (u : Fin n) : ℝ :=
  if u < v ∧ y ∈ D v ∧ y ∈ D u then
    (4 / (μ * p * (n : ℝ))) *
      (∑ k, if y ∈ A k then w v k * w u k else 0)
  else 0

theorem credit_prefix_zero {n : ℕ} (allowance : Fin n → ℝ) :
    creditPrefix allowance 0 = 0 := by
  simp [creditPrefix]

theorem credit_prefix_step {n : ℕ} (allowance : Fin n → ℝ)
    (t : ℕ) (ht : t < n) :
    creditPrefix allowance (t + 1) =
      creditPrefix allowance t + allowance (⟨t, ht⟩ : Fin n) := by
  let current : Fin n := ⟨t, ht⟩
  have hsplit (u : Fin n) :
      (if u.val < t + 1 then allowance u else 0) =
        (if u.val < t then allowance u else 0) +
        (if u = current then allowance u else 0) := by
    by_cases hu : u = current
    · subst u
      simp [current]
    · have hval : u.val ≠ t := by
        intro hval
        apply hu
        apply Fin.ext
        exact hval
      have hiff : u.val < t + 1 ↔ u.val < t := by omega
      simp only [hiff, if_neg hu, add_zero]
  unfold creditPrefix
  calc
    (∑ u : Fin n, if u.val < t + 1 then allowance u else 0) =
        ∑ u : Fin n, ((if u.val < t then allowance u else 0) +
          (if u = current then allowance u else 0)) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact hsplit u
    _ = (∑ u : Fin n, if u.val < t then allowance u else 0) +
        ∑ u : Fin n, if u = current then allowance u else 0 :=
      Finset.sum_add_distrib
    _ = (∑ u : Fin n, if u.val < t then allowance u else 0) +
        allowance (⟨t, ht⟩ : Fin n) := by
      simp [current]

theorem credit_prefix_bounds {n : ℕ} (allowance : Fin n → ℝ)
    (hnonneg : ∀ u, 0 ≤ allowance u) (t : ℕ) :
    0 ≤ creditPrefix allowance t ∧
      creditPrefix allowance t ≤ ∑ u, allowance u := by
  unfold creditPrefix
  constructor
  · apply Finset.sum_nonneg
    intro u hu
    by_cases hut : u.val < t
    · simpa only [if_pos hut] using hnonneg u
    · simp only [if_neg hut, le_refl]
  · apply Finset.sum_le_sum
    intro u hu
    by_cases hut : u.val < t
    · simp only [if_pos hut, le_refl]
    · simpa only [if_neg hut] using hnonneg u

theorem row_credit_prefix_bundle {K Y : Type*} {n : ℕ}
    (D : Fin n → Finset Y) (w : Fin n → K → ℝ) (μ p : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hw : ∀ u k, 0 ≤ w u k)
    (hoverlap : ∀ u v, u ≠ v →
      ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ))
    (hmass : ∀ k, (∑ u, w u k) ≤ p * (n : ℝ) / μ)
    (v : Fin n) (k : K) :
    (∀ u, 0 ≤ rowAllowance D w μ p v k u) ∧
    creditPrefix (rowAllowance D w μ p v k) 0 = 0 ∧
    (∀ t, 0 ≤ creditPrefix (rowAllowance D w μ p v k) t ∧
      creditPrefix (rowAllowance D w μ p v k) t ≤
        8 * p ^ 2 * (n : ℝ) / μ ^ 2) ∧
    (∀ t (ht : t < n),
      creditPrefix (rowAllowance D w μ p v k) (t + 1) =
        creditPrefix (rowAllowance D w μ p v k) t +
          rowAllowance D w μ p v k (⟨t, ht⟩ : Fin n)) ∧
    (∀ t, v.val ≤ t →
      creditPrefix (rowAllowance D w μ p v k) (t + 1) =
        creditPrefix (rowAllowance D w μ p v k) t) := by
  let allowance : Fin n → ℝ := rowAllowance D w μ p v k
  have hβ : 0 ≤ 4 / (μ * p * (n : ℝ)) := by positivity
  have hnonneg : ∀ u, 0 ≤ allowance u := by
    intro u
    by_cases huv : u < v
    · simpa only [allowance, rowAllowance, if_pos huv] using
        mul_nonneg (mul_nonneg hβ (hw u k))
          (show 0 ≤ ((D u ∩ D v).card : ℝ) by positivity)
    · simp only [allowance, rowAllowance, if_neg huv, le_refl]
  have htotal : (∑ u, allowance u) ≤ 8 * p ^ 2 * (n : ℝ) / μ ^ 2 :=
    FleetH2Credits.row_credit_total_le D w μ p (n : ℝ)
      hμ hp hn hw hoverlap hmass v k
  refine ⟨hnonneg, credit_prefix_zero allowance, ?_, ?_, ?_⟩
  · intro t
    have hprefix := credit_prefix_bounds allowance hnonneg t
    exact ⟨hprefix.1, hprefix.2.trans htotal⟩
  · intro t ht
    exact credit_prefix_step allowance t ht
  · intro t hvt
    change creditPrefix allowance (t + 1) = creditPrefix allowance t
    unfold creditPrefix
    apply Finset.sum_congr rfl
    intro u hu
    by_cases huv : u < v
    · have huv' : u.val < v.val := huv
      have hut : u.val < t := lt_of_lt_of_le huv' hvt
      have hutNext : u.val < t + 1 := by omega
      simp only [if_pos hut, if_pos hutNext]
    · simp only [allowance, rowAllowance, if_neg huv, ite_self]

theorem column_credit_prefix_bundle {K Y : Type*} [Fintype K] {n : ℕ}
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
    (∀ u, 0 ≤ columnAllowance D A w μ p v y u) ∧
    creditPrefix (columnAllowance D A w μ p v y) 0 = 0 ∧
    (∀ t, 0 ≤ creditPrefix (columnAllowance D A w μ p v y) t ∧
      creditPrefix (columnAllowance D A w μ p v y) t ≤
        25 * p ^ 2 * (n : ℝ) / μ ^ 2) ∧
    (∀ t (ht : t < n),
      creditPrefix (columnAllowance D A w μ p v y) (t + 1) =
        creditPrefix (columnAllowance D A w μ p v y) t +
          columnAllowance D A w μ p v y (⟨t, ht⟩ : Fin n)) ∧
    (∀ t, v.val ≤ t →
      creditPrefix (columnAllowance D A w μ p v y) (t + 1) =
        creditPrefix (columnAllowance D A w μ p v y) t) := by
  let allowance : Fin n → ℝ := columnAllowance D A w μ p v y
  have hβ : 0 ≤ 4 / (μ * p * (n : ℝ)) := by positivity
  have hnonneg : ∀ u, 0 ≤ allowance u := by
    intro u
    by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
    · simp only [allowance, columnAllowance, if_pos hactive]
      apply mul_nonneg hβ
      apply Finset.sum_nonneg
      intro k hk
      by_cases hA : y ∈ A k
      · simpa only [if_pos hA] using mul_nonneg (hw v k) (hw u k)
      · simp only [if_neg hA, le_refl]
    · simp only [allowance, columnAllowance, if_neg hactive, le_refl]
  have htotal : (∑ u, allowance u) ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2 :=
    FleetH2Credits.column_credit_total_le D A w μ p (n : ℝ)
      hμ hp hn hμOne hpQuarter hw hincoming hdegree v y
  refine ⟨hnonneg, credit_prefix_zero allowance, ?_, ?_, ?_⟩
  · intro t
    have hprefix := credit_prefix_bounds allowance hnonneg t
    exact ⟨hprefix.1, hprefix.2.trans htotal⟩
  · intro t ht
    exact credit_prefix_step allowance t ht
  · intro t hvt
    change creditPrefix allowance (t + 1) = creditPrefix allowance t
    unfold creditPrefix
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
    · have huv' : u.val < v.val := hactive.1
      have hut : u.val < t := lt_of_lt_of_le huv' hvt
      have hutNext : u.val < t + 1 := by omega
      simp only [if_pos hut, if_pos hutNext]
    · simp only [allowance, columnAllowance, if_neg hactive, ite_self]

end FleetCreditPrefixes

end
