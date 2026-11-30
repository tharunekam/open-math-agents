import Mathlib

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
