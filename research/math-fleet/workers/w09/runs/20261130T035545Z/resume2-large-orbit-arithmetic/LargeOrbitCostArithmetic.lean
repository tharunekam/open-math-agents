import Mathlib

/-!
Elementary natural-number arithmetic for the coarse-container argument.

Status: candidate source only. This file has not been compiled or checked by
a Lean kernel in this session. It is not a proof of the catalogue H2 target.
It uses no real logarithms and introduces no external theorem assumptions.
-/

namespace CoarseContainerArithmetic

/-- Above six, the fourth power grows by a factor at most two per step. -/
theorem fourth_succ_le_twice (m : ℕ) (hm : 6 ≤ m) :
    (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
  let u := m - 6
  have hm_eq : m = u + 6 := by
    dsimp [u]
    omega
  rw [hm_eq]
  calc
    (u + 6 + 1) ^ 4 ≤ (u + 6 + 1) ^ 4 +
        (u ^ 4 + 20 * u ^ 3 + 138 * u ^ 2 + 356 * u + 191) :=
      Nat.le_add_right _ _
    _ = 2 * (u + 6) ^ 4 := by ring

/-- The discrete estimate used to count subgroups of an affine factor. -/
theorem fourth_le_64_mul_two_pow_pred (m : ℕ) (hm : 1 ≤ m) :
    m ^ 4 ≤ 64 * 2 ^ (m - 1) := by
  revert hm
  induction m with
  | zero =>
      intro hm
      omega
  | succ m ih =>
      intro hm
      change (m + 1) ^ 4 ≤ 64 * 2 ^ m
      by_cases hsmall : m ≤ 5
      · interval_cases m <;> decide +kernel
      · have hm6 : 6 ≤ m := by omega
        have hprev : m ^ 4 ≤ 64 * 2 ^ (m - 1) := ih (by omega)
        calc
          (m + 1) ^ 4 ≤ 2 * m ^ 4 := fourth_succ_le_twice m hm6
          _ ≤ 2 * (64 * 2 ^ (m - 1)) := Nat.mul_le_mul_left 2 hprev
          _ = 64 * 2 ^ ((m - 1) + 1) := by
            rw [pow_succ]
            ring
          _ = 64 * 2 ^ m := by
            rw [show m - 1 + 1 = m by omega]

/-- Two integers at least two have sum at most their product. -/
theorem add_le_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b := by
  let u := a - 2
  let v := b - 2
  have ha_eq : a = u + 2 := by
    dsimp [u]
    omega
  have hb_eq : b = v + 2 := by
    dsimp [v]
    omega
  rw [ha_eq, hb_eq]
  calc
    (u + 2) + (v + 2) ≤ (u + 2) + (v + 2) + (u * v + u + v) :=
      Nat.le_add_right _ _
    _ = (u + 2) * (v + 2) := by ring

/-- A degree chain has sum at most product. The empty chain is included. -/
theorem list_sum_le_prod_of_two_le (l : List ℕ)
    (hl : ∀ a ∈ l, 2 ≤ a) : l.sum ≤ l.prod := by
  revert hl
  induction l with
  | nil =>
      intro hl
      simp
  | cons a l ih =>
      intro hl
      have ha : 2 ≤ a := hl a (by simp)
      have htail : ∀ b ∈ l, 2 ≤ b := by
        intro b hb
        exact hl b (by simp only [List.mem_cons]; exact Or.inr hb)
      have ihl : l.sum ≤ l.prod := ih htail
      cases l with
      | nil => simp
      | cons b t =>
          have hb : 2 ≤ b := htail b (by simp)
          have hsum : 2 ≤ (b :: t).sum := by
            simp only [List.sum_cons]
            omega
          have hprod : 2 ≤ (b :: t).prod := hsum.trans ihl
          calc
            (a :: b :: t).sum = a + (b :: t).sum := by
              simp only [List.sum_cons]
            _ ≤ a + (b :: t).prod := Nat.add_le_add_left ihl a
            _ ≤ a * (b :: t).prod := add_le_mul_of_two_le a _ ha hprod
            _ = (a :: b :: t).prod := by
              simp only [List.prod_cons]

/-- The purely natural exponent chain after bounding the fourth power. -/
theorem pow_sq_le_two_pow_of_fourth_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hfourth : m ^ 4 ≤ 64 * q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) := by
  calc
    M ^ (m ^ 2) ≤ (2 ^ (m ^ 2)) ^ (m ^ 2) :=
      Nat.pow_le_pow_left hM _
    _ = 2 ^ (m ^ 4) := by
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ 2 ^ (64 * q) := Nat.pow_le_pow_right (by omega) hfourth

/-- The affine-factor counting estimate from a dyadic lower bound for q. -/
theorem pow_sq_le_two_pow_of_dyadic_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hm : 1 ≤ m)
    (hq : 2 ^ (m - 1) ≤ q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) := by
  apply pow_sq_le_two_pow_of_fourth_bound M m q hM
  exact (fourth_le_64_mul_two_pow_pred m hm).trans
    (Nat.mul_le_mul_left 64 hq)

end CoarseContainerArithmetic

/-!
Elementary arithmetic for the explicit abelian-series cost recurrence.
This file does not assert the induced-module generator theorem or a group bound.
-/

namespace LargeOrbitCostArithmetic

theorem cubic_le_64_mul_two_pow_pred (m : ℕ) (hm : 1 ≤ m) :
    (m + 1) ^ 3 ≤ 64 * 2 ^ (m - 1) := by
  by_cases hsmall : m < 3
  · interval_cases m <;> norm_num at *
  · have hm3 : 3 ≤ m := by omega
    have hfour : (m + 1) ^ 3 ≤ m ^ 4 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm3
      have hid : (3 + t) ^ 4 = (3 + t + 1) ^ 3 +
          (t ^ 4 + 11 * t ^ 3 + 42 * t ^ 2 + 60 * t + 17) := by ring
      omega
    exact hfour.trans (CoarseContainerArithmetic.fourth_le_64_mul_two_pow_pred m hm)

/-- A dyadic primitive order budget also controls the square-root-weighted cost. -/
theorem dyadic_primitive_cost (m r : ℕ) (hm : 1 ≤ m)
    (hlower : 2 ^ (m - 1) ≤ r) (x : ℝ) (hx : x ≤ (m : ℝ)) :
    ((m : ℝ) * ((m : ℝ) + 1)) * Real.sqrt (1 + x) ≤ 64 * r := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : Real.sqrt (1 + x) ≤ (m : ℝ) + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (m : ℝ)]
  have hcube : ((m : ℝ) + 1) ^ 3 ≤ 64 * r := by
    exact_mod_cast (cubic_le_64_mul_two_pow_pred m hm).trans
      (Nat.mul_le_mul_left 64 hlower)
  calc
    ((m : ℝ) * ((m : ℝ) + 1)) * Real.sqrt (1 + x) ≤
        ((m : ℝ) * ((m : ℝ) + 1)) * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (m : ℝ) * ((m : ℝ) + 1) ^ 2 := by ring
    _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = ((m : ℝ) + 1) ^ 3 := by ring
    _ ≤ 64 * r := hcube

theorem sqrt_small_relative_to_degree (r x : ℝ) (hr : 2 ≤ r)
    (hlog : 1 + x ≤ r) : Real.sqrt (1 + x) ≤ 3 * r / 4 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · have hprod := mul_nonneg (show (0 : ℝ) ≤ r by linarith)
      (show (0 : ℝ) ≤ 9 * r - 16 by linarith)
    nlinarith

theorem sqrt_sum_le_product (x y : ℝ) (hx : 0 ≤ x) (hy : 1 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt (1 + x) * Real.sqrt y := by
  have hmul := mul_nonneg hx (show (0 : ℝ) ≤ y - 1 by linarith)
  have h : x + y ≤ (1 + x) * y := by nlinarith
  calc
    Real.sqrt (x + y) ≤ Real.sqrt ((1 + x) * y) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (1 + x) * Real.sqrt y := Real.sqrt_mul (by linarith) y

/-- Multiplicative form avoids division by square roots in the induction. -/
theorem recurrence_256 (a r s k x y : ℝ)
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 1 ≤ y)
    (ha : a * Real.sqrt (1 + x) ≤ 64 * r)
    (hr : Real.sqrt (1 + x) ≤ 3 * r / 4)
    (hcost : k * Real.sqrt y ≤ (a + 256) * s) :
    k * Real.sqrt (x + y) ≤ 256 * (r * s) := by
  have hcombined : (a + 256) * Real.sqrt (1 + x) ≤ 256 * r := by
    nlinarith
  calc
    k * Real.sqrt (x + y) ≤ k * (Real.sqrt (1 + x) * Real.sqrt y) :=
      mul_le_mul_of_nonneg_left (sqrt_sum_le_product x y hx hy) hk
    _ = Real.sqrt (1 + x) * (k * Real.sqrt y) := by ring
    _ ≤ Real.sqrt (1 + x) * ((a + 256) * s) :=
      mul_le_mul_of_nonneg_left hcost (Real.sqrt_nonneg _)
    _ = ((a + 256) * Real.sqrt (1 + x)) * s := by ring
    _ ≤ (256 * r) * s := mul_le_mul_of_nonneg_right hcombined hs
    _ = 256 * (r * s) := by ring

theorem recurrence_256_of_dyadic (m r : ℕ) (hm : 1 ≤ m) (hr : 2 ≤ r)
    (hlower : 2 ^ (m - 1) ≤ r) (s k x y : ℝ)
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 1 ≤ y)
    (hxm : x ≤ (m : ℝ)) (hxr : 1 + x ≤ (r : ℝ))
    (hcost : k * Real.sqrt y ≤ ((m : ℝ) * ((m : ℝ) + 1) + 256) * s) :
    k * Real.sqrt (x + y) ≤ 256 * ((r : ℝ) * s) := by
  apply recurrence_256 ((m : ℝ) * ((m : ℝ) + 1)) r s k x y hs hk hx hy
  · exact dyadic_primitive_cost m r hm hlower x hxm
  · exact sqrt_small_relative_to_degree r x (by exact_mod_cast hr) hxr
  · exact hcost

theorem primitive_256_of_dyadic (m r k : ℕ) (hm : 1 ≤ m)
    (hlower : 2 ^ (m - 1) ≤ r) (hk : k ≤ m * (m + 1))
    (x : ℝ) (hx : x ≤ (m : ℝ)) :
    (k : ℝ) * Real.sqrt x ≤ 256 * r := by
  have hk' : (k : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hk
  have hs : Real.sqrt x ≤ Real.sqrt (1 + x) := Real.sqrt_le_sqrt (by linarith)
  have h := mul_le_mul hk' hs (Real.sqrt_nonneg _) (by positivity)
  exact h.trans ((dyadic_primitive_cost m r hm hlower x hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (64 : ℝ) ≤ 256) (Nat.cast_nonneg r)))

theorem threshold_square_root : Real.sqrt (67108864 : ℝ) = 8192 := by
  have h : (67108864 : ℝ) = (8192 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq_eq_abs]
  norm_num

theorem tuple_budget_at_threshold (k n : ℕ)
    (hcost : (k : ℝ) * Real.sqrt (67108864 : ℝ) ≤ 256 * n) :
    32 * k ≤ n := by
  rw [threshold_square_root] at hcost
  have h : (32 : ℝ) * k ≤ n := by nlinarith
  exact_mod_cast h

end LargeOrbitCostArithmetic
