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
Explicit expected types for all six natural-arithmetic declarations.
This fragment is appended to the exact independently reviewed source.
It has not been compiled in this session and makes no target-level claim.
-/

namespace OMA.Research.CoarseContainerArithmetic.Guards

theorem fourth_succ_le_twice (m : ℕ) (hm : 6 ≤ m) :
    (m + 1) ^ 4 ≤ 2 * m ^ 4 :=
  _root_.CoarseContainerArithmetic.fourth_succ_le_twice m hm

theorem fourth_le_64_mul_two_pow_pred (m : ℕ) (hm : 1 ≤ m) :
    m ^ 4 ≤ 64 * 2 ^ (m - 1) :=
  _root_.CoarseContainerArithmetic.fourth_le_64_mul_two_pow_pred m hm

theorem add_le_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b :=
  _root_.CoarseContainerArithmetic.add_le_mul_of_two_le a b ha hb

theorem list_sum_le_prod_of_two_le (l : List ℕ)
    (hl : ∀ a ∈ l, 2 ≤ a) : l.sum ≤ l.prod :=
  _root_.CoarseContainerArithmetic.list_sum_le_prod_of_two_le l hl

theorem pow_sq_le_two_pow_of_fourth_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hfourth : m ^ 4 ≤ 64 * q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) :=
  _root_.CoarseContainerArithmetic.pow_sq_le_two_pow_of_fourth_bound
    M m q hM hfourth

theorem pow_sq_le_two_pow_of_dyadic_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hm : 1 ≤ m)
    (hq : 2 ^ (m - 1) ≤ q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) :=
  _root_.CoarseContainerArithmetic.pow_sq_le_two_pow_of_dyadic_bound M m q hM hm hq

end OMA.Research.CoarseContainerArithmetic.Guards


#print axioms _root_.CoarseContainerArithmetic.fourth_succ_le_twice
#print axioms _root_.OMA.Research.CoarseContainerArithmetic.Guards.fourth_succ_le_twice
#print axioms _root_.CoarseContainerArithmetic.fourth_le_64_mul_two_pow_pred
#print axioms _root_.OMA.Research.CoarseContainerArithmetic.Guards.fourth_le_64_mul_two_pow_pred
#print axioms _root_.CoarseContainerArithmetic.add_le_mul_of_two_le
#print axioms _root_.OMA.Research.CoarseContainerArithmetic.Guards.add_le_mul_of_two_le
#print axioms _root_.CoarseContainerArithmetic.list_sum_le_prod_of_two_le
#print axioms _root_.OMA.Research.CoarseContainerArithmetic.Guards.list_sum_le_prod_of_two_le
#print axioms _root_.CoarseContainerArithmetic.pow_sq_le_two_pow_of_fourth_bound
#print axioms _root_.OMA.Research.CoarseContainerArithmetic.Guards.pow_sq_le_two_pow_of_fourth_bound
#print axioms _root_.CoarseContainerArithmetic.pow_sq_le_two_pow_of_dyadic_bound
#print axioms _root_.OMA.Research.CoarseContainerArithmetic.Guards.pow_sq_le_two_pow_of_dyadic_bound
