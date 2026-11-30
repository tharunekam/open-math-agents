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
