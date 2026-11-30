/- Complete expected types for the nine new large-orbit recurrence estimates. -/

namespace OMA.Research.LargeOrbitCostArithmetic.Guards

theorem cubic_le_64_mul_two_pow_pred (m : ℕ) (hm : 1 ≤ m) :
    (m + 1) ^ 3 ≤ 64 * 2 ^ (m - 1) :=
  _root_.LargeOrbitCostArithmetic.cubic_le_64_mul_two_pow_pred m hm

theorem dyadic_primitive_cost (m r : ℕ) (hm : 1 ≤ m)
    (hlower : 2 ^ (m - 1) ≤ r) (x : ℝ) (hx : x ≤ (m : ℝ)) :
    ((m : ℝ) * ((m : ℝ) + 1)) * Real.sqrt (1 + x) ≤ 64 * r :=
  _root_.LargeOrbitCostArithmetic.dyadic_primitive_cost m r hm hlower x hx

theorem sqrt_small_relative_to_degree (r x : ℝ) (hr : 2 ≤ r)
    (hlog : 1 + x ≤ r) : Real.sqrt (1 + x) ≤ 3 * r / 4 :=
  _root_.LargeOrbitCostArithmetic.sqrt_small_relative_to_degree r x hr hlog

theorem sqrt_sum_le_product (x y : ℝ) (hx : 0 ≤ x) (hy : 1 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt (1 + x) * Real.sqrt y :=
  _root_.LargeOrbitCostArithmetic.sqrt_sum_le_product x y hx hy

theorem recurrence_256 (a r s k x y : ℝ)
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 1 ≤ y)
    (ha : a * Real.sqrt (1 + x) ≤ 64 * r)
    (hr : Real.sqrt (1 + x) ≤ 3 * r / 4)
    (hcost : k * Real.sqrt y ≤ (a + 256) * s) :
    k * Real.sqrt (x + y) ≤ 256 * (r * s) :=
  _root_.LargeOrbitCostArithmetic.recurrence_256 a r s k x y hs hk hx hy ha hr hcost

theorem recurrence_256_of_dyadic (m r : ℕ) (hm : 1 ≤ m) (hr : 2 ≤ r)
    (hlower : 2 ^ (m - 1) ≤ r) (s k x y : ℝ)
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 1 ≤ y)
    (hxm : x ≤ (m : ℝ)) (hxr : 1 + x ≤ (r : ℝ))
    (hcost : k * Real.sqrt y ≤ ((m : ℝ) * ((m : ℝ) + 1) + 256) * s) :
    k * Real.sqrt (x + y) ≤ 256 * ((r : ℝ) * s) :=
  _root_.LargeOrbitCostArithmetic.recurrence_256_of_dyadic
    m r hm hr hlower s k x y hs hk hx hy hxm hxr hcost

theorem primitive_256_of_dyadic (m r k : ℕ) (hm : 1 ≤ m)
    (hlower : 2 ^ (m - 1) ≤ r) (hk : k ≤ m * (m + 1))
    (x : ℝ) (hx : x ≤ (m : ℝ)) :
    (k : ℝ) * Real.sqrt x ≤ 256 * r :=
  _root_.LargeOrbitCostArithmetic.primitive_256_of_dyadic m r k hm hlower hk x hx

theorem threshold_square_root : Real.sqrt (67108864 : ℝ) = 8192 :=
  _root_.LargeOrbitCostArithmetic.threshold_square_root

theorem tuple_budget_at_threshold (k n : ℕ)
    (hcost : (k : ℝ) * Real.sqrt (67108864 : ℝ) ≤ 256 * n) :
    32 * k ≤ n :=
  _root_.LargeOrbitCostArithmetic.tuple_budget_at_threshold k n hcost

end OMA.Research.LargeOrbitCostArithmetic.Guards
