/- Explicit expected types for the six elementary affine-order estimates. -/

namespace OMA.Research.ContainerOrderArithmetic.Guards

open scoped BigOperators

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n :=
  _root_.ContainerOrderArithmetic.succ_le_two_pow n

theorem le_two_pow_pred (p : ℕ) (hp : 1 ≤ p) : p ≤ 2 ^ (p - 1) :=
  _root_.ContainerOrderArithmetic.le_two_pow_pred p hp

theorem geometric_identity (p d : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ j ∈ Finset.range d, p ^ j) + 1 = p ^ d :=
  _root_.ContainerOrderArithmetic.geometric_identity p d hp

theorem quadratic_le_two_geometric (p d : ℕ) (hp : 2 ≤ p) :
    d * (d + 1) ≤ 2 * (∑ j ∈ Finset.range d, p ^ j) :=
  _root_.ContainerOrderArithmetic.quadratic_le_two_geometric p d hp

theorem affine_exponent_le (p d : ℕ) (hp : 2 ≤ p) :
    (p - 1) * (d * (d + 1)) ≤ 2 * (p ^ d - 1) :=
  _root_.ContainerOrderArithmetic.affine_exponent_le p d hp

theorem affine_parameter_bound (p d : ℕ) (hp : 2 ≤ p) :
    (p ^ d) ^ (d + 1) ≤ 4 ^ (p ^ d - 1) :=
  _root_.ContainerOrderArithmetic.affine_parameter_bound p d hp

end OMA.Research.ContainerOrderArithmetic.Guards
