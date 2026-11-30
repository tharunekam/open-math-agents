import Mathlib

/-!
Elementary order bounds for the already constructed affine containers.
This source is a candidate for independent review and pinned compilation.
The estimate uses only the full affine parameter space, so no additional
soluble linear-group order theorem is assumed.
-/

namespace ContainerOrderArithmetic

open scoped BigOperators

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        n + 1 + 1 ≤ 2 * (n + 1) := by omega
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

theorem le_two_pow_pred (p : ℕ) (hp : 1 ≤ p) : p ≤ 2 ^ (p - 1) := by
  have h := succ_le_two_pow (p - 1)
  have heq : p - 1 + 1 = p := by omega
  rwa [heq] at h

theorem geometric_identity (p d : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ j ∈ Finset.range d, p ^ j) + 1 = p ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hp' : p - 1 + 1 = p := by omega
      calc
        (p - 1) * ((∑ j ∈ Finset.range d, p ^ j) + p ^ d) + 1 =
            ((p - 1) * (∑ j ∈ Finset.range d, p ^ j) + 1) + (p - 1) * p ^ d := by ring
        _ = p ^ d + (p - 1) * p ^ d := by rw [ih]
        _ = p ^ d * (p - 1 + 1) := by ring
        _ = p ^ d * p := by rw [hp']

theorem quadratic_le_two_geometric (p d : ℕ) (hp : 2 ≤ p) :
    d * (d + 1) ≤ 2 * (∑ j ∈ Finset.range d, p ^ j) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hd : d + 1 ≤ p ^ d :=
        (succ_le_two_pow d).trans (Nat.pow_le_pow_left hp d)
      rw [Finset.sum_range_succ]
      nlinarith

theorem affine_exponent_le (p d : ℕ) (hp : 2 ≤ p) :
    (p - 1) * (d * (d + 1)) ≤ 2 * (p ^ d - 1) := by
  have hquad := Nat.mul_le_mul_left (p - 1) (quadratic_le_two_geometric p d hp)
  have hgeom := geometric_identity p d (by omega)
  have hpos : 1 ≤ p ^ d := by omega
  have hpre : (p - 1) * (d * (d + 1)) + 2 ≤ 2 * p ^ d := by nlinarith
  omega

/-- Translation parameters and all endomorphism parameters already fit into
the exponential order budget needed by each primitive factor. -/
theorem affine_parameter_bound (p d : ℕ) (hp : 2 ≤ p) :
    (p ^ d) ^ (d + 1) ≤ 4 ^ (p ^ d - 1) := by
  calc
    (p ^ d) ^ (d + 1) = p ^ (d * (d + 1)) := by rw [pow_mul]
    _ ≤ (2 ^ (p - 1)) ^ (d * (d + 1)) :=
      Nat.pow_le_pow_left (le_two_pow_pred p (by omega)) _
    _ = 2 ^ ((p - 1) * (d * (d + 1))) := by rw [pow_mul]
    _ ≤ 2 ^ (2 * (p ^ d - 1)) :=
      Nat.pow_le_pow_right (by omega) (affine_exponent_le p d hp)
    _ = 4 ^ (p ^ d - 1) := by rw [pow_mul]; norm_num

end ContainerOrderArithmetic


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


#print axioms _root_.ContainerOrderArithmetic.succ_le_two_pow
#print axioms _root_.OMA.Research.ContainerOrderArithmetic.Guards.succ_le_two_pow
#print axioms _root_.ContainerOrderArithmetic.le_two_pow_pred
#print axioms _root_.OMA.Research.ContainerOrderArithmetic.Guards.le_two_pow_pred
#print axioms _root_.ContainerOrderArithmetic.geometric_identity
#print axioms _root_.OMA.Research.ContainerOrderArithmetic.Guards.geometric_identity
#print axioms _root_.ContainerOrderArithmetic.quadratic_le_two_geometric
#print axioms _root_.OMA.Research.ContainerOrderArithmetic.Guards.quadratic_le_two_geometric
#print axioms _root_.ContainerOrderArithmetic.affine_exponent_le
#print axioms _root_.OMA.Research.ContainerOrderArithmetic.Guards.affine_exponent_le
#print axioms _root_.ContainerOrderArithmetic.affine_parameter_bound
#print axioms _root_.OMA.Research.ContainerOrderArithmetic.Guards.affine_parameter_bound
