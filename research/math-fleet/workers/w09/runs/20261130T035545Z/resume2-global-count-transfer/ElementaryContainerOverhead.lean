import Mathlib

/-!
Elementary labelled-container overhead, with the logarithm estimate proved.
This source candidate has not been compiled in the pinned Lean environment.
-/

namespace ElementaryContainerOverhead

/-- The elementary factorial estimate includes n=0. -/
theorem factorial_le_self_pow (n : ℕ) : Nat.factorial n ≤ n ^ n :=
  Nat.factorial_le_pow n

/-- The fixed base-two logarithm estimate; no hypothesis on an error term. -/
theorem logb_two_le_four_sqrt (n : ℕ) :
    Real.logb 2 (n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogtwo_pos : (0 : ℝ) < Real.log 2 := lt_of_lt_of_le (by norm_num) hlogtwo
  have hs := Real.log_le_self (Real.sqrt_nonneg (n : ℝ))
  rw [Real.log_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at hs
  have hmul := mul_le_mul_of_nonneg_left hlogtwo
    (show (0 : ℝ) ≤ 4 * Real.sqrt (n : ℝ) by positivity)
  change Real.log (n : ℝ) / Real.log 2 ≤ 4 * Real.sqrt (n : ℝ)
  apply (div_le_iff₀ hlogtwo_pos).2
  nlinarith

/-- Re-express a natural power using the exact base-two logarithm. -/
theorem nat_power_eq_two_rpow_logb (n k : ℕ) (hn : 1 ≤ n) :
    ((n ^ k : ℕ) : ℝ) =
      (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbase : (2 : ℝ) ^ Real.logb 2 (n : ℝ) = n :=
    Real.rpow_logb (by norm_num) (by norm_num) hnpos
  calc
    ((n ^ k : ℕ) : ℝ) = (n : ℝ) ^ k := by norm_cast
    _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ k := by rw [hbase]
    _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * (k : ℝ)) := by
      rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))
        (Real.logb 2 (n : ℝ)) (k : ℝ),
        Real.rpow_natCast ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) k]
    _ = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (n : ℝ)) := by
      congr 1
      ring

/-- The two labelling factors cost at most n^(2*n). -/
theorem labelled_overhead_nat_le (n : ℕ) :
    n ^ n * Nat.factorial n * 2 ^ (65 * n) ≤ n ^ (2 * n) * 2 ^ (65 * n) := by
  apply Nat.mul_le_mul_right
  calc
    n ^ n * Nat.factorial n ≤ n ^ n * n ^ n :=
      Nat.mul_le_mul_left _ (factorial_le_self_pow n)
    _ = n ^ (2 * n) := by
      rw [← pow_add]
      congr 1
      omega

/-- The full actual labelled index bound in a real exponential form. -/
theorem labelled_overhead_le_two_rpow (n : ℕ) (hn : 1 ≤ n) :
    ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 65 * (n : ℝ)) := by
  have hpow : ((n ^ (2 * n) : ℕ) : ℝ) =
      (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using nat_power_eq_two_rpow_logb n (2 * n) hn
  have htwo : ((2 ^ (65 * n) : ℕ) : ℝ) = (2 : ℝ) ^ (65 * (n : ℝ)) := by
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
      (Real.rpow_natCast (2 : ℝ) (65 * n)).symm
  calc
    ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) ≤
        ((n ^ (2 * n) * 2 ^ (65 * n) : ℕ) : ℝ) := by
      exact_mod_cast labelled_overhead_nat_le n
    _ = (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) *
        (2 : ℝ) ^ (65 * (n : ℝ)) := by rw [Nat.cast_mul, hpow, htwo]
    _ = (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 65 * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]

end ElementaryContainerOverhead
