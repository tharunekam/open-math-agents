import Mathlib

namespace Research.BlockCountermodel

/-- A numerical half-density obstruction for the symmetric block construction. -/
theorem packing_lt_half {M k r g : ℕ} (hM : 4 * M < k ^ 2) (hr : 4 ≤ r)
    (hg : g ≤ 4 * r * (r - 1) * M + 4 * r * k ^ 2) :
    2 * g < (2 * r * k) ^ 2 := by
  have hrpos : 0 < r := by omega
  have hsub : 4 * r * (r - 1) * M ≤ 4 * r * r * M :=
    Nat.mul_le_mul_right M (Nat.mul_le_mul_left (4 * r) (Nat.sub_le r 1))
  have hmain : 4 * r * r * M < r * r * k ^ 2 := by
    calc
      4 * r * r * M = (r * r) * (4 * M) := by ring
      _ < (r * r) * k ^ 2 := Nat.mul_lt_mul_of_pos_left hM (Nat.mul_pos hrpos hrpos)
  have herror : 4 * r * k ^ 2 ≤ r * r * k ^ 2 := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (r * k ^ 2) hr
  nlinarith

/-- Explicit arbitrarily large parameters for the countermodel.
The quantified bound applies to every candidate number of good vertices. -/
theorem obstruction_parameters (M N : ℕ) :
    ∃ k r n : ℕ, 2 ≤ k ∧ M < k ^ 2 ∧ 4 * M < k ^ 2 ∧
      r = k ^ 3 ∧ n = 2 * r * k ∧ 4 ≤ r ∧ N ≤ n ∧
      ∀ g : ℕ, g ≤ 4 * r * (r - 1) * M + 4 * r * k ^ 2 → 2 * g < n ^ 2 := by
  let k := 2 * (M + 1) + N + 2
  let r := k ^ 3
  let n := 2 * r * k
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkM : 2 * (M + 1) ≤ k := by dsimp [k]; omega
  have hM : 4 * M < k ^ 2 := by nlinarith [sq_nonneg (M : ℤ)]
  have hr : 4 ≤ r := by
    dsimp [r]
    have h := Nat.pow_le_pow_left hk 3
    norm_num at h
    omega
  have hNk : N ≤ k := by dsimp [k]; omega
  have hkn : k ≤ n := by
    dsimp [n]
    have h := Nat.mul_le_mul_right k (show 1 ≤ 2 * r by omega)
    simpa using h
  refine ⟨k, r, n, hk, by omega, hM, rfl, rfl, hr, hNk.trans hkn, ?_⟩
  intro g hg
  exact packing_lt_half hM hr hg

end Research.BlockCountermodel
