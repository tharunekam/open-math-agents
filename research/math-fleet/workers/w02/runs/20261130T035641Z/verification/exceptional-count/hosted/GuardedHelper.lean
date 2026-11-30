import FleetResearchReplay.AcceptedBounds

/-! Exceptional indices for the triangle-free chromatic threshold.
AcceptedBounds imports the pinned parent reduction and exposes the positivity and weak monotonicity
lemma from the previously kernel-checked owner proof. -/

namespace Erdos1013Exceptional

open scoped BigOperators

/-- Number of strict multiplicative jumps among the transitions indexed from 0 through N−1. -/
def jumpCount (a : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | N + 1 => jumpCount a m N + if (m + 1) * a N < m * a (N + 1) then 1 else 0

theorem jumpCount_eq_sum (a : ℕ → ℕ) (m N : ℕ) :
    jumpCount a m N = ∑ k ∈ Finset.range N, if (m + 1) * a k < m * a (k + 1) then 1 else 0 := by
  induction N with
  | zero => simp [jumpCount]
  | succ N ih => rw [jumpCount, Finset.sum_range_succ, ih]

/-- Each counted jump incurs one factor of (m+1)/m in the endpoint ratio.
The natural-number formulation also holds when m or the starting value is zero. -/
theorem jumpCount_product (a : ℕ → ℕ) (m : ℕ) (hmono : ∀ k, a k ≤ a (k + 1)) (N : ℕ) :
    a 0 * (m + 1) ^ jumpCount a m N ≤ a N * m ^ jumpCount a m N := by
  induction N with
  | zero => simp [jumpCount]
  | succ k ih =>
    by_cases h : (m + 1) * a k < m * a (k + 1)
    · rw [jumpCount, if_pos h]
      calc
        a 0 * (m + 1) ^ (jumpCount a m k + 1)
            = (a 0 * (m + 1) ^ jumpCount a m k) * (m + 1) := by ring
        _ ≤ (a k * m ^ jumpCount a m k) * (m + 1) := Nat.mul_le_mul_right _ ih
        _ = ((m + 1) * a k) * m ^ jumpCount a m k := by ring
        _ ≤ (m * a (k + 1)) * m ^ jumpCount a m k := Nat.mul_le_mul_right _ h.le
        _ = a (k + 1) * m ^ (jumpCount a m k + 1) := by ring
    · simp only [jumpCount, if_neg h, Nat.add_zero]
      exact ih.trans (Nat.mul_le_mul_right _ (hmono k))

theorem eventually_no_jump_iff_stable (a : ℕ → ℕ) (m : ℕ) :
    (∃ K, ∀ k, K ≤ k → m * a (k + 1) ≤ (m + 1) * a k) ↔
    ∃ K, ∀ k, K ≤ k → jumpCount a m k = jumpCount a m K := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, ?_⟩
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction d with
    | zero => simp
    | succ d ih =>
      change jumpCount a m (K + d) +
        (if (m + 1) * a (K + d) < m * a ((K + d) + 1) then 1 else 0) = jumpCount a m K
      rw [if_neg (not_lt.mpr (hK (K + d) (by omega))), Nat.add_zero]
      exact ih
  · rintro ⟨K, hK⟩
    refine ⟨K, ?_⟩
    intro k hk
    by_contra! h
    have hk' := hK (k + 1) (by omega)
    rw [jumpCount, if_pos h] at hk'
    have hk₀ := hK k hk
    omega

/-- The official upper-ratio leaf is equivalent to eventual constancy of every count. -/
theorem h2_iff_counts_stabilize :
    OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H2 ↔
    ∀ m : ℕ, 1 ≤ m → ∃ K, ∀ k, K ≤ k →
      jumpCount Erdos1013.h3 m k = jumpCount Erdos1013.h3 m K := by
  constructor
  · intro h m hm
    exact (eventually_no_jump_iff_stable Erdos1013.h3 m).mp (h m hm)
  · intro h m hm
    exact (eventually_no_jump_iff_stable Erdos1013.h3 m).mpr (h m hm)

/-- Count the transitions indexed 1 through K in the actual triangle-free graph threshold. -/
noncomputable def h3JumpCount (m K : ℕ) : ℕ := jumpCount (fun k => Erdos1013.h3 (k + 1)) m K

theorem h3_jumpCount_product (m K : ℕ) :
    (m + 1) ^ h3JumpCount m K ≤ Erdos1013.h3 (K + 1) * m ^ h3JumpCount m K := by
  have hmono (k : ℕ) : Erdos1013.h3 (k + 1) ≤ Erdos1013.h3 ((k + 1) + 1) :=
    (FleetResearchReplay.h3_bounds (k + 1) (by omega)).2
  have h1 : 1 ≤ Erdos1013.h3 1 := (FleetResearchReplay.h3_bounds 1 (by decide)).1
  calc
    (m + 1) ^ h3JumpCount m K = 1 * (m + 1) ^ h3JumpCount m K := (one_mul _).symm
    _ ≤ Erdos1013.h3 1 * (m + 1) ^ h3JumpCount m K := Nat.mul_le_mul_right _ h1
    _ ≤ Erdos1013.h3 (K + 1) * m ^ h3JumpCount m K :=
      jumpCount_product (fun k => Erdos1013.h3 (k + 1)) m hmono K

/-- The actual count of exceptional indices satisfies a logarithmic endpoint bound. -/
theorem h3_jumpCount_log (m K : ℕ) (hm : 0 < m) :
    (h3JumpCount m K : ℝ) * Real.log (((m : ℝ) + 1) / m) ≤ Real.log (Erdos1013.h3 (K + 1)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : ((m : ℝ) + 1) ^ h3JumpCount m K ≤
      (Erdos1013.h3 (K + 1) : ℝ) * (m : ℝ) ^ h3JumpCount m K := by
    exact_mod_cast h3_jumpCount_product m K
  have ratio_pos : 0 < ((m : ℝ) + 1) / m := by positivity
  have hpow : (((m : ℝ) + 1) / m) ^ h3JumpCount m K ≤ (Erdos1013.h3 (K + 1) : ℝ) := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hmR _)).mpr hcast
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos ratio_pos _) hpow

end Erdos1013Exceptional

namespace Erdos1013ExceptionalAudit

open Erdos1013Exceptional

example (a : ℕ → ℕ) (m N : ℕ) (hm : ∀ k, a k ≤ a (k + 1)) :
    a 0 * (m + 1) ^ jumpCount a m N ≤ a N * m ^ jumpCount a m N :=
  jumpCount_product a m hm N

example : _root_.OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H2 ↔
    ∀ m : ℕ, 1 ≤ m → ∃ K, ∀ k, K ≤ k →
      jumpCount Erdos1013.h3 m k = jumpCount Erdos1013.h3 m K :=
  h2_iff_counts_stabilize

example (m K : ℕ) :
    (m + 1) ^ h3JumpCount m K ≤ Erdos1013.h3 (K + 1) * m ^ h3JumpCount m K :=
  h3_jumpCount_product m K

example (m K : ℕ) (hm : 0 < m) :
    (h3JumpCount m K : ℝ) * Real.log (((m : ℝ) + 1) / m) ≤
      Real.log (Erdos1013.h3 (K + 1)) :=
  h3_jumpCount_log m K hm

#print axioms Erdos1013Exceptional.jumpCount_eq_sum
#print axioms Erdos1013Exceptional.jumpCount_product
#print axioms Erdos1013Exceptional.eventually_no_jump_iff_stable
#print axioms Erdos1013Exceptional.h2_iff_counts_stabilize
#print axioms Erdos1013Exceptional.h3_jumpCount_product
#print axioms Erdos1013Exceptional.h3_jumpCount_log

end Erdos1013ExceptionalAudit
