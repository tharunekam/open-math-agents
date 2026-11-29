import Mathlib

namespace Research.Green65
open Finset

def prefixSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, a i

lemma prefix_succ (a : ℕ → ℝ) (n : ℕ) :
    prefixSum a (n + 1) = prefixSum a n + a n := by
  simp [prefixSum, Finset.sum_range_succ]

lemma prefix_one (n : ℕ) : prefixSum (fun _ => (1 : ℝ)) n = (n : ℝ) := by
  simp [prefixSum]

-- The last weight is a sentinel. No monotonicity is needed for this identity.
lemma abel_identity (a w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, w i * a i) = w n * prefixSum a n +
      ∑ i ∈ range n, (w i - w (i + 1)) * prefixSum a (i + 1) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    change (∑ i ∈ range (n + 1), w i * a i) = w (n + 1) * prefixSum a (n + 1) +
      ∑ i ∈ range (n + 1), (w i - w (i + 1)) * prefixSum a (i + 1)
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, prefix_succ]
    ring

-- Only prefixes at active weight jumps (plus the endpoint) need a bound.
lemma weighted_prefix_bound (a w : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hw : Antitone w) (hw0 : 0 ≤ w n)
    (hpN : |prefixSum a n| ≤ B * (n : ℝ))
    (hp : ∀ i < n, w i ≠ w (i + 1) → |prefixSum a (i + 1)| ≤ B * ((i + 1 : ℕ) : ℝ)) :
    |∑ i ∈ range n, w i * a i| ≤ B * ∑ i ∈ range n, w i := by
  have mass := abel_identity (fun _ => (1 : ℝ)) w n
  simp only [mul_one, prefix_one] at mass
  rw [abel_identity]
  calc
    _ ≤ |w n * prefixSum a n| + |∑ i ∈ range n, (w i - w (i + 1)) * prefixSum a (i + 1)| := abs_add_le _ _
    _ ≤ w n * (B * (n : ℝ)) + ∑ i ∈ range n, (w i - w (i + 1)) * (B * ((i + 1 : ℕ) : ℝ)) := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg hw0]
        exact mul_le_mul_of_nonneg_left hpN hw0
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro i hi
        have hd : 0 ≤ w i - w (i + 1) := sub_nonneg.mpr (hw (Nat.le_succ i))
        rw [abs_mul, abs_of_nonneg hd]
        by_cases h : w i = w (i + 1)
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hp i (Finset.mem_range.mp hi) h) hd
    _ = B * (w n * (n : ℝ) + ∑ i ∈ range n, (w i - w (i + 1)) * ((i + 1 : ℕ) : ℝ)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        ring
    _ = B * ∑ i ∈ range n, w i := by rw [← mass]

lemma capped_weight_bound (a w : ℕ → ℝ) (m n : ℕ) (B C : ℝ)
    (hm : m ≤ n) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : ∀ k, m ≤ k → k ≤ n → |prefixSum a k| ≤ B * (k : ℝ))
    (he : ∀ i < m, |a i| ≤ C) :
    |∑ i ∈ range n, w i * a i| ≤ B * (∑ i ∈ range n, w i) + C * ∑ i ∈ range m, w i := by
  let v : ℕ → ℝ := fun i => w (max i m)
  have hv : Antitone v := fun i j hij => hw (max_le_max hij le_rfl)
  have hv_le (i : ℕ) : v i ≤ w i := hw (le_max_left i m)
  have hv0 (i : ℕ) : 0 ≤ v i := hw0 _
  have hflat (i : ℕ) (hi : i < m) : v i = v (i + 1) := by
    dsimp [v]
    rw [max_eq_right (by omega : i ≤ m), max_eq_right (by omega : i + 1 ≤ m)]
  have hb := weighted_prefix_bound a v n B hv (hv0 n) (hp n hm le_rfl) (by
    intro i hi hne
    have hmi : m ≤ i := le_of_not_gt (fun h => hne (hflat i h))
    exact hp (i + 1) (by omega) (by omega))
  have hsum : ∑ i ∈ range n, v i ≤ ∑ i ∈ range n, w i :=
    Finset.sum_le_sum (fun i _ => hv_le i)
  have hcor : (∑ i ∈ range n, (w i - v i) * a i) = ∑ i ∈ range m, (w i - v i) * a i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hm)
    intro i _ hi
    have hmi : m ≤ i := by simpa [Finset.mem_range] using hi
    simp [v, max_eq_left hmi]
  have hc : |∑ i ∈ range m, (w i - v i) * a i| ≤ C * ∑ i ∈ range m, w i := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i hi
    have hd : 0 ≤ w i - v i := sub_nonneg.mpr (hv_le i)
    rw [abs_mul, abs_of_nonneg hd]
    calc
      _ ≤ (w i - v i) * C := mul_le_mul_of_nonneg_left (he i (Finset.mem_range.mp hi)) hd
      _ ≤ w i * C := mul_le_mul_of_nonneg_right (sub_le_self _ (hv0 i)) hC
      _ = C * w i := mul_comm _ _
  have hsplit : (∑ i ∈ range n, w i * a i) = (∑ i ∈ range n, v i * a i) + ∑ i ∈ range n, (w i - v i) * a i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit, hcor]
  exact (abs_add_le _ _).trans (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hsum hB)) hc)

#print axioms capped_weight_bound
end Research.Green65
