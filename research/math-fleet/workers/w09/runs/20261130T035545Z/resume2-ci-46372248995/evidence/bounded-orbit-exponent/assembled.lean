import Mathlib

/-!
Exact numerical bounds used by the bounded-orbit counting transfer.

This standalone candidate is not yet compiled. It makes no assertion of the
large-orbit generator theorem, the container construction, or the H2 target.
The monotone error function may take arbitrary real values.
-/

namespace BoundedOrbitExponent

/-- The small-support square and large-support linear cost fit inside the
ambient square. The discarded term is `d₁ * d₂`, which is nonnegative. -/
theorem degree_square_budget (d₁ d₂ n : ℕ) (hn : n = d₁ + d₂) :
    (d₁ : ℝ) ^ 2 + (n : ℝ) * d₂ ≤ (n : ℝ) ^ 2 := by
  have hn' : (n : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hn
  rw [hn']
  nlinarith [mul_nonneg (Nat.cast_nonneg d₁ : (0 : ℝ) ≤ d₁)
    (Nat.cast_nonneg d₂ : (0 : ℝ) ≤ d₂)]

/-- A tuple of length at most `d₂ / 32`, together with the small-support
bound, preserves the exact quadratic coefficient `1 / 16`. -/
theorem small_large_exponent_budget (d₁ d₂ n k : ℕ)
    (hn : n = d₁ + d₂) (hk : 32 * k ≤ d₂)
    (g : ℕ → ℝ) (hg : Monotone g) :
    (d₁ : ℝ) ^ 2 / 16 + g d₁ + (2 * (n : ℝ)) * k ≤
      (n : ℝ) ^ 2 / 16 + g n := by
  have hd₁ : d₁ ≤ n := by omega
  have hg' : g d₁ ≤ g n := hg hd₁
  have hk' : (32 : ℝ) * k ≤ d₂ := by exact_mod_cast hk
  have hnk := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hquad := degree_square_budget d₁ d₂ n hn
  nlinarith

/-- Convert a finite kernel-plus-lifts counting bound to the exact real
exponential estimate. All structural and generator hypotheses are explicit. -/
theorem count_of_kernel_lifts (f a m d₁ d₂ n k : ℕ)
    (hn : n = d₁ + d₂) (hk : 32 * k ≤ d₂)
    (g : ℕ → ℝ) (hg : Monotone g)
    (hcount : f ≤ a * m ^ k)
    (ha : (a : ℝ) ≤ (2 : ℝ) ^ ((d₁ : ℝ) ^ 2 / 16 + g d₁))
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ))) :
    (f : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n) := by
  have hcount' : (f : ℝ) ≤ (a : ℝ) * (m : ℝ) ^ k := by
    exact_mod_cast hcount
  have hmpow : (m : ℝ) ^ k ≤ (2 : ℝ) ^ ((2 * (n : ℝ)) * (k : ℝ)) := by
    calc
      _ ≤ ((2 : ℝ) ^ (2 * (n : ℝ))) ^ k :=
        pow_le_pow_left₀ (by positivity) hm _
      _ = _ := by
        rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))
          (2 * (n : ℝ)) (k : ℝ),
          Real.rpow_natCast ((2 : ℝ) ^ (2 * (n : ℝ))) k]
  calc
    (f : ℝ) ≤ (a : ℝ) * (m : ℝ) ^ k := hcount'
    _ ≤ (2 : ℝ) ^ ((d₁ : ℝ) ^ 2 / 16 + g d₁) *
        (2 : ℝ) ^ ((2 * (n : ℝ)) * (k : ℝ)) :=
      mul_le_mul ha hmpow (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((d₁ : ℝ) ^ 2 / 16 + g d₁ +
        (2 * (n : ℝ)) * (k : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact small_large_exponent_budget d₁ d₂ n k hn hk g hg

/-- The elementary container coefficient `65`, with the existing logarithm
estimate, contributes at most `73 * n * sqrt n` to the exponent. -/
theorem container_overhead_exponent (n : ℕ) (hn : 1 ≤ n)
    (l : ℝ) (hl : l ≤ 4 * Real.sqrt (n : ℝ)) :
    2 * (n : ℝ) * l + 65 * (n : ℝ) ≤
      73 * (n : ℝ) * Real.sqrt (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn'
  have hlog := mul_le_mul_of_nonneg_left hl
    (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
  have hlinear := mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ 65 * (n : ℝ) by positivity)
  nlinarith

/-- Absorb the labelled-partition and container overhead without any
nonnegativity assumption on the error term. -/
theorem absorb_container_overhead (f n : ℕ) (hn : 1 ≤ n)
    (g l : ℝ) (hl : l ≤ 4 * Real.sqrt (n : ℝ))
    (hcount : (f : ℝ) ≤ (2 : ℝ) ^
      ((n : ℝ) ^ 2 / 16 + g + 2 * (n : ℝ) * l + 65 * (n : ℝ))) :
    (f : ℝ) ≤ (2 : ℝ) ^
      ((n : ℝ) ^ 2 / 16 + g + 73 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
  apply hcount.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hcost := container_overhead_exponent n hn l hl
  linarith

end BoundedOrbitExponent


/-!
Explicit expected types for all five public exponent declarations.
This fragment is appended to the exact corrected source identified in the
packet metadata. All theorem references are root-qualified. No compilation
or actual axiom report is claimed by preparing these declarations.
-/

namespace OMA.Research.BoundedOrbitExponent.Guards

theorem degree_square_budget (d₁ d₂ n : ℕ) (hn : n = d₁ + d₂) :
    (d₁ : ℝ) ^ 2 + (n : ℝ) * d₂ ≤ (n : ℝ) ^ 2 :=
  _root_.BoundedOrbitExponent.degree_square_budget d₁ d₂ n hn

theorem small_large_exponent_budget (d₁ d₂ n k : ℕ)
    (hn : n = d₁ + d₂) (hk : 32 * k ≤ d₂)
    (g : ℕ → ℝ) (hg : Monotone g) :
    (d₁ : ℝ) ^ 2 / 16 + g d₁ + (2 * (n : ℝ)) * k ≤
      (n : ℝ) ^ 2 / 16 + g n :=
  _root_.BoundedOrbitExponent.small_large_exponent_budget d₁ d₂ n k hn hk g hg

theorem count_of_kernel_lifts (f a m d₁ d₂ n k : ℕ)
    (hn : n = d₁ + d₂) (hk : 32 * k ≤ d₂)
    (g : ℕ → ℝ) (hg : Monotone g)
    (hcount : f ≤ a * m ^ k)
    (ha : (a : ℝ) ≤ (2 : ℝ) ^ ((d₁ : ℝ) ^ 2 / 16 + g d₁))
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ))) :
    (f : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n) :=
  _root_.BoundedOrbitExponent.count_of_kernel_lifts
    f a m d₁ d₂ n k hn hk g hg hcount ha hm

theorem container_overhead_exponent (n : ℕ) (hn : 1 ≤ n)
    (l : ℝ) (hl : l ≤ 4 * Real.sqrt (n : ℝ)) :
    2 * (n : ℝ) * l + 65 * (n : ℝ) ≤
      73 * (n : ℝ) * Real.sqrt (n : ℝ) :=
  _root_.BoundedOrbitExponent.container_overhead_exponent n hn l hl

theorem absorb_container_overhead (f n : ℕ) (hn : 1 ≤ n)
    (g l : ℝ) (hl : l ≤ 4 * Real.sqrt (n : ℝ))
    (hcount : (f : ℝ) ≤ (2 : ℝ) ^
      ((n : ℝ) ^ 2 / 16 + g + 2 * (n : ℝ) * l + 65 * (n : ℝ))) :
    (f : ℝ) ≤ (2 : ℝ) ^
      ((n : ℝ) ^ 2 / 16 + g + 73 * (n : ℝ) * Real.sqrt (n : ℝ)) :=
  _root_.BoundedOrbitExponent.absorb_container_overhead f n hn g l hl hcount

end OMA.Research.BoundedOrbitExponent.Guards


#print axioms _root_.BoundedOrbitExponent.degree_square_budget
#print axioms _root_.OMA.Research.BoundedOrbitExponent.Guards.degree_square_budget
#print axioms _root_.BoundedOrbitExponent.small_large_exponent_budget
#print axioms _root_.OMA.Research.BoundedOrbitExponent.Guards.small_large_exponent_budget
#print axioms _root_.BoundedOrbitExponent.count_of_kernel_lifts
#print axioms _root_.OMA.Research.BoundedOrbitExponent.Guards.count_of_kernel_lifts
#print axioms _root_.BoundedOrbitExponent.container_overhead_exponent
#print axioms _root_.OMA.Research.BoundedOrbitExponent.Guards.container_overhead_exponent
#print axioms _root_.BoundedOrbitExponent.absorb_container_overhead
#print axioms _root_.OMA.Research.BoundedOrbitExponent.Guards.absorb_container_overhead
