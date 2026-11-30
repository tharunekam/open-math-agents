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
