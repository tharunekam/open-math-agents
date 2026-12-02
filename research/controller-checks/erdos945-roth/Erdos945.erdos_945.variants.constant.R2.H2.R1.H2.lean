import OMAReductions.R_Erdos945_erdos_945_variants_constant_R2_H2_R1
import Mathlib.Combinatorics.Additive.Corner.Roth

/-! The interval form of Roth's theorem used in @git-xuan's reduction. -/
-- Credit: @git-xuan for the reduction and the fixed-density Roth argument.
open Finset

theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_constant_R2_H2_R1.H2 := by
  classical
  refine ⟨cornersTheoremBound ((1 / 16 : ℝ) / 3), ?_⟩
  intro n k hk s hs hsize
  have bounds (v : ℕ) (hv : v ∈ s) : n < v ∧ v ≤ n + 16 * k :=
    Finset.mem_Ioc.mp (hs hv)
  let A := s.image (fun v => v - (n + 1))
  have hrange : A ⊆ Finset.range (16 * k) := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    have := bounds v hv
    exact Finset.mem_range.mpr (by omega)
  have hcard : A.card = s.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := bounds x hx
    have hy' := bounds y hy
    change x - (n + 1) = y - (n + 1) at hxy
    omega
  have hdensity : (1 / 16 : ℝ) * ((16 * k : ℕ) : ℝ) ≤ (A.card : ℝ) := by
    rw [hcard]
    have hle : (k : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hsize.le
    push_cast
    linarith
  have hRoth := roth_3ap_theorem_nat (n := 16 * k) (1 / 16) (by norm_num)
    (by omega) A hrange hdensity
  have lift (i : ℕ) (hi : i ∈ A) : i + (n + 1) ∈ s := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    have hlower : n + 1 ≤ v := (bounds v hv).1
    simpa only [Nat.sub_add_cancel hlower] using hv
  by_contra hno
  apply hRoth
  intro a ha b hb c hc hsum
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · apply hno
    refine ⟨a + (n + 1), b - a, by omega, lift a ha, ?_, ?_⟩
    · rw [show a + (n + 1) + (b - a) = b + (n + 1) by omega]
      exact lift b hb
    · rw [show a + (n + 1) + 2 * (b - a) = c + (n + 1) by omega]
      exact lift c hc
  · apply hno
    refine ⟨c + (n + 1), b - c, by omega, lift c hc, ?_, ?_⟩
    · rw [show c + (n + 1) + (b - c) = b + (n + 1) by omega]
      exact lift b hb
    · rw [show c + (n + 1) + 2 * (b - c) = a + (n + 1) by omega]
      exact lift a ha
