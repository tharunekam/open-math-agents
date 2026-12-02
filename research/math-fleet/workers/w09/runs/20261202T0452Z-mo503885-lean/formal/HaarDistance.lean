import MeasureTools

noncomputable section

namespace MO503885
namespace HaarDistance

open Finset Classical OMA.S_mo_503885
variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
private theorem haar_nn (H : Subgroup G) (x : G) : 0 ≤ unifOn H x := by
  classical
  unfold unifOn
  split <;> positivity

private theorem card_positive (H : Subgroup G) : (0 : ℝ) < Nat.card H := by
  exact_mod_cast Nat.card_pos

private theorem card_sum (H : Subgroup G) :
    (∑ x : G, if x ∈ H then (1 : ℝ) else 0) = Nat.card H := by
  classical
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem haar_mass (H : Subgroup G) : mass (unifOn H) = 1 := by
  classical
  unfold mass unifOn
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  have hcard : (univ.filter (fun x : G ↦ x ∈ H)).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  have hp := card_positive H
  field_simp

omit [Group G] in
private theorem tv_overlap (μ ν : G → ℝ) (hm : mass μ = 1) (hn : mass ν = 1) :
    tv μ ν = 1 - ∑ x, min (μ x) (ν x) := by
  have hp (x : G) : |μ x - ν x| = μ x + ν x - 2 * min (μ x) (ν x) := by
    rcases le_total (μ x) (ν x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  unfold tv l1
  simp_rw [hp]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  change (mass μ + mass ν - 2 * _) / 2 = _
  rw [hm, hn]
  ring

theorem normalized_profile_near_haar (f : G → ℝ) (H : Subgroup G)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hF : 0 < mass f)
    (t : ℝ) (ht : 0 ≤ t)
    (hout : (∑ x : G, if x ∈ H then 0 else f x) ≤ t * mass f)
    (hholes : (∑ x : G, if x ∈ H then 1 - f x else 0) ≤ t * mass f) :
    tv (fun x ↦ f x / mass f) (unifOn H) ≤ t := by
  classical
  let F := mass f
  let N : ℝ := Nat.card H
  let I : ℝ := ∑ x : G, if x ∈ H then f x else 0
  have hF0 : 0 < F := hF
  have hN0 : 0 < N := card_positive H
  have hsplit : I + (∑ x : G, if x ∈ H then 0 else f x) = F := by
    dsimp [I, F, mass]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ H <;> simp [hx]
  have hfill : I + (∑ x : G, if x ∈ H then 1 - f x else 0) = N := by
    dsimp [I, N]
    rw [← card_sum H, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ H <;> simp [hx]
  have hprob : mass (fun x ↦ f x / mass f) = 1 := by
    unfold mass
    dsimp
    rw [← sum_div]
    exact div_self (ne_of_gt hF)
  rw [tv_overlap _ _ hprob (haar_mass H)]
  suffices 1 - t ≤ ∑ x, min (f x / F) (unifOn H x) by
    change 1 - (∑ x, min (f x / F) (unifOn H x)) ≤ t
    linarith
  rcases le_total N F with hNF | hFN
  · have hp (x : G) : (if x ∈ H then f x else 0) / F ≤
        min (f x / F) (unifOn H x) := by
      by_cases hx : x ∈ H
      · simp only [if_pos hx, unifOn]
        apply le_min le_rfl
        calc f x / F ≤ 1 / F := div_le_div_of_nonneg_right (hf1 x) hF0.le
             _ ≤ 1 / N := one_div_le_one_div_of_le hN0 hNF
      · simp only [if_neg hx, zero_div, unifOn]
        exact le_min (div_nonneg (hf0 x) hF0.le) le_rfl
    have hs := sum_le_sum fun x (_ : x ∈ univ) ↦ hp x
    rw [← sum_div] at hs
    have hIF : 1 - t ≤ I / F := by
      apply (le_div_iff₀ hF0).2
      dsimp [F] at hsplit ⊢
      nlinarith
    exact hIF.trans hs
  · have hp (x : G) : (if x ∈ H then f x else 0) / N ≤
        min (f x / F) (unifOn H x) := by
      by_cases hx : x ∈ H
      · simp only [if_pos hx, unifOn]
        apply le_min
        · exact div_le_div_of_nonneg_left (hf0 x) hF0 hFN
        · exact div_le_div_of_nonneg_right (hf1 x) hN0.le
      · simp only [if_neg hx, zero_div, unifOn]
        exact le_min (div_nonneg (hf0 x) hF0.le) le_rfl
    have hs := sum_le_sum fun x (_ : x ∈ univ) ↦ hp x
    rw [← sum_div] at hs
    have hIN : 1 - t ≤ I / N := by
      apply (le_div_iff₀ hN0).2
      have hprod := mul_le_mul_of_nonneg_left hFN ht
      change t * mass f ≤ t * N at hprod
      nlinarith
    exact hIN.trans hs

theorem clipping_mixture_distance (μ : G → ℝ) (C : Clipping μ) (H : Subgroup G) :
    tv μ (unifOn H) ≤ mass C.r + (1 - mass C.r) *
      tv (fun x ↦ C.f x / mass C.f) (unifOn H) := by
  have hβ0 : 0 ≤ mass C.r := sum_nonneg fun x _ ↦ C.r0 x
  have ha0 : 0 ≤ 1 - mass C.r := by linarith [C.beta_le]
  have hF : 0 < mass C.f := by
    by_contra hn
    have hm := mul_nonpos_of_nonneg_of_nonpos C.hpos.le (le_of_not_gt hn)
    linarith [C.a_eq, C.beta_le]
  have hscale (x : G) : C.h * C.f x = (1 - mass C.r) * (C.f x / mass C.f) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff (ne_of_gt hF)).2
    nlinarith [congrArg (fun z : ℝ ↦ z * C.f x) C.a_eq]
  have hp (x : G) : |μ x - unifOn H x| ≤
      (1 - mass C.r) * |C.f x / mass C.f - unifOn H x| +
        C.r x + mass C.r * unifOn H x := by
    have hi : μ x - unifOn H x =
        (1 - mass C.r) * (C.f x / mass C.f - unifOn H x) +
          (C.r x - mass C.r * unifOn H x) := by
      rw [C.split, hscale]
      ring
    rw [hi]
    have hrest := abs_sub (C.r x) (mass C.r * unifOn H x)
    rw [abs_of_nonneg (C.r0 x), abs_of_nonneg (mul_nonneg hβ0 (haar_nn H x))] at hrest
    calc
      _ ≤ |(1 - mass C.r) * (C.f x / mass C.f - unifOn H x)| +
          |C.r x - mass C.r * unifOn H x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg ha0]; linarith
  have h := sum_le_sum fun x (_ : x ∈ univ) ↦ hp x
  simp only [sum_add_distrib, ← mul_sum] at h
  change l1 (fun x ↦ μ x - unifOn H x) ≤
    (1 - mass C.r) * l1 (fun x ↦ C.f x / mass C.f - unifOn H x) +
      mass C.r + mass C.r * mass (unifOn H) at h
  rw [haar_mass, mul_one] at h
  unfold tv
  linarith

end HaarDistance

open Finset Classical OMA.S_mo_503885

theorem clipping_haar_weighted_distance {G : Type} [Group G] [Fintype G]
    (μ : G → ℝ) (C : Clipping μ) (H : Subgroup G) (B : ℝ)
    (hout : (∑ x : G, if x ∈ H then 0 else C.f x) ≤ B)
    (hholes : (∑ x : G, if x ∈ H then 1 - C.f x else 0) ≤ B) :
    tv μ (unifOn H) ≤ mass C.r + C.h * B := by
  classical
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun x _ ↦ by
    by_cases hx : x ∈ H
    · simp [hx]
    · simpa [hx] using C.f0 x) hout
  have hF : 0 < mass C.f := by
    by_contra hn
    have hz := mul_nonpos_of_nonneg_of_nonpos C.hpos.le (le_of_not_gt hn)
    linarith [C.a_eq, C.beta_le]
  have heq : B / mass C.f * mass C.f = B := div_mul_cancel₀ B (ne_of_gt hF)
  have h1 := HaarDistance.normalized_profile_near_haar C.f H C.f0 C.f1 hF
    (B / mass C.f) (div_nonneg hB0 hF.le) (by simpa [heq] using hout)
      (by simpa [heq] using hholes)
  have h2 := HaarDistance.clipping_mixture_distance μ C H
  have ha : 0 ≤ 1 - mass C.r := by linarith [C.beta_le]
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have heq2 : (1 - mass C.r) * (B / mass C.f) = C.h * B := by
    rw [← C.a_eq]
    field_simp
  rw [heq2] at h3
  linarith

end MO503885
