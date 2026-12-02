import Base

namespace MO503885

open Finset OMA.S_mo_503885

variable {G : Type} [Group G] [Fintype G]

theorem pair_convo (μ ν f : G → ℝ) :
    pair (convo μ ν) f = ∑ x, ∑ y, μ x * ν y * f (x*y) := by
  simp only [pair,convo,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simpa using (Equiv.sum_comp (Equiv.mulLeft x) (fun z ↦ μ x * ν (x⁻¹*z) * f z)).symm

theorem mass_convo (μ ν : G → ℝ) : mass (convo μ ν) = mass μ * mass ν := by
  have h := pair_convo μ ν (fun _ ↦ 1)
  simpa only [pair,mul_one, ← Finset.mul_sum, ← Finset.sum_mul, mass] using h

theorem convo_nonneg {μ ν : G → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) :
    ∀ z, 0 ≤ convo μ ν z :=
  fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hμ _) (hν _)

omit [Group G] in
theorem pair_sub_le_tv {μ ν f : G → ℝ}
    (hm : mass μ = mass ν) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    pair μ f - pair ν f ≤ tv μ ν := by
  have hh (x : G) : 2 * (μ x-ν x)*f x ≤ |μ x-ν x| + (μ x-ν x) := by
    rcases le_total (μ x) (ν x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hf0 x)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hf1 x))]
  have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hh x
  simp only [mul_sub,sub_mul, mul_assoc, Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum] at h
  change (∑ i, μ i) = (∑ i, ν i) at hm
  rw [hm,sub_self,add_zero] at h
  dsimp [pair,tv,l1]
  linarith

omit [Group G] in
theorem tv_nonneg (μ ν : G → ℝ) : 0 ≤ tv μ ν := by
  unfold tv l1
  positivity

omit [Group G] in
theorem tv_comm (μ ν : G → ℝ) : tv μ ν = tv ν μ := by
  simp only [tv,l1,abs_sub_comm (μ _) (ν _)]

omit [Group G] in
theorem tv_triangle (μ ν η : G → ℝ) : tv μ η ≤ tv μ ν + tv ν η := by
  have h := Finset.sum_le_sum fun x (_:x ∈ Finset.univ) ↦ abs_sub_le (μ x) (ν x) (η x)
  rw [Finset.sum_add_distrib] at h
  unfold tv l1
  linarith

end MO503885
