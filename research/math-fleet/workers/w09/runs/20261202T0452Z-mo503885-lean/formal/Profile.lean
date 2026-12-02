import Base

noncomputable section
namespace MO503885
open Finset

variable {G : Type} [Group G] [Fintype G]

def profileQ (f : G → ℝ) (x : G) : ℝ :=
  (∑ y, f y * f (x*y)) / mass f

def profileS (f : G → ℝ) (x : G) : ℝ := 1-profileQ f x

theorem sum_left_shift (t : G → ℝ) (x : G) : (∑ y, t (x*y)) = ∑ y, t y :=
  Equiv.sum_comp (Equiv.mulLeft x) t

theorem sum_right_shift (t : G → ℝ) (x : G) : (∑ y, t (y*x)) = ∑ y, t y :=
  Equiv.sum_comp (Equiv.mulRight x) t

theorem mass_q (f : G → ℝ) (hp : 0 < mass f) (x : G) :
    mass f * profileQ f x = ∑ y, f y*f (x*y) := by
  unfold profileQ
  field_simp

theorem mass_s (f : G → ℝ) (hp : 0 < mass f) (x : G) :
    mass f * profileS f x = ∑ y, f y*(1-f (x*y)) := by
  rw [profileS, mul_sub, mul_one, mass_q f hp]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mass]

theorem q_nonneg (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (hp : 0 < mass f) (x : G) :
    0 ≤ profileQ f x := div_nonneg (Finset.sum_nonneg fun y _ ↦ mul_nonneg (h0 y) (h0 _)) hp.le

theorem s_nonneg (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hp : 0 < mass f) (x : G) : 0 ≤ profileS f x := by
  apply nonneg_of_mul_nonneg_right (a := mass f) _ hp
  rw [mass_s f hp]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (h0 y) (sub_nonneg.mpr (h1 _))

theorem s_min (f : G → ℝ) (hp : 0 < mass f) (x : G) :
    profileS f 1 ≤ profileS f x := by
  apply (mul_le_mul_iff_right₀ hp).mp
  simp only [profileS, mul_sub, mul_one, mass_q f hp, one_mul]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun y _ ↦
      show 2*(f y*f (x*y)) ≤ f y^2 + f (x*y)^2 by nlinarith [sq_nonneg (f y-f (x*y))])
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_left_shift (fun y ↦ f y^2) x] at h
  simpa only [← sq] using (show (mass f - ∑ y, f y^2) ≤ mass f - ∑ y, f y*f (x*y) by linarith)

theorem s_inv (f : G → ℝ) (x : G) : profileS f x⁻¹ = profileS f x := by
  have h := sum_left_shift (fun y ↦ f y*f (x⁻¹*y)) x
  simp only [inv_mul_cancel_left] at h
  unfold profileS profileQ
  rw [← h]
  simp only [mul_comm]

theorem s_triangle (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hp : 0 < mass f) (x z : G) : profileS f (x*z) ≤ profileS f x + profileS f z := by
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add, mass_s f hp, mass_s f hp, mass_s f hp]
  rw [← sum_left_shift (fun y ↦ f y*(1-f (x*y))) z, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  rw [mul_assoc]
  have hA := mul_nonneg (mul_nonneg (h0 (z*y)) (sub_nonneg.mpr (h1 y))) (sub_nonneg.mpr (h1 (x*(z*y))))
  have hB := mul_nonneg (mul_nonneg (h0 y) (h0 (x*(z*y)))) (sub_nonneg.mpr (h1 (z*y)))
  linarith only [show 0 ≤ f (z*y)*(1-f (x*(z*y)))+f y*(1-f (z*y))-f y*(1-f (x*(z*y))) by nlinarith only [hA,hB]]

theorem sum_q (f : G → ℝ) (hp : 0 < mass f) : (∑ x, profileQ f x) = mass f := by
  apply (mul_right_inj' hp.ne').mp
  rw [Finset.mul_sum]
  simp only [mass_q f hp]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_right_shift f]
  rw [← Finset.sum_mul]
  rfl

theorem sum_complement_q (f : G → ℝ) (hp : 0 < mass f) :
    (∑ x, (1-f x)*profileQ f x) = pair f (profileS f) := by
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, pair, profileS, mul_sub, mul_one,
    sum_q f hp, mass]

end MO503885
