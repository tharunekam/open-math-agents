import Profile
import MeasureTools

noncomputable section
namespace MO503885
open Finset OMA.S_mo_503885

variable {G : Type} [Group G] [Fintype G]

theorem clipping_mass_pos {μ : G → ℝ} (C : Clipping μ) : 0 < mass C.f := by
  by_contra! hh
  have h := mul_nonpos_of_nonneg_of_nonpos C.hpos.le hh
  linarith only [h,C.a_eq,C.beta_le]

theorem profile_delta_identity (f : G → ℝ) (hp : 0 < mass f) (x : G) :
    mass f*(profileS f x-profileS f 1) = ∑ y, f y*(f y-f (x*y)) := by
  simp only [profileS, sub_sub_sub_cancel_left, mul_sub, mass_q f hp, one_mul,
    Finset.sum_sub_distrib]

theorem clipping_delta {μ : G → ℝ} (C : Clipping μ) (x : G) :
    (C.h*mass C.f)*(profileS C.f x-profileS C.f 1) ≤
      ∑ y, μ y*(C.f y-C.f (x*y)) := by
  rw [mul_assoc,profile_delta_identity C.f (clipping_mass_pos C),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  have hr : 0 ≤ C.r y*(1-C.f (x*y)) := mul_nonneg (C.r0 _) (sub_nonneg.mpr (C.f1 _))
  rw [C.split y]
  nlinarith only [hr,C.onexcess y]

theorem clipping_energy {μ : G → ℝ} (C : Clipping μ) (hm : mass μ = 1) (h0 : ∀ x, 0 ≤ μ x) :
    (C.h*mass C.f)^2*(pair C.f (profileS C.f)/mass C.f-profileS C.f 1) ≤
      tv μ (convo μ μ) := by
  have hp := clipping_mass_pos C
  let S := profileS C.f
  have hd (x : G) : 0 ≤ S x-S 1 := sub_nonneg.mpr (s_min C.f hp x)
  have hdom (x : G) : (C.h*mass C.f)*C.h*(C.f x*(S x-S 1)) ≤
      μ x*∑ y, μ y*(C.f y-C.f (x*y)) := by
    have hd' := mul_le_mul_of_nonneg_left (clipping_delta C x) (h0 x)
    change μ x*((C.h*mass C.f)*(S x-S 1)) ≤ _ at hd'
    apply le_trans _ hd'
    have hr := mul_nonneg (mul_nonneg (C.r0 x) (mul_nonneg C.hpos.le hp.le)) (hd x)
    rw [C.split x]
    nlinarith only [hr]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun x _ ↦ hdom x)
  rw [← Finset.mul_sum] at h
  have hx : (∑ x, C.f x*(S x-S 1)) = pair C.f S - mass C.f*S 1 := by
    simp only [pair,mass,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  have hy : (∑ x,μ x*∑ y,μ y*(C.f y-C.f (x*y))) =
      pair μ C.f - pair (convo μ μ) C.f := by
    calc
      _ = (∑ x,μ x)*(∑ y,μ y*C.f y) - ∑ x,∑ y,μ x*μ y*C.f (x*y) := by
        simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        rw [Finset.sum_comm (f := fun x y : G ↦ μ x*(μ y*C.f y))]
      _ = _ := by rw [show (∑ x,μ x) = 1 from hm,one_mul,pair_convo]; rfl
  rw [hx,hy] at h
  have htest := pair_sub_le_tv (μ:=μ) (ν:=convo μ μ) (f:=C.f)
      (by rw [mass_convo,hm,one_mul]) C.f0 C.f1
  have hform : (C.h*mass C.f)^2*(pair C.f S/mass C.f-S 1) =
      C.h*mass C.f*C.h*(pair C.f S-mass C.f*S 1) := by field_simp
  rw [hform]
  exact h.trans htest

theorem clipped_number_bound (b γ t : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 3/20)
    (hγ : (1/3)*b+(2/3-b)*γ ≤ 1/20)
    (ht : (1-b)^2*(t-γ/(1-b)) ≤ 1/20) : t ≤ 1/8 := by
  have ha : 0 < 1-b := by linarith
  have hc : 0 < 2/3-b := by linarith
  have hid : (1-b)^2 * (t-γ/(1-b)) = (1-b)^2*t-(1-b)*γ := by
    field_simp
  rw [hid] at ht
  have hh := mul_le_mul_of_nonneg_left ht hc.le
  have hg := mul_le_mul_of_nonneg_left hγ ha.le
  have hbb : b^2 ≤ (3/20:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb1) (by linarith : 0 ≤ 3/20+b)]
  have hr := mul_nonneg hb0 (by nlinarith only [hbb] : 0 ≤ 17-15*b^2)
  by_contra! bad
  have hbad := mul_pos (mul_pos hc (sq_pos_of_pos ha)) (sub_pos.mpr bad)
  nlinarith only [hbad,hh,hg,hr]

theorem clipping_profile_bound {μ : G → ℝ} (C : Clipping μ) (hm : mass μ = 1)
    (h0 : ∀ x, 0 ≤ μ x) (he : tv μ (convo μ μ) ≤ 1/20) :
    pair C.f (profileS C.f) ≤ mass C.f/8 := by
  have hp := clipping_mass_pos C
  have ha : 0 < 1-mass C.r := by linarith only [C.beta_le]
  have hi : profileS C.f 1 = (C.h*∑x,C.f x*(1-C.f x))/(1-mass C.r) := by
    apply (eq_div_iff ha.ne').mpr
    rw [← C.a_eq]
    have h := mass_s C.f hp (1:G)
    simp only [one_mul] at h
    nlinarith only [congrArg (fun v ↦ C.h*v) h]
  have h := clipped_number_bound (mass C.r) (C.h*∑x,C.f x*(1-C.f x))
      (pair C.f (profileS C.f)/mass C.f) (Finset.sum_nonneg fun x _ ↦ C.r0 x) C.beta_le
      (C.budget.trans he) (by
        have he' := (clipping_energy C hm h0).trans he
        rwa [C.a_eq,hi] at he')
  have h' := (div_le_iff₀ hp).mp h
  linarith

theorem clipping_direct_budget {μ : G → ℝ} (C : Clipping μ) (hm : mass μ = 1)
    (h0 : ∀ x, 0 ≤ μ x) :
    mass C.r+(4/3)*C.h*pair C.f (profileS C.f) ≤ (233/51)*tv μ (convo μ μ) := by
  let γ := C.h*∑ x,C.f x*(1-C.f x)
  let E := tv μ (convo μ μ)
  let P := pair C.f (profileS C.f)
  have hp := clipping_mass_pos C
  have hg : 0 ≤ γ := mul_nonneg C.hpos.le (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (C.f0 x) (sub_nonneg.mpr (C.f1 x)))
  have hid : (C.h*mass C.f)*profileS C.f 1 = γ := by
    rw [mul_assoc,mass_s C.f hp]
    simp only [one_mul,γ]
  have he := clipping_energy C hm h0
  have heq : (C.h*mass C.f)^2*(P/mass C.f-profileS C.f 1) =
      (C.h*mass C.f)*(C.h*P-γ) := by
    rw [← hid]
    field_simp
  change (C.h*mass C.f)^2*(P/mass C.f-profileS C.f 1) ≤ E at he
  rw [heq] at he
  have ht : C.h*P-γ ≤ (20/17)*E := by
    rcases le_total (C.h*P) γ with h | h
    · have hE : 0 ≤ E := tv_nonneg _ _
      linarith only [h,hE]
    · have hA : 0 ≤ C.h*mass C.f-17/20 := by linarith only [C.a_eq,C.beta_le]
      nlinarith only [he,mul_nonneg hA (sub_nonneg.mpr h)]
  have hbudget := C.budget
  change 1/3*mass C.r+(2/3-mass C.r)*γ ≤ E at hbudget
  have hextra := mul_nonneg (show 0 ≤ 2/3-mass C.r-4/9 by linarith only [C.beta_le]) hg
  change mass C.r+(4/3)*C.h*P ≤ (233/51)*E
  nlinarith only [hextra,hbudget,ht]

end MO503885
