import Profile

noncomputable section
namespace MO503885
open Finset
variable {G : Type} [Group G] [Fintype G]

theorem profile_middle (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hp : 0 < mass f) (x : G) :
    2*(mass f)*(profileS f x)*(profileQ f x) ≤ 3*pair f (profileS f) := by
  have hr (y : G) : profileS f x ≤ profileS f y + profileS f (x*y) := by
    have h := s_triangle f h0 h1 hp (x*y) y⁻¹
    simpa only [mul_inv_cancel_right, s_inv, add_comm] using h
  have hl (y : G) : profileQ f x ≤ profileS f y + profileQ f (x*y) := by
    have h := s_triangle f h0 h1 hp x y
    unfold profileS at h ⊢
    linarith
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun y _ ↦
    show (f y*f (x*y))*profileS f x+(f y*(1-f (x*y)))*profileQ f x ≤
      f y*profileS f y+(f (x*y)*profileS f (x*y)+(1-f (x*y))*profileQ f (x*y)) by
      have hA := mul_le_mul_of_nonneg_left (hr y) (mul_nonneg (h0 y) (h0 (x*y)))
      have hB := mul_le_mul_of_nonneg_left (hl y) (mul_nonneg (h0 y) (sub_nonneg.mpr (h1 (x*y))))
      have hC := mul_nonneg (sub_nonneg.mpr (h1 y)) (add_nonneg
        (mul_nonneg (h0 (x*y)) (s_nonneg f h0 h1 hp (x*y)))
        (mul_nonneg (sub_nonneg.mpr (h1 (x*y))) (q_nonneg f h0 hp (x*y))))
      nlinarith only [hA,hB,hC])
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← mass_q f hp, ← mass_s f hp, Finset.sum_add_distrib,
    sum_left_shift (fun v ↦ f v*profileS f v+(1-f v)*profileQ f v) x,
    Finset.sum_add_distrib, sum_complement_q f hp] at h
  unfold pair at h ⊢
  linarith only [h]

theorem profile_gap (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hp : 0 < mass f) (ht : pair f (profileS f) ≤ mass f/8) (x : G) :
    profileS f x ≤ 1/4 ∨ 3/4 ≤ profileS f x := by
  have h := profile_middle f h0 h1 hp x
  have hq : profileQ f x = 1-profileS f x := by unfold profileS; ring
  rw [hq] at h
  by_contra! hn
  have hbad := mul_pos hp (mul_pos (sub_pos.mpr hn.1) (sub_pos.mpr hn.2))
  nlinarith only [hbad,h,ht]

open Classical in
theorem profile_subgroup_weighted (f : G → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1)
    (hp : 0 < mass f) (ht : pair f (profileS f) ≤ mass f/8) :
    ∃ H : Subgroup G,
      (∑ x, if x ∈ H then 0 else f x) ≤ (4/3)*pair f (profileS f) ∧
      (∑ x, if x ∈ H then 1-f x else 0) ≤ (4/3)*pair f (profileS f) := by
  classical
  have he : profileS f 1 ≤ 1/4 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset G))
      (fun y _ ↦ mul_le_mul_of_nonneg_left (s_min f hp y) (h0 y))
    rw [← Finset.sum_mul] at h
    change mass f * profileS f 1 ≤ pair f (profileS f) at h
    by_contra! hn
    nlinarith only [mul_pos hp (sub_pos.mpr hn),h,ht,hp]
  let H : Subgroup G :=
    { carrier := {x | profileS f x ≤ 1/4}
      one_mem' := he
      mul_mem' := by
        intro x y hx hy
        rcases profile_gap f h0 h1 hp ht (x*y) with h | h
        · exact h
        · have t := s_triangle f h0 h1 hp x y
          change profileS f x ≤ 1/4 at hx
          change profileS f y ≤ 1/4 at hy
          change profileS f (x*y) ≤ 1/4
          linarith
      inv_mem' := by
        intro x hx
        change profileS f x⁻¹ ≤ 1/4
        rwa [s_inv] }
  refine ⟨H, ?_, ?_⟩
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun y _ ↦
      show (3/4 : ℝ)*(if y∈H then 0 else f y) ≤ f y*profileS f y by
        split_ifs with hy
        · simpa using mul_nonneg (h0 y) (s_nonneg f h0 h1 hp y)
        · have ht' := (profile_gap f h0 h1 hp ht y).resolve_left hy
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left ht' (h0 y))
    rw [← Finset.mul_sum] at h
    unfold pair
    linarith only [h]
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun y _ ↦
      show (3/4 : ℝ)*(if y∈H then 1-f y else 0) ≤ (1-f y)*profileQ f y by
        split_ifs with hy
        · change profileS f y ≤ 1/4 at hy
          unfold profileS at hy
          have hq : 3/4 ≤ profileQ f y := by linarith
          simpa only [mul_comm] using mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr (h1 y))
        · simpa using mul_nonneg (sub_nonneg.mpr (h1 y)) (q_nonneg f h0 hp y))
    rw [← Finset.mul_sum, sum_complement_q f hp] at h
    linarith only [h]

end MO503885
