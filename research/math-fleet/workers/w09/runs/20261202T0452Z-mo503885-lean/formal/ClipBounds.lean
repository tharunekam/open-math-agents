import Base

noncomputable section
namespace MO503885

open Finset OMA.S_mo_503885

variable {G : Type} [Group G] [Fintype G]

def tri (u v W : G → ℝ) := ∑ x, ∑ y, u x*v y*W (x*y)

theorem tri_add_left (u v z W : G → ℝ) :
    tri (fun x ↦ u x+v x) z W = tri u z W + tri v z W := by
  simp [tri,add_mul,Finset.sum_add_distrib]

theorem tri_add_right (u v z W : G → ℝ) :
    tri u (fun x ↦ v x+z x) W = tri u v W + tri u z W := by
  simp [tri,mul_add,add_mul,Finset.sum_add_distrib]

theorem tri_le {u v u' v' W : G → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x)
    (hW : ∀ x, 0 ≤ W x) (hu' : ∀ x, u x ≤ u' x) (hv : ∀ x, v x ≤ v' x) :
    tri u v W ≤ tri u' v' W := by
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hu' x) (hv y) (hv0 y) ((hu x).trans (hu' x))) (hW _)

theorem row_sum (W : G → ℝ) (x : G) : ∑ y, W (x*y) = mass W :=
  Equiv.sum_comp (Equiv.mulLeft x) W

theorem col_sum (W : G → ℝ) (y : G) : ∑ x, W (x*y) = mass W :=
  Equiv.sum_comp (Equiv.mulRight y) W

theorem tri_const_right (r W : G → ℝ) (h : ℝ) :
    tri r (fun _ ↦ h) W = mass r * (h * mass W) := by
  simp only [tri,← Finset.mul_sum,row_sum,← Finset.sum_mul]
  simp only [mass]
  ring

theorem tri_const_left (r W : G → ℝ) (h : ℝ) :
    tri (fun _ ↦ h) r W = mass r * (h * mass W) := by
  unfold tri
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,col_sum,← Finset.sum_mul,← Finset.mul_sum]
  unfold mass
  ring

theorem tri_square (c W : G → ℝ) (hW : ∀ x, 0 ≤ W x) :
    tri c c W ≤ mass W * (∑ x, c x^2) := by
  have h2 := Finset.sum_le_sum fun x (_:x ∈ Finset.univ) ↦
    Finset.sum_le_sum fun y (_:y ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_right
      (show 2*(c x*c y) ≤ c x^2+c y^2 by nlinarith [sq_nonneg (c x-c y)]) (hW (x*y))
  simp only [add_mul,Finset.sum_add_distrib] at h2
  have hleft : (∑ x, ∑ y, c x^2 * W (x*y)) = (∑ x, c x^2) * mass W := by
    simp only [← Finset.mul_sum, row_sum,Finset.sum_mul]
  have hright : (∑ x, ∑ y, c y^2 * W (x*y)) = (∑ x, c x^2) * mass W := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,col_sum,Finset.sum_mul]
  rw [hleft,hright] at h2
  have hscale : (∑ x, ∑ y, 2*(c x*c y)*W (x*y)) = 2*tri c c W := by
    simp only [tri, Finset.mul_sum, mul_assoc]
  rw [hscale] at h2
  nlinarith

theorem tri_unital (r W : G → ℝ) (hr : ∀ x, 0 ≤ r x) (hW : ∀ x, W x ≤ 1) :
    tri r r W ≤ mass r ^ 2 := by
  calc
    _ ≤ ∑ x, ∑ y, r x*r y*1 := Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (hW (x*y)) (mul_nonneg (hr x) (hr y))
    _ = _ := by simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_mul, mass, pow_two]

end MO503885
