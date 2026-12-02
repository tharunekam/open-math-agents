import MeasureTools
import Quantile
import ClipBounds

namespace MO503885

open Finset OMA.S_mo_503885

/-- An exactly interpolated two-thirds quantile controls both excess and fractional spread. -/
theorem exists_clipping {G : Type} [Group G] [Fintype G] (μ : G → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (h1 : mass μ = 1)
    (hε : tv μ (convo μ μ) ≤ 1/20) : Nonempty (Clipping μ) := by
  classical
  obtain ⟨h,W,hh,hW,hgt,hlt,hp⟩ := exists_weighted_quantile μ hμ h1 (2/3) (by norm_num) (by norm_num)
  let c := fun x ↦ min (μ x) h
  let r := fun x ↦ μ x - c x
  let f := fun x ↦ c x / h
  let β := mass r
  let γ := h * ∑ x, f x*(1-f x)
  let m := mass W
  have hc0 x : 0 ≤ c x := le_min (hμ x) hh.le
  have hch x : c x ≤ h := min_le_right _ _
  have hr x : 0 ≤ r x := sub_nonneg.mpr (min_le_left _ _)
  have hf0 x : 0 ≤ f x := div_nonneg (hc0 x) hh.le
  have hf1 x : f x ≤ 1 := (div_le_one hh).mpr (hch x)
  have hc x : h*f x=c x := by dsimp [f]; field_simp
  have hβ : 0 ≤ β := Finset.sum_nonneg fun x _ ↦ hr x
  have hm : 0 ≤ m := Finset.sum_nonneg fun x _ ↦ (hW x).1
  have hγ : 0 ≤ γ := mul_nonneg hh.le (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf0 _) (sub_nonneg.mpr (hf1 _)))
  have hsplit : μ = fun x ↦ c x+r x := by funext x; dsimp [r]; ring
  have hb : β + h*m = 2/3 := by
    have hid (x : G) : W x*μ x=r x+h*W x := by
      rcases lt_trichotomy (μ x) h with hx|hx|hx
      · simp [r,c,min_eq_left hx.le,hlt x hx]
      · simp [r,c,hx,mul_comm]
      · simp [r,c,min_eq_right hx.le,hgt x hx]
    simp_rw [hid] at hp
    simpa only [β, m, mass, Finset.sum_add_distrib,← Finset.mul_sum] using hp
  have ha : h * mass f = 1-β := by
    have he : mass μ = h*mass f+β := by
      rw [hsplit]
      change (∑ x, (c x+r x)) = h*(∑ x, f x) + ∑ x, r x
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      simp only [hc]
    linarith
  have hsquared : (∑ x, c x^2) = h*(1-β-γ) := by
    rw [← ha]
    change (∑ x, c x^2) = h*(h*(∑ x, f x)-h*(∑ x, f x*(1-f x)))
    simp only [Finset.mul_sum,mul_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hc x]
    ring
  have hmc (X Y : G → ℝ) (hX : ∀ x, 0 ≤ X x) (hY : ∀ x, 0 ≤ Y x)
      (hhY : ∀ x, Y x ≤ h) : tri X Y W ≤ mass X*(h*m) :=
    (tri_le hX hY (fun x ↦ (hW x).1) (fun _ ↦ le_rfl) hhY).trans_eq (tri_const_right X W h)
  have hcm : tri c r W ≤ β*(h*m) :=
    (tri_le hc0 hr (fun x ↦ (hW x).1) hch (fun _ ↦ le_rfl)).trans_eq (tri_const_left r W h)
  have hp2 : pair (convo μ μ) W ≤ β^2+2*β*(h*m)+(h*m)*(1-β-γ) := by
    rw [pair_convo]
    change tri μ μ W ≤ _
    rw [hsplit,tri_add_left,tri_add_right,tri_add_right]
    have hc2 := tri_square c W fun x ↦ (hW x).1
    rw [hsquared] at hc2
    have hrr := tri_unital r W hr fun x ↦ (hW x).2
    change tri r r W ≤ β^2 at hrr
    change tri c c W ≤ m*(h*(1-β-γ)) at hc2
    nlinarith [hmc r c hr hc0 hch,hcm,hrr,hc2]
  have htest := pair_sub_le_tv (μ:=μ) (ν:=convo μ μ) (f:=W) (by rw [mass_convo,h1,one_mul])
    (fun x ↦ (hW x).1) (fun x ↦ (hW x).2)
  have hWm : pair μ W = 2/3 := by simpa only [pair, mul_comm (μ _) (W _)] using hp
  rw [hWm] at htest
  have hm' : h*m = 2/3-β := by linarith
  rw [hm'] at hp2
  have hbudget : (1/3:ℝ)*β+(2/3-β)*γ ≤ tv μ (convo μ μ) := by nlinarith
  have hmb : 0 ≤ 2/3-β := hm' ▸ mul_nonneg hh.le hm
  have hb' : β ≤ 3/20 := by nlinarith [mul_nonneg hmb hγ]
  refine ⟨⟨h,f,r,hh,hf0,hf1,hr,?_,?_,ha,hb',hbudget⟩⟩
  · intro x
    rw [hc]
    dsimp [r]
    ring
  · intro x
    rcases le_total (μ x) h with hx|hx
    · simp [r,c,min_eq_left hx]
    · simp [r,f,c,min_eq_right hx,hh.ne']

end MO503885
