import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Research helper, not an OMA submission. The arithmetic of
Ore's bipartite factor condition follows from minimum degree and cut density.
The edge-count inequalities are hypotheses to be discharged by double counting.
-/
namespace HourlyFactorResearch

theorem cut_arithmetic {n r h s t e : ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsn : s ≤ n) (htn : t ≤ n)
    (row : s * (r + h - (n - t)) ≤ e)
    (col : t * (r + h - (n - s)) ≤ e)
    (large : h < s → h < t → r * s * t ≤ n * e) :
    r * (s + t - n) ≤ e := by
  by_cases hsum : s + t ≤ n
  · exact (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hsum)).trans he
  by_cases hsmall : s ≤ h
  · have h₁ : r ≤ r + h - (n - t) := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ hs
    have h₃ : r * (s + t - n) ≤ r * s :=
      mul_le_mul_of_nonneg_left (by linarith) hr
    exact h₃.trans (by simpa [mul_comm] using h₂.trans row)
  by_cases hsmall' : t ≤ h
  · have h₁ : r ≤ r + h - (n - s) := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ ht
    have h₃ : r * (s + t - n) ≤ r * t :=
      mul_le_mul_of_nonneg_left (by linarith) hr
    exact h₃.trans (by simpa [mul_comm] using h₂.trans col)
  · have hprod := mul_nonneg (sub_nonneg.mpr hsn) (sub_nonneg.mpr htn)
    have hcross : n * (s + t - n) ≤ s * t := by nlinarith only [hprod]
    have hbound' : n * (r * (s + t - n)) ≤ n * e := by
      calc
        _ = r * (n * (s + t - n)) := mul_left_comm n r _
        _ ≤ r * (s * t) := mul_le_mul_of_nonneg_left hcross hr
        _ = r * s * t := (mul_assoc r s t).symm
        _ ≤ n * e := large (lt_of_not_ge hsmall) (lt_of_not_ge hsmall')
    exact le_of_mul_le_mul_left hbound' hn

end HourlyFactorResearch

example {n r h s t e : ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsn : s ≤ n) (htn : t ≤ n)
    (row : s * (r + h - (n - t)) ≤ e)
    (col : t * (r + h - (n - s)) ≤ e)
    (large : h < s → h < t → r * s * t ≤ n * e) :
    r * (s + t - n) ≤ e :=
  _root_.HourlyFactorResearch.cut_arithmetic hn hr he hs ht hsn htn row col large

#print axioms HourlyFactorResearch.cut_arithmetic
