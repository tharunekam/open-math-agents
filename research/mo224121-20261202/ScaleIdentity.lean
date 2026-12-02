import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

namespace MO224121.Scale

abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def mixed (A B : M2) : ℝ :=
  A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1

theorem det_linear (A B : M2) (u : ℝ) :
    (A + u • B).det = A.det + u * mixed A B + u ^ 2 * B.det := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mixed]
  ring

theorem det_quadratic (A B C : M2) (u : ℝ) :
    (A + u • B + u ^ 2 • C).det =
      A.det + u * mixed A B + u ^ 2 * (B.det + mixed A C) +
        u ^ 3 * mixed B C + u ^ 4 * C.det := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mixed]
  ring

theorem gap_decomposition (P Q Z : M2) (u : ℝ) :
    (P ^ 2 + u • Z + u ^ 2 • (Q ^ 2)).det - (P + u • Q).det ^ 2 =
      u * (mixed (P ^ 2) Z - 2 * P.det * mixed P Q) +
      u ^ 2 * (Z.det + mixed (P ^ 2) (Q ^ 2) - mixed P Q ^ 2 - 2 * P.det * Q.det) +
      u ^ 3 * (mixed Z (Q ^ 2) - 2 * Q.det * mixed P Q) := by
  rw [det_quadratic, det_linear, Matrix.det_pow, Matrix.det_pow]
  ring

#print axioms gap_decomposition

end MO224121.Scale
