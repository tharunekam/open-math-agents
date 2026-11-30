import Mathlib

/-!
# Exact order identities for the normalized conic expression

UNCOMPILED until this exact source and all twelve requested reports pass an
actual hosted kernel check. The module is algebra over real numbers only.
It asserts no conic normalization, geometric realization, finite order
certificate, rainbow configuration, or catalogue conclusion.

This formalizes the difference and virtual-parameter arguments in sections
1, 2, 6, and 8 of the same-repository research document
research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md,
project commit 4a70269a65ca7e854b93d099f917d0bc956a30c7,
Git blob cb0f83081cbb4777e828a545c96b1a740669f117.
The source document supplies the mathematical argument; the Lean statements,
explicit hypotheses, proof terms, and guards here are new recovery work.

Only Mathlib is imported, at the recovery environment's pinned revision
0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace W08ConicOrder

noncomputable def Phi (U V W : ℝ) : ℝ :=
  U * V * W + 1 / (U * V * W) + U + 1 / U + V + 1 / V + W + 1 / W

/-- The exact change when only the third variable is changed. -/
theorem variable_difference (U V x y : ℝ)
    (hU : U ≠ 0) (hV : V ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    Phi U V y - Phi U V x =
      (U * V + 1) * (y - x) * (1 - 1 / (U * V * x * y)) := by
  unfold Phi
  field_simp [hU, hV, hx, hy] <;> ring

private theorem one_sub_reciprocal_pos (D : ℝ) (hD : 1 < D) :
    0 < 1 - 1 / D := by
  have hpos : 0 < D := lt_trans zero_lt_one hD
  have identity : 1 - 1 / D = (D - 1) / D := by
    field_simp [ne_of_gt hpos] <;> ring
  rw [identity]
  exact div_pos (sub_pos.mpr hD) hpos

theorem variable_strict_mono (U V x y : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hx : 0 < x) (hy : 0 < y)
    (hprod : 1 < U * V * x * y) (hxy : x < y) :
    Phi U V x < Phi U V y := by
  apply sub_pos.mp
  rw [variable_difference U V x y (ne_of_gt hU) (ne_of_gt hV)
    (ne_of_gt hx) (ne_of_gt hy)]
  exact mul_pos (mul_pos (by positivity) (sub_pos.mpr hxy))
    (one_sub_reciprocal_pos _ hprod)

theorem variable_mono (U V x y : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hx : 0 < x) (hy : 0 < y)
    (hprod : 1 < U * V * x * y) (hxy : x ≤ y) :
    Phi U V x ≤ Phi U V y := by
  by_cases heq : x = y
  · rw [heq]
  · have hlt : x < y := by
      by_contra h
      exact heq (le_antisymm hxy (le_of_not_gt h))
    exact le_of_lt (variable_strict_mono U V x y hU hV hx hy hprod hlt)

/-- At the virtual outer endpoint, the two pair products agree but the
strict gap is positive. The four-parameter premise also puts that endpoint
in the region needed by the nonstrict variable comparison. -/
theorem virtual_comparison (A i j k : ℝ)
    (hA : 0 < A) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hij : i < j) (hjk : j < k) (hprod : 1 < A * i * j * k) :
    let L0 : ℝ := j * k / i
    0 < L0 ∧
      Phi A i L0 - Phi A j k = (1 + 1 / (j * k)) * (j - i) * (k - i) / i ∧
      Phi A j k < Phi A i L0 ∧
      1 < A * i * L0 ^ 2 := by
  let L0 : ℝ := j * k / i
  change 0 < L0 ∧
    Phi A i L0 - Phi A j k = (1 + 1 / (j * k)) * (j - i) * (k - i) / i ∧
    Phi A j k < Phi A i L0 ∧ 1 < A * i * L0 ^ 2
  have hL : 0 < L0 := div_pos (mul_pos hj hk) hi
  have hik : i < k := lt_trans hij hjk
  have hcancel : i * L0 = j * k := by
    dsimp [L0]
    field_simp [ne_of_gt hi] <;> ring
  have hLj : j < L0 := (mul_lt_mul_iff_of_pos_left hi).mp (by
    rw [hcancel]
    calc
      i * j = j * i := mul_comm i j
      _ < j * k := mul_lt_mul_of_pos_left hik hj)
  have hLk : k < L0 := (mul_lt_mul_iff_of_pos_left hi).mp (by
    rw [hcancel]
    exact mul_lt_mul_of_pos_right hij hk)
  have hLsq : j * k < L0 ^ 2 := by
    calc
      j * k < L0 * k := mul_lt_mul_of_pos_right hLj hk
      _ < L0 * L0 := mul_lt_mul_of_pos_left hLk hL
      _ = L0 ^ 2 := (pow_two L0).symm
  have threshold : 1 < A * i * L0 ^ 2 := by
    apply lt_trans hprod
    calc
      A * i * j * k = (A * i) * (j * k) := by ring
      _ < (A * i) * L0 ^ 2 := mul_lt_mul_of_pos_left hLsq (mul_pos hA hi)
  have gap : Phi A i L0 - Phi A j k =
      (1 + 1 / (j * k)) * (j - i) * (k - i) / i := by
    dsimp [Phi, L0]
    field_simp [ne_of_gt hA, ne_of_gt hi, ne_of_gt hj, ne_of_gt hk] <;> ring
  have gap_pos : 0 < (1 + 1 / (j * k)) * (j - i) * (k - i) / i :=
    div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hij))
      (sub_pos.mpr hik)) hi
  refine ⟨hL, gap, ?_, threshold⟩
  apply sub_pos.mp
  rw [gap]
  exact gap_pos

/-- An outer pair with product at least the inner product is strictly larger
at the apex under the stated four-parameter threshold. -/
theorem product_ge_forces_strict (A i j k l : ℝ)
    (hA : 0 < A) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hprod : 1 < A * i * j * k) (hpairs : j * k ≤ i * l) :
    Phi A j k < Phi A i l := by
  let L0 : ℝ := j * k / i
  obtain ⟨hL, gap, hstrict, threshold⟩ := virtual_comparison A i j k hA hi hj hk hij hjk hprod
  have hcancel : i * L0 = j * k := by
    dsimp [L0]
    field_simp [ne_of_gt hi] <;> ring
  have hLl : L0 ≤ l := (mul_le_mul_iff_of_pos_left hi).mp (by rw [hcancel]; exact hpairs)
  have hthreshold : 1 < A * i * L0 * l := by
    apply lt_of_lt_of_le threshold
    calc
      A * i * L0 ^ 2 = (A * i * L0) * L0 := by ring
      _ ≤ (A * i * L0) * l :=
        mul_le_mul_of_nonneg_left hLl (le_of_lt (mul_pos (mul_pos hA hi) hL))
  have mono := variable_mono A i L0 l hA hi hL hl hthreshold hLl
  exact lt_of_lt_of_le hstrict mono

theorem equality_forces_product_lt (A i j k l : ℝ)
    (hA : 0 < A) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hprod : 1 < A * i * j * k) (heq : Phi A i l = Phi A j k) :
    i * l < j * k := by
  by_contra h
  have hpairs : j * k ≤ i * l := le_of_not_gt h
  have hstrict := product_ge_forces_strict A i j k l hA hi hj hk hl hij hjk hkl hprod hpairs
  exact (ne_of_gt hstrict) heq

/-- Exact change of the outer-minus-inner difference when the apex changes. -/
theorem apex_difference (A B i j k l : ℝ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hi : i ≠ 0) (hj : j ≠ 0)
    (hk : k ≠ 0) (hl : l ≠ 0) :
    (Phi B i l - Phi B j k) - (Phi A i l - Phi A j k) =
      (i * l - j * k) * (B - A) * (1 + 1 / (A * B * (i * l) * (j * k))) := by
  unfold Phi
  field_simp [hA, hB, hi, hj, hk, hl] <;> ring

/-- Once an equality is selected at A, every other positive apex has the
strict sign determined by its order relative to A. -/
theorem single_crossing (A B i j k l : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hi : 0 < i) (hj : 0 < j)
    (hk : 0 < k) (hl : 0 < l)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hprod : 1 < A * i * j * k) (heq : Phi A i l = Phi A j k) :
    i * l < j * k ∧
      (B < A → Phi B j k < Phi B i l) ∧
      (A < B → Phi B i l < Phi B j k) := by
  have hpairs := equality_forces_product_lt A i j k l hA hi hj hk hl hij hjk hkl hprod heq
  have hnegative : i * l - j * k < 0 := sub_neg.mpr hpairs
  have hfactor : 0 < 1 + 1 / (A * B * (i * l) * (j * k)) := by positivity
  have change_apex := apex_difference A B i j k l
    (ne_of_gt hA) (ne_of_gt hB) (ne_of_gt hi) (ne_of_gt hj) (ne_of_gt hk) (ne_of_gt hl)
  rw [heq, sub_self, sub_zero] at change_apex
  refine ⟨hpairs, ?_, ?_⟩
  · intro hBA
    apply sub_pos.mp
    rw [change_apex]
    exact mul_pos (mul_pos_of_neg_of_neg hnegative (sub_neg.mpr hBA)) hfactor
  · intro hAB
    apply sub_neg.mp
    rw [change_apex]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos hnegative (sub_pos.mpr hAB)) hfactor

end W08ConicOrder

namespace W08ConicOrderGuards

theorem variable_difference_explicit (U V x y : ℝ)
    (hU : U ≠ 0) (hV : V ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    (U * V * y + 1 / (U * V * y) + U + 1 / U + V + 1 / V + y + 1 / y) -
      (U * V * x + 1 / (U * V * x) + U + 1 / U + V + 1 / V + x + 1 / x) =
    (U * V + 1) * (y - x) * (1 - 1 / (U * V * x * y)) :=
  _root_.W08ConicOrder.variable_difference U V x y hU hV hx hy

theorem virtual_comparison_explicit (A i j k : ℝ)
    (hA : 0 < A) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hij : i < j) (hjk : j < k) (hprod : 1 < A * i * j * k) :
    let L0 : ℝ := j * k / i
    0 < L0 ∧
      (A * i * L0 + 1 / (A * i * L0) + A + 1 / A + i + 1 / i + L0 + 1 / L0) -
        (A * j * k + 1 / (A * j * k) + A + 1 / A + j + 1 / j + k + 1 / k) =
          (1 + 1 / (j * k)) * (j - i) * (k - i) / i ∧
      (A * j * k + 1 / (A * j * k) + A + 1 / A + j + 1 / j + k + 1 / k) <
        (A * i * L0 + 1 / (A * i * L0) + A + 1 / A + i + 1 / i + L0 + 1 / L0) ∧
      1 < A * i * L0 ^ 2 :=
  _root_.W08ConicOrder.virtual_comparison A i j k hA hi hj hk hij hjk hprod

theorem product_ge_forces_strict_explicit (A i j k l : ℝ)
    (hA : 0 < A) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hprod : 1 < A * i * j * k) (hpairs : j * k ≤ i * l) :
    (A * j * k + 1 / (A * j * k) + A + 1 / A + j + 1 / j + k + 1 / k) <
      (A * i * l + 1 / (A * i * l) + A + 1 / A + i + 1 / i + l + 1 / l) :=
  _root_.W08ConicOrder.product_ge_forces_strict A i j k l hA hi hj hk hl hij hjk hkl hprod hpairs

theorem single_crossing_explicit (A B i j k l : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hi : 0 < i) (hj : 0 < j)
    (hk : 0 < k) (hl : 0 < l)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hprod : 1 < A * i * j * k)
    (heq : (A * i * l + 1 / (A * i * l) + A + 1 / A + i + 1 / i + l + 1 / l) =
      (A * j * k + 1 / (A * j * k) + A + 1 / A + j + 1 / j + k + 1 / k)) :
    i * l < j * k ∧
      (B < A →
        (B * j * k + 1 / (B * j * k) + B + 1 / B + j + 1 / j + k + 1 / k) <
        (B * i * l + 1 / (B * i * l) + B + 1 / B + i + 1 / i + l + 1 / l)) ∧
      (A < B →
        (B * i * l + 1 / (B * i * l) + B + 1 / B + i + 1 / i + l + 1 / l) <
        (B * j * k + 1 / (B * j * k) + B + 1 / B + j + 1 / j + k + 1 / k)) :=
  _root_.W08ConicOrder.single_crossing A B i j k l hA hB hi hj hk hl hij hjk hkl hprod heq

end W08ConicOrderGuards

#print axioms _root_.W08ConicOrder.variable_difference
#print axioms _root_.W08ConicOrder.variable_strict_mono
#print axioms _root_.W08ConicOrder.variable_mono
#print axioms _root_.W08ConicOrder.virtual_comparison
#print axioms _root_.W08ConicOrder.product_ge_forces_strict
#print axioms _root_.W08ConicOrder.equality_forces_product_lt
#print axioms _root_.W08ConicOrder.apex_difference
#print axioms _root_.W08ConicOrder.single_crossing
#print axioms _root_.W08ConicOrderGuards.variable_difference_explicit
#print axioms _root_.W08ConicOrderGuards.virtual_comparison_explicit
#print axioms _root_.W08ConicOrderGuards.product_ge_forces_strict_explicit
#print axioms _root_.W08ConicOrderGuards.single_crossing_explicit
