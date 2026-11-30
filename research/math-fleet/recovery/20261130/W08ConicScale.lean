import Mathlib
import W08ConicOrder

/-!
# The exact scale between the normalized radius expression and Phi

UNCOMPILED until these exact bytes and all eight required reports pass the
hosted kernel check. This is a pure scalar identity and comparison adapter.
It imports no geometric module and asserts no circle realization.

The rational expression below is identical to W08ConicRadius.radiusSq at
source SHA256 f4fc99c74b3cb1d3a866438682e34ac508d02ccd6aa82c9187ebd30a8ed42280.
Phi comes from the same-fork SEVEN_ON_A_HYPERBOLA.md argument at project
commit 4a70269a65ca7e854b93d099f917d0bc956a30c7, Git blob
cb0f83081cbb4777e828a545c96b1a740669f117, formalized in W08ConicOrder.

Both signs of k are retained. The scale is |k| / 4 and is positive.
Nonzero parameters are explicit; repeated parameters are allowed for the
algebra. Interpreting the expression as an actual triangle circumradius
requires a separate geometric realization with its own distinctness premises.
-/

noncomputable section

namespace W08ConicScale

/-- The exact rational square from the normalized xy = k parametrization. -/
def SquaredRadius (k a b c : ℝ) : ℝ :=
  ((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * c ^ 2 + k ^ 2) *
    (b ^ 2 * c ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2)

theorem normalization_positive (k a : ℝ) (hk : k ≠ 0) (ha : a ≠ 0) :
    0 < |k| / 4 ∧ 0 < a ^ 2 / |k| := by
  have habs : 0 < |k| := abs_pos.mpr hk
  exact ⟨div_pos habs (by norm_num), div_pos (sq_pos_of_ne_zero ha) habs⟩

/-- The exact dimensional factor is |k| / 4. All divisions are justified by
the stated nonzero assumptions; the sign of k is unrestricted. -/
theorem squared_radius_eq_scaled_phi (k a b c : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    SquaredRadius k a b c = |k| / 4 *
      _root_.W08ConicOrder.Phi (a ^ 2 / |k|) (b ^ 2 / |k|) (c ^ 2 / |k|) := by
  have habs : |k| ≠ 0 := ne_of_gt (abs_pos.mpr hk)
  simp only [SquaredRadius, _root_.W08ConicOrder.Phi, ← sq_abs k]
  field_simp [habs, ha, hb, hc] <;> ring

/-- The common positive scale preserves both equality and strict order,
including triples that share parameters or have repeated parameters. -/
theorem squared_radius_comparison (k a b c d e f : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    (SquaredRadius k a b c = SquaredRadius k d e f ↔
      _root_.W08ConicOrder.Phi (a ^ 2 / |k|) (b ^ 2 / |k|) (c ^ 2 / |k|) =
        _root_.W08ConicOrder.Phi (d ^ 2 / |k|) (e ^ 2 / |k|) (f ^ 2 / |k|)) ∧
    (SquaredRadius k a b c < SquaredRadius k d e f ↔
      _root_.W08ConicOrder.Phi (a ^ 2 / |k|) (b ^ 2 / |k|) (c ^ 2 / |k|) <
        _root_.W08ConicOrder.Phi (d ^ 2 / |k|) (e ^ 2 / |k|) (f ^ 2 / |k|)) := by
  have hscale : 0 < |k| / 4 := (normalization_positive k a hk ha).1
  rw [squared_radius_eq_scaled_phi k a b c hk ha hb hc,
    squared_radius_eq_scaled_phi k d e f hk hd he hf]
  constructor
  · constructor
    · intro h
      exact mul_left_cancel₀ (ne_of_gt hscale) h
    · intro h
      exact congrArg (fun x : ℝ => |k| / 4 * x) h
  · exact mul_lt_mul_iff_of_pos_left hscale

/-- A radius interpretation must supply nonnegative radii and both squared
formula equalities explicitly. Under those premises, equality and order of
the radii are exactly equality and order of the displayed Phi values. -/
theorem nonnegative_radius_comparison (k a b c d e f r s : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hr : r ^ 2 = SquaredRadius k a b c)
    (hs : s ^ 2 = SquaredRadius k d e f) :
    (r = s ↔
      _root_.W08ConicOrder.Phi (a ^ 2 / |k|) (b ^ 2 / |k|) (c ^ 2 / |k|) =
        _root_.W08ConicOrder.Phi (d ^ 2 / |k|) (e ^ 2 / |k|) (f ^ 2 / |k|)) ∧
    (r < s ↔
      _root_.W08ConicOrder.Phi (a ^ 2 / |k|) (b ^ 2 / |k|) (c ^ 2 / |k|) <
        _root_.W08ConicOrder.Phi (d ^ 2 / |k|) (e ^ 2 / |k|) (f ^ 2 / |k|)) := by
  have compare := squared_radius_comparison k a b c d e f hk ha hb hc hd he hf
  rw [← hr, ← hs] at compare
  have eq_square : r ^ 2 = s ^ 2 ↔ r = s := by
    simpa only [abs_of_nonneg hr0, abs_of_nonneg hs0] using
      (sq_eq_sq_iff_abs_eq_abs r s)
  have lt_square : r ^ 2 < s ^ 2 ↔ r < s := by
    simpa only [abs_of_nonneg hr0, abs_of_nonneg hs0] using
      (sq_lt_sq (a := r) (b := s))
  exact ⟨eq_square.symm.trans compare.1, lt_square.symm.trans compare.2⟩

end W08ConicScale

namespace W08ConicScaleGuards

theorem normalization_positive_explicit (k a : ℝ) (hk : k ≠ 0) (ha : a ≠ 0) :
    0 < |k| / 4 ∧ 0 < a ^ 2 / |k| := by
  exact _root_.W08ConicScale.normalization_positive k a hk ha

theorem scale_identity_explicit (k a b c : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    let A := a ^ 2 / |k|
    let B := b ^ 2 / |k|
    let C := c ^ 2 / |k|
    ((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * c ^ 2 + k ^ 2) *
      (b ^ 2 * c ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2) =
      |k| / 4 * (A * B * C + 1 / (A * B * C) +
        A + 1 / A + B + 1 / B + C + 1 / C) := by
  dsimp only
  exact _root_.W08ConicScale.squared_radius_eq_scaled_phi k a b c hk ha hb hc

theorem squared_comparison_explicit (k a b c d e f : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) :
    let A := a ^ 2 / |k|
    let B := b ^ 2 / |k|
    let C := c ^ 2 / |k|
    let D := d ^ 2 / |k|
    let E := e ^ 2 / |k|
    let F := f ^ 2 / |k|
    let P := A * B * C + 1 / (A * B * C) + A + 1 / A + B + 1 / B + C + 1 / C
    let Q := D * E * F + 1 / (D * E * F) + D + 1 / D + E + 1 / E + F + 1 / F
    ((((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * c ^ 2 + k ^ 2) *
        (b ^ 2 * c ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2) =
      ((d ^ 2 * e ^ 2 + k ^ 2) * (d ^ 2 * f ^ 2 + k ^ 2) *
        (e ^ 2 * f ^ 2 + k ^ 2)) / (4 * k ^ 2 * d ^ 2 * e ^ 2 * f ^ 2)) ↔ P = Q) ∧
    ((((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * c ^ 2 + k ^ 2) *
        (b ^ 2 * c ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2) <
      ((d ^ 2 * e ^ 2 + k ^ 2) * (d ^ 2 * f ^ 2 + k ^ 2) *
        (e ^ 2 * f ^ 2 + k ^ 2)) / (4 * k ^ 2 * d ^ 2 * e ^ 2 * f ^ 2)) ↔ P < Q) := by
  dsimp only
  exact _root_.W08ConicScale.squared_radius_comparison k a b c d e f hk ha hb hc hd he hf

theorem nonnegative_radius_comparison_explicit (k a b c d e f r s : ℝ)
    (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s)
    (hr : r ^ 2 =
      ((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * c ^ 2 + k ^ 2) *
        (b ^ 2 * c ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2))
    (hs : s ^ 2 =
      ((d ^ 2 * e ^ 2 + k ^ 2) * (d ^ 2 * f ^ 2 + k ^ 2) *
        (e ^ 2 * f ^ 2 + k ^ 2)) / (4 * k ^ 2 * d ^ 2 * e ^ 2 * f ^ 2)) :
    let A := a ^ 2 / |k|
    let B := b ^ 2 / |k|
    let C := c ^ 2 / |k|
    let D := d ^ 2 / |k|
    let E := e ^ 2 / |k|
    let F := f ^ 2 / |k|
    let P := A * B * C + 1 / (A * B * C) + A + 1 / A + B + 1 / B + C + 1 / C
    let Q := D * E * F + 1 / (D * E * F) + D + 1 / D + E + 1 / E + F + 1 / F
    (r = s ↔ P = Q) ∧ (r < s ↔ P < Q) := by
  dsimp only
  exact _root_.W08ConicScale.nonnegative_radius_comparison
    k a b c d e f r s hk ha hb hc hd he hf hr0 hs0 hr hs

end W08ConicScaleGuards

#print axioms _root_.W08ConicScale.normalization_positive
#print axioms _root_.W08ConicScale.squared_radius_eq_scaled_phi
#print axioms _root_.W08ConicScale.squared_radius_comparison
#print axioms _root_.W08ConicScale.nonnegative_radius_comparison
#print axioms _root_.W08ConicScaleGuards.normalization_positive_explicit
#print axioms _root_.W08ConicScaleGuards.scale_identity_explicit
#print axioms _root_.W08ConicScaleGuards.squared_comparison_explicit
#print axioms _root_.W08ConicScaleGuards.nonnegative_radius_comparison_explicit
