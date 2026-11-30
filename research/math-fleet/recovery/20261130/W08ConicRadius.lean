import W08HyperbolaSupport

/-!
# Direct radius algebra on a normalized rectangular hyperbola

UNCOMPILED: these new declarations require an actual hosted kernel check.
They concern only the explicit curve P(k,t) = (t,k/t), with all required
nonzero and distinct-parameter hypotheses. They do not normalize a general
conic or assert that the original 37 points lie on one common conic.

The only local dependency is W08HyperbolaSupport.lean, SHA256
922561bfbc9008bf20fbdc7ead0b1591ddefe3ac8419338335d5a567f22fda50.
Its dist_sq theorem is an exact extraction of @bnb9001's same-fork proof,
project commit 9022c04362ddea54f83818720ab39cf3251986c7,
proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean,
Git blob 038270f2f0f784441c5e29905911ccc56f85c6d0.
The original Erdos827.OnCircleOfRadius predicate is retained throughout.

The circumcenter, radius formula, factorization, and center uniqueness
arguments below are new recovery work. The accompanying notes separate
symbolic arithmetic checks from the still pending Lean compilation.
-/

namespace W08ConicRadius
open Finset EuclideanGeometry
open scoped Classical

/-- The explicit normalized curve; no normalization theorem is implicit. -/
noncomputable def point (k t : ℝ) : ℝ² := WithLp.toLp 2 ![t, k / t]

/-- The candidate center of the three displayed curve points. -/
noncomputable def center (k a b c : ℝ) : ℝ² :=
  WithLp.toLp 2 ![(a + b + c + k ^ 2 / (a * b * c)) / 2,
    (k / a + k / b + k / c + a * b * c / k) / 2]

/-- The factored squared radius, before taking its nonnegative square root. -/
noncomputable def radiusSq (k a b c : ℝ) : ℝ :=
  ((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * c ^ 2 + k ^ 2) *
    (b ^ 2 * c ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2)

noncomputable def radius (k a b c : ℝ) : ℝ := Real.sqrt (radiusSq k a b c)

@[simp] theorem point_zero (k t : ℝ) : point k t 0 = t := rfl
@[simp] theorem point_one (k t : ℝ) : point k t 1 = k / t := rfl

theorem point_injective (k : ℝ) : Function.Injective (point k) := by
  intro a b h
  exact congrArg (fun p : ℝ² => p 0) h

theorem chord_dist_sq (k a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    dist (point k a) (point k b) ^ 2 =
      (a - b) ^ 2 * (a ^ 2 * b ^ 2 + k ^ 2) / (a ^ 2 * b ^ 2) := by
  rw [_root_.OMA.FanHyperbola.dist_sq]
  simp only [point_zero, point_one]
  field_simp [ha, hb] <;> ring

theorem radiusSq_pos (k a b c : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : 0 < radiusSq k a b c := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  unfold radiusSq
  positivity

theorem radius_sq (k a b c : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    radius k a b c ^ 2 = radiusSq k a b c :=
  Real.sq_sqrt (le_of_lt (radiusSq_pos k a b c hk ha hb hc))

theorem center_dist_sq (k a b c : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∀ t ∈ ({a, b, c} : Finset ℝ),
      dist (point k t) (center k a b c) ^ 2 = radiusSq k a b c := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with ht | ht | ht
  all_goals
    rw [ht, _root_.OMA.FanHyperbola.dist_sq]
    change (_ - (a + b + c + k ^ 2 / (a * b * c)) / 2) ^ 2 +
      (_ - (k / a + k / b + k / c + a * b * c / k) / 2) ^ 2 = _
    simp only [point_zero, point_one, radiusSq]
    field_simp [hk, ha, hb, hc] <;> ring

theorem center_dist (k a b c : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∀ t ∈ ({a, b, c} : Finset ℝ),
      dist (point k t) (center k a b c) = radius k a b c := by
  intro t ht
  calc
    dist (point k t) (center k a b c) =
        Real.sqrt (dist (point k t) (center k a b c) ^ 2) :=
      (Real.sqrt_sq dist_nonneg).symm
    _ = radius k a b c := congrArg Real.sqrt (center_dist_sq k a b c hk ha hb hc t ht)

/-- Existence requires only nonzero parameters; uniqueness below also needs
the three parameters to be distinct. -/
theorem onCircle (k a b c : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    _root_.Erdos827.OnCircleOfRadius {point k a, point k b, point k c}
      (radius k a b c) := by
  refine ⟨center k a b c, ?_⟩
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  all_goals exact center_dist k a b c hk ha hb hc _ (by simp)

private theorem coordinate_difference (k a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (o q : ℝ²) :
    a * b * ((dist (point k a) o ^ 2 - dist (point k a) q ^ 2) -
      (dist (point k b) o ^ 2 - dist (point k b) q ^ 2)) =
    2 * (b - a) * (a * b * (o 0 - q 0) - k * (o 1 - q 1)) := by
  simp only [_root_.OMA.FanHyperbola.dist_sq, point_zero, point_one]
  field_simp [ha, hb] <;> ring

private theorem coordinate_relation (k a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (o q : ℝ²)
    (h : dist (point k a) o ^ 2 - dist (point k a) q ^ 2 =
      dist (point k b) o ^ 2 - dist (point k b) q ^ 2) :
    a * b * (o 0 - q 0) - k * (o 1 - q 1) = 0 := by
  have hprod := (coordinate_difference k a b ha hb o q).symm
  rw [h, sub_self, mul_zero] at hprod
  exact (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab.symm))

/-- Direct uniqueness of the actual circle center, without introducing a
separate abstract circumradius function. -/
theorem center_unique (k a b c : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (o : ℝ²) (r : ℝ)
    (hA : dist (point k a) o = r)
    (hB : dist (point k b) o = r)
    (hC : dist (point k c) o = r) : o = center k a b c := by
  have eab := coordinate_relation k a b ha hb hab o (center k a b c) (by
    rw [hA, hB, center_dist_sq k a b c hk ha hb hc a (by simp),
      center_dist_sq k a b c hk ha hb hc b (by simp)])
  have eac := coordinate_relation k a c ha hc hac o (center k a b c) (by
    rw [hA, hC, center_dist_sq k a b c hk ha hb hc a (by simp),
      center_dist_sq k a b c hk ha hb hc c (by simp)])
  have hxprod : a * (b - c) * (o 0 - center k a b c 0) = 0 := by
    linear_combination eab - eac
  have hx : o 0 - center k a b c 0 = 0 :=
    (mul_eq_zero.mp hxprod).resolve_left (mul_ne_zero ha (sub_ne_zero.mpr hbc))
  have hyprod : k * (o 1 - center k a b c 1) = 0 := by
    rw [hx, mul_zero, zero_sub, neg_eq_zero] at eab
    exact eab
  have hy : o 1 - center k a b c 1 = 0 := (mul_eq_zero.mp hyprod).resolve_left hk
  exact _root_.OMA.FanHyperbola.ext2 (sub_eq_zero.mp hx) (sub_eq_zero.mp hy)

/-- The displayed radius is exactly the radius in the original predicate. -/
theorem onCircle_iff (k a b c r : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    _root_.Erdos827.OnCircleOfRadius {point k a, point k b, point k c} r ↔
      r = radius k a b c := by
  constructor
  · rintro ⟨o, ho⟩
    have hA := ho (point k a) (by simp)
    have hB := ho (point k b) (by simp)
    have hC := ho (point k c) (by simp)
    have eq := center_unique k a b c hk ha hb hc hab hac hbc o r hA hB hC
    rw [eq] at hA
    exact hA.symm.trans (center_dist k a b c hk ha hb hc a (by simp))
  · rintro rfl
    exact onCircle k a b c hk ha hb hc

/-- A cleared-denominator factorization suitable for exact zero-factor use. -/
theorem radiusSq_difference (k a b c d : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2) *
      (radiusSq k a b c - radiusSq k a b d) =
    (a ^ 2 * b ^ 2 + k ^ 2) * (c - d) * (c + d) *
      (a * b * c * d - k ^ 2) * (a * b * c * d + k ^ 2) := by
  unfold radiusSq
  field_simp [hk, ha, hb, hc, hd] <;> ring

theorem radius_eq_iff (k a b c d : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    radius k a b c = radius k a b d ↔
      c = d ∨ c = -d ∨ a * b * c * d = k ^ 2 ∨ a * b * c * d = -(k ^ 2) := by
  have hp : 0 < a ^ 2 * b ^ 2 + k ^ 2 := by
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    positivity
  have hden : 4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (pow_ne_zero 2 hk)) (pow_ne_zero 2 ha)) (pow_ne_zero 2 hb))
      (pow_ne_zero 2 hc)) (pow_ne_zero 2 hd)
  constructor
  · intro h
    have hs : radiusSq k a b c = radiusSq k a b d := by
      have hh := congrArg (fun r : ℝ => r ^ 2) h
      rwa [radius_sq k a b c hk ha hb hc, radius_sq k a b d hk ha hb hd] at hh
    have hz := (radiusSq_difference k a b c d hk ha hb hc hd).symm
    rw [hs, sub_self, mul_zero] at hz
    rcases mul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact False.elim ((ne_of_gt hp) h)
          · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · intro h
    have hz : (a ^ 2 * b ^ 2 + k ^ 2) * (c - d) * (c + d) *
        (a * b * c * d - k ^ 2) * (a * b * c * d + k ^ 2) = 0 := by
      rcases h with h | h | h | h
      all_goals rw [h]; ring
    have hs := (mul_eq_zero.mp ((radiusSq_difference k a b c d hk ha hb hc hd).trans hz)).resolve_left hden
    exact congrArg Real.sqrt (sub_eq_zero.mp hs)

/-- The fourth-point circle residual. Its positive-product factor is exact;
positivity of the product alone would not suffice for concyclicity. -/
theorem fourth_circle_residual (k a b c d : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a * b * c * d ^ 2) *
      (dist (point k d) (center k a b c) ^ 2 - radiusSq k a b c) =
    (d - a) * (d - b) * (d - c) * (a * b * c * d - k ^ 2) := by
  rw [_root_.OMA.FanHyperbola.dist_sq]
  change (a * b * c * d ^ 2) *
    ((d - (a + b + c + k ^ 2 / (a * b * c)) / 2) ^ 2 +
      (k / d - (k / a + k / b + k / c + a * b * c / k) / 2) ^ 2 - _) = _
  unfold radiusSq
  field_simp [hk, ha, hb, hc, hd] <;> ring

theorem four_onCircle_of_product (k a b c d : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hprod : a * b * c * d = k ^ 2) :
    _root_.Erdos827.OnCircleOfRadius {point k a, point k b, point k c, point k d}
      (radius k a b c) := by
  have hres := fourth_circle_residual k a b c d hk ha hb hc hd
  rw [hprod, sub_self, mul_zero] at hres
  have hden : a * b * c * d ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) (pow_ne_zero 2 hd)
  have hdSq := sub_eq_zero.mp ((mul_eq_zero.mp hres).resolve_left hden)
  have hdDist : dist (point k d) (center k a b c) = radius k a b c := by
    calc
      dist (point k d) (center k a b c) =
          Real.sqrt (dist (point k d) (center k a b c) ^ 2) :=
        (Real.sqrt_sq dist_nonneg).symm
      _ = radius k a b c := congrArg Real.sqrt hdSq
  refine ⟨center k a b c, ?_⟩
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact center_dist k a b c hk ha hb hc a (by simp)
  · exact center_dist k a b c hk ha hb hc b (by simp)
  · exact center_dist k a b c hk ha hb hc c (by simp)
  · exact hdDist

theorem positive_product_of_equal_radius (k a b c d : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hcd : c ≠ d) (hcdpos : 0 < c * d) (hprodpos : 0 < a * b * c * d)
    (heq : radius k a b c = radius k a b d) : a * b * c * d = k ^ 2 := by
  rcases (radius_eq_iff k a b c d hk ha hb hc hd).mp heq with h | h | h | h
  · exact False.elim (hcd h)
  · subst c
    nlinarith [sq_nonneg d]
  · exact h
  · nlinarith [sq_nonneg k]

/-- Two same-branch equal-radius triangles sharing a chord force a common
four-point circle, stated using the original geometric predicate. -/
theorem same_branch_four_onCircle (k a b c d r : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcdpos : 0 < c * d) (hprodpos : 0 < a * b * c * d)
    (hC : _root_.Erdos827.OnCircleOfRadius {point k a, point k b, point k c} r)
    (hD : _root_.Erdos827.OnCircleOfRadius {point k a, point k b, point k d} r) :
    _root_.Erdos827.OnCircleOfRadius {point k a, point k b, point k c, point k d} r := by
  have hCr := (onCircle_iff k a b c r hk ha hb hc hab hac hbc).mp hC
  have hDr := (onCircle_iff k a b d r hk ha hb hd hab had hbd).mp hD
  have hprod := positive_product_of_equal_radius k a b c d hk ha hb hc hd
    hcd hcdpos hprodpos (hCr.symm.trans hDr)
  rw [hCr]
  exact four_onCircle_of_product k a b c d hk ha hb hc hd hprod

end W08ConicRadius

namespace W08ConicRadiusGuards
open scoped Classical EuclideanGeometry

theorem center_dist_sq_explicit (k a b c : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∀ t ∈ ({a, b, c} : Finset ℝ),
      dist (WithLp.toLp 2 ![t, k / t] : ℝ²)
        (WithLp.toLp 2 ![(a + b + c + k ^ 2 / (a * b * c)) / 2,
          (k / a + k / b + k / c + a * b * c / k) / 2] : ℝ²) ^ 2 =
      ((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * c ^ 2 + k ^ 2) *
        (b ^ 2 * c ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2) := by
  exact _root_.W08ConicRadius.center_dist_sq k a b c hk ha hb hc

theorem onCircle_iff_explicit (k a b c r : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    _root_.Erdos827.OnCircleOfRadius
      {(WithLp.toLp 2 ![a, k / a] : ℝ²), (WithLp.toLp 2 ![b, k / b] : ℝ²),
        (WithLp.toLp 2 ![c, k / c] : ℝ²)} r ↔
      r = Real.sqrt (((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * c ^ 2 + k ^ 2) *
        (b ^ 2 * c ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2)) := by
  exact _root_.W08ConicRadius.onCircle_iff k a b c r hk ha hb hc hab hac hbc

theorem radius_eq_iff_explicit (k a b c d : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    Real.sqrt (((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * c ^ 2 + k ^ 2) *
      (b ^ 2 * c ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2)) =
    Real.sqrt (((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * d ^ 2 + k ^ 2) *
      (b ^ 2 * d ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * d ^ 2)) ↔
      c = d ∨ c = -d ∨ a * b * c * d = k ^ 2 ∨ a * b * c * d = -(k ^ 2) := by
  exact _root_.W08ConicRadius.radius_eq_iff k a b c d hk ha hb hc hd

theorem four_onCircle_explicit (k a b c d : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hprod : a * b * c * d = k ^ 2) :
    _root_.Erdos827.OnCircleOfRadius
      {(WithLp.toLp 2 ![a, k / a] : ℝ²), (WithLp.toLp 2 ![b, k / b] : ℝ²),
        (WithLp.toLp 2 ![c, k / c] : ℝ²), (WithLp.toLp 2 ![d, k / d] : ℝ²)}
      (Real.sqrt (((a ^ 2 * b ^ 2 + k ^ 2) * (a ^ 2 * c ^ 2 + k ^ 2) *
        (b ^ 2 * c ^ 2 + k ^ 2)) / (4 * k ^ 2 * a ^ 2 * b ^ 2 * c ^ 2))) := by
  exact _root_.W08ConicRadius.four_onCircle_of_product k a b c d hk ha hb hc hd hprod

theorem same_branch_four_onCircle_explicit (k a b c d r : ℝ) (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcdpos : 0 < c * d) (hprodpos : 0 < a * b * c * d)
    (hC : _root_.Erdos827.OnCircleOfRadius
      {(WithLp.toLp 2 ![a, k / a] : ℝ²), (WithLp.toLp 2 ![b, k / b] : ℝ²),
        (WithLp.toLp 2 ![c, k / c] : ℝ²)} r)
    (hD : _root_.Erdos827.OnCircleOfRadius
      {(WithLp.toLp 2 ![a, k / a] : ℝ²), (WithLp.toLp 2 ![b, k / b] : ℝ²),
        (WithLp.toLp 2 ![d, k / d] : ℝ²)} r) :
    _root_.Erdos827.OnCircleOfRadius
      {(WithLp.toLp 2 ![a, k / a] : ℝ²), (WithLp.toLp 2 ![b, k / b] : ℝ²),
        (WithLp.toLp 2 ![c, k / c] : ℝ²), (WithLp.toLp 2 ![d, k / d] : ℝ²)} r := by
  exact _root_.W08ConicRadius.same_branch_four_onCircle k a b c d r hk ha hb hc hd
    hab hac had hbc hbd hcd hcdpos hprodpos hC hD

end W08ConicRadiusGuards

#print axioms _root_.W08ConicRadius.point_injective
#print axioms _root_.W08ConicRadius.chord_dist_sq
#print axioms _root_.W08ConicRadius.radiusSq_pos
#print axioms _root_.W08ConicRadius.radius_sq
#print axioms _root_.W08ConicRadius.center_dist_sq
#print axioms _root_.W08ConicRadius.center_dist
#print axioms _root_.W08ConicRadius.onCircle
#print axioms _root_.W08ConicRadius.center_unique
#print axioms _root_.W08ConicRadius.onCircle_iff
#print axioms _root_.W08ConicRadius.radiusSq_difference
#print axioms _root_.W08ConicRadius.radius_eq_iff
#print axioms _root_.W08ConicRadius.fourth_circle_residual
#print axioms _root_.W08ConicRadius.four_onCircle_of_product
#print axioms _root_.W08ConicRadius.positive_product_of_equal_radius
#print axioms _root_.W08ConicRadius.same_branch_four_onCircle
#print axioms _root_.W08ConicRadiusGuards.center_dist_sq_explicit
#print axioms _root_.W08ConicRadiusGuards.onCircle_iff_explicit
#print axioms _root_.W08ConicRadiusGuards.radius_eq_iff_explicit
#print axioms _root_.W08ConicRadiusGuards.four_onCircle_explicit
#print axioms _root_.W08ConicRadiusGuards.same_branch_four_onCircle_explicit
