import W08ConicTransfer
import W08ConicScale
import W08ConicSeven
import W08ConicNineteenSelection
import W08OrderedParameters

/-!
# Nineteen actual points on one normalized rectangular hyperbola

UNCOMPILED: this integration source requires its own exact hosted check.
The main statement assumes only the actual subset, original general
position, nineteen-point cardinality, and a supplied affine isometry to
xy = κ with κ nonzero. Coordinate injectivity, scalar four-product
exclusion, the complete finite ordering, and actual circle realization
are derived. The five-point conclusion uses the original geometric
predicate. No whole-configuration fan cover is inferred here.
-/

namespace W08ConicCap
open Finset EuclideanGeometry
open scoped BigOperators

private def tripleList : List (Finset (Fin 5)) :=
  [{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
   {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}]

/-- The closed finite certificate covers every three-subset, independently
of all later real parameters and geometric inputs. -/
private theorem mem_tripleList_iff (T : Finset (Fin 5)) :
    T ∈ tripleList ↔ T.card = 3 := by
  have all : ∀ T : Finset (Fin 5), T ∈ tripleList ↔ T.card = 3 := by decide
  exact all T

open scoped Classical

private noncomputable def triangleValue (ρ : Fin 5 → ℝ) (T : Finset (Fin 5)) : ℝ :=
  (∏ i ∈ T, ρ i) + 1 / (∏ i ∈ T, ρ i) + ∑ i ∈ T, (ρ i + 1 / ρ i)

private theorem triangleValue_triple (ρ : Fin 5 → ℝ) (a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triangleValue ρ {a, b, c} = _root_.W08ConicOrder.Phi (ρ a) (ρ b) (ρ c) := by
  simp [triangleValue, _root_.W08ConicOrder.Phi, hab, hac, hbc, add_assoc, mul_assoc]

private theorem phi_inverse (a b c : ℝ) :
    _root_.W08ConicOrder.Phi a⁻¹ b⁻¹ c⁻¹ = _root_.W08ConicOrder.Phi a b c := by
  simp only [_root_.W08ConicOrder.Phi, one_div, mul_inv_rev, inv_inv]
  ring

private def fiveLabels (a b c d e : Fin 7) : Fin 5 → Fin 7 := ![a, b, c, d, e]

private theorem fiveLabels_injective (a b c d e : Fin 7)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    Function.Injective (fiveLabels a b c d e) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [fiveLabels] at hij ⊢ <;> omega

private theorem five_from_good (v σ : Fin 7 → ℝ)
    (good : _root_.W08ConicSelection.GoodSeven σ)
    (samePhi : ∀ a b c : Fin 7,
      _root_.W08ConicOrder.Phi (σ a) (σ b) (σ c) =
        _root_.W08ConicOrder.Phi (v a) (v b) (v c)) :
    ∃ g : Fin 5 → Fin 7, Function.Injective g ∧
      (tripleList.map (triangleValue (fun i => v (g i)))).Nodup := by
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hcard, hn⟩ :=
    _root_.W08ConicSeven.exists_five_phi_nodup σ good.1 good.2.1 good.2.2
  simp only [samePhi] at hn
  let g := fiveLabels a b c d e
  let q : Fin 5 → ℝ := fun i => v (g i)
  refine ⟨g, fiveLabels_injective a b c d e hab hbc hcd hde, ?_⟩
  change (tripleList.map (triangleValue q)).Nodup
  simp only [tripleList, List.map_cons, List.map_nil]
  rw [triangleValue_triple q 0 1 2 (by decide) (by decide) (by decide),
    triangleValue_triple q 0 1 3 (by decide) (by decide) (by decide),
    triangleValue_triple q 0 1 4 (by decide) (by decide) (by decide),
    triangleValue_triple q 0 2 3 (by decide) (by decide) (by decide),
    triangleValue_triple q 0 2 4 (by decide) (by decide) (by decide),
    triangleValue_triple q 0 3 4 (by decide) (by decide) (by decide),
    triangleValue_triple q 1 2 3 (by decide) (by decide) (by decide),
    triangleValue_triple q 1 2 4 (by decide) (by decide) (by decide),
    triangleValue_triple q 1 3 4 (by decide) (by decide) (by decide),
    triangleValue_triple q 2 3 4 (by decide) (by decide) (by decide)]
  exact hn

private theorem five_from_alternative (v : Fin 7 → ℝ)
    (good : _root_.W08ConicSelection.GoodSeven v ∨
      _root_.W08ConicSelection.GoodSeven (fun i => (v i)⁻¹)) :
    ∃ g : Fin 5 → Fin 7, Function.Injective g ∧
      (tripleList.map (triangleValue (fun i => v (g i)))).Nodup := by
  rcases good with h | h
  · exact five_from_good v v h (fun _ _ _ => rfl)
  · exact five_from_good v (fun i => (v i)⁻¹) h
      (fun a b c => phi_inverse (v a) (v b) (v c))

/-- The scalar value of every genuine triple is derived from its actual
circle witness and the exact positive radius scale. -/
private theorem circle_scaled_value (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (κ : ℝ) (hk : κ ≠ 0)
    (u : Fin 5 → ℝ) (hinj : Function.Injective u) (hnz : ∀ i, u i ≠ 0)
    (T : Finset (Fin 5)) (hT : T.card = 3) (r : ℝ)
    (circle : _root_.Erdos827.OnCircleOfRadius
      (T.image (fun i => e.symm (_root_.W08ConicRadius.point κ (u i)))) r) :
    r ^ 2 = |κ| / 4 * triangleValue (fun i => u i ^ 2 / |κ|) T := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  have circle' : _root_.Erdos827.OnCircleOfRadius
      {_root_.W08ConicRadius.point κ (u a), _root_.W08ConicRadius.point κ (u b),
       _root_.W08ConicRadius.point κ (u c)} r := by
    have h := (_root_.W08ConicTransfer.onCircle_image_iff e _ r).mpr circle
    simpa only [image_insert, image_singleton, AffineIsometryEquiv.apply_symm_apply] using h
  have hr := (_root_.W08ConicRadius.onCircle_iff κ (u a) (u b) (u c) r hk
    (hnz a) (hnz b) (hnz c)
    (fun h => hab (hinj h)) (fun h => hac (hinj h)) (fun h => hbc (hinj h))).mp circle'
  rw [hr, _root_.W08ConicRadius.radius_sq κ (u a) (u b) (u c) hk
    (hnz a) (hnz b) (hnz c),
    triangleValue_triple (fun i => u i ^ 2 / |κ|) a b c hab hac hbc]
  exact _root_.W08ConicScale.squared_radius_eq_scaled_phi κ (u a) (u b) (u c)
    hk (hnz a) (hnz b) (hnz c)

private theorem image_pullback (p : Fin 5 → ℝ²) (T : Finset ℝ²)
    (hT : T ⊆ Finset.univ.image p) :
    (Finset.univ.filter (fun i => p i ∈ T)).image p = T := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hT hx)
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

/-- Ten distinct values cover all actual triples, because the finite
pullback of each three-subset is one of the ten enumerated label sets. -/
private theorem rainbow_of_ten (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (κ : ℝ) (hk : κ ≠ 0)
    (u : Fin 5 → ℝ) (hinj : Function.Injective u) (hnz : ∀ i, u i ≠ 0)
    (values : (tripleList.map (triangleValue (fun i => u i ^ 2 / |κ|))).Nodup) :
    _root_.Erdos827.HasDistinctCircumradii
      (Finset.univ.image (fun i => e.symm (_root_.W08ConicRadius.point κ (u i)))) := by
  let p : Fin 5 → ℝ² := fun i => e.symm (_root_.W08ConicRadius.point κ (u i))
  have pinj : Function.Injective p :=
    e.symm.injective.comp ((_root_.W08ConicRadius.point_injective κ).comp hinj)
  intro T hT U hU hT3 hU3 hTU r hrT hrU
  let A := Finset.univ.filter (fun i => p i ∈ T)
  let B := Finset.univ.filter (fun i => p i ∈ U)
  have imageA : A.image p = T := image_pullback p T hT
  have imageB : B.image p = U := image_pullback p U hU
  have cardA : A.card = 3 := by
    rw [← card_image_of_injective A pinj, imageA]
    exact hT3
  have cardB : B.card = 3 := by
    rw [← card_image_of_injective B pinj, imageB]
    exact hU3
  have valueA := circle_scaled_value e κ hk u hinj hnz A cardA r (by
    change _root_.Erdos827.OnCircleOfRadius (A.image p) r
    rw [imageA]
    exact hrT)
  have valueB := circle_scaled_value e κ hk u hinj hnz B cardB r (by
    change _root_.Erdos827.OnCircleOfRadius (B.image p) r
    rw [imageB]
    exact hrU)
  have same : triangleValue (fun i => u i ^ 2 / |κ|) A =
      triangleValue (fun i => u i ^ 2 / |κ|) B := by
    apply mul_left_cancel₀ (div_ne_zero (abs_ne_zero.mpr hk) (by norm_num : (4 : ℝ) ≠ 0))
    exact valueA.symm.trans valueB
  have AB : A = B := List.inj_on_of_nodup_map values
    ((mem_tripleList_iff A).mpr cardA) ((mem_tripleList_iff B).mpr cardB) same
  apply hTU
  rw [← imageA, ← imageB, AB]

/-- Original general position excludes the positive raw four-product.
The exclusion is derived through an actual common circle, not supplied as
an additional scalar hypothesis. -/
theorem coordinate_four_product_ne (X S : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hSX : S ⊆ X) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (κ : ℝ) (hk : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ)
    (a b c d : ℝ²) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (e a) 0 * (e b) 0 * (e c) 0 * (e d) 0 ≠ κ ^ 2 := by
  intro hp
  have hcircle := _root_.W08ConicRadius.four_onCircle_of_product
    κ ((e a) 0) ((e b) 0) ((e c) 0) ((e d) 0) hk
    (_root_.W08ConicTransfer.parameter_ne_zero S e κ hk onS ha)
    (_root_.W08ConicTransfer.parameter_ne_zero S e κ hk onS hb)
    (_root_.W08ConicTransfer.parameter_ne_zero S e κ hk onS hc)
    (_root_.W08ConicTransfer.parameter_ne_zero S e κ hk onS hd) hp
  rw [← _root_.W08ConicTransfer.point_eq S e κ hk onS ha,
    ← _root_.W08ConicTransfer.point_eq S e κ hk onS hb,
    ← _root_.W08ConicTransfer.point_eq S e κ hk onS hc,
    ← _root_.W08ConicTransfer.point_eq S e κ hk onS hd] at hcircle
  have original : _root_.Erdos827.OnCircleOfRadius {a, b, c, d}
      (_root_.W08ConicRadius.radius κ ((e a) 0) ((e b) 0) ((e c) 0)) := by
    apply (_root_.W08ConicTransfer.onCircle_image_iff e {a, b, c, d} _).mp
    simpa only [image_insert, image_singleton] using hcircle
  obtain ⟨o, ho⟩ := original
  have sub : ({a, b, c, d} : Finset ℝ²) ⊆ X := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hSX ha
    · exact hSX hb
    · exact hSX hc
    · exact hSX hd
  apply gp.2 (({a, b, c, d} : Finset ℝ²) : Set ℝ²) sub
  · simp [hab, hac, had, hbc, hbd, hcd]
  · exact ⟨o, _root_.W08ConicRadius.radius κ ((e a) 0) ((e b) 0) ((e c) 0), ho⟩

/-- Nineteen original points in general position on one supplied isometric
normalization contain five points with the original distinct-circumradius
property. All scalar premises of the finite selector are derived here. -/
theorem nineteen_on_normalized (X S : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hSX : S ⊆ X) (hS : S.card = 19)
    (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (κ : ℝ) (hk : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ) :
    ∃ Y ⊆ S, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y := by
  let R : Finset ℝ := S.image (fun p => (e p) 0)
  have params := _root_.W08ConicTransfer.parameter_image S e κ hk onS
  have hR : R.card = 19 := params.1.trans hS
  obtain ⟨t, tinj, timage, tmono⟩ := _root_.W08OrderedParameters.exists_nineteen R hR
  have tmem (i : Fin 19) : t i ∈ R := by
    rw [← timage]
    exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have tnz : ∀ i, t i ≠ 0 := fun i => params.2.1 (t i) (tmem i)
  let p : Fin 19 → ℝ² := fun i => e.symm (_root_.W08ConicRadius.point κ (t i))
  have pinj : Function.Injective p :=
    e.symm.injective.comp ((_root_.W08ConicRadius.point_injective κ).comp tinj)
  have pmem (i : Fin 19) : p i ∈ S := by
    obtain ⟨q, hq, heq⟩ := mem_image.mp (tmem i)
    have hpq : p i = q := by
      apply e.injective
      change e (e.symm (_root_.W08ConicRadius.point κ (t i))) = e q
      rw [e.apply_symm_apply, ← heq]
      exact (_root_.W08ConicTransfer.point_eq S e κ hk onS hq).symm
    rw [hpq]
    exact hq
  have pcoord (i : Fin 19) : (e (p i)) 0 = t i := by
    simp only [p, AffineIsometryEquiv.apply_symm_apply, _root_.W08ConicRadius.point_zero]
  have noProduct : ∀ a b c d : Fin 19,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      t a * t b * t c * t d ≠ κ ^ 2 := by
    intro a b c d hab hac had hbc hbd hcd
    have h := coordinate_four_product_ne X S gp hSX e κ hk onS
      (p a) (p b) (p c) (p d) (pmem a) (pmem b) (pmem c) (pmem d)
      (fun h => hab (pinj h)) (fun h => hac (pinj h)) (fun h => had (pinj h))
      (fun h => hbc (pinj h)) (fun h => hbd (pinj h)) (fun h => hcd (pinj h))
    simpa only [pcoord] using h
  obtain ⟨f, finj, good⟩ := _root_.W08ConicNineteenSelection.seven_selection
    κ t hk tinj tnz tmono noProduct
  obtain ⟨g, ginj, values⟩ :=
    five_from_alternative (fun i => t (f i) ^ 2 / |κ|) good
  let u : Fin 5 → ℝ := fun i => t (f (g i))
  have uinj : Function.Injective u := tinj.comp (finj.comp ginj)
  have unz : ∀ i, u i ≠ 0 := fun i => tnz (f (g i))
  let P : Fin 5 → ℝ² := fun i => e.symm (_root_.W08ConicRadius.point κ (u i))
  have Pinj : Function.Injective P :=
    e.symm.injective.comp ((_root_.W08ConicRadius.point_injective κ).comp uinj)
  refine ⟨Finset.univ.image P, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
    exact pmem (f (g i))
  · rw [card_image_of_injective _ Pinj]
    simp only [card_univ, Fintype.card_fin]
  · exact rainbow_of_ten e κ hk u uinj unz values

/-- The contrapositive cardinality cap applies only to the actually
normalized subset and its explicitly stated absence of a rainbow five. -/
theorem normalized_card_le_eighteen (X S : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hSX : S ⊆ X) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (κ : ℝ) (hk : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ)
    (noRainbow : ¬ ∃ Y ⊆ S, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    S.card ≤ 18 := by
  by_contra h
  have h19 : 19 ≤ S.card := by omega
  obtain ⟨T, hTS, hT19⟩ := exists_subset_card_eq h19
  obtain ⟨Y, hYT, hY5, rainbow⟩ := nineteen_on_normalized X T gp
    (hTS.trans hSX) hT19 e κ hk (fun p hp => onS p (hTS hp))
  exact noRainbow ⟨Y, hYT.trans hTS, hY5, rainbow⟩

end W08ConicCap

namespace W08ConicCapGuards
open Finset EuclideanGeometry
open scoped Classical

theorem positive_four_product_excluded_explicit (X S : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hSX : S ⊆ X) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (κ : ℝ) (hk : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ)
    (a b c d : ℝ²) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (e a) 0 * (e b) 0 * (e c) 0 * (e d) 0 ≠ κ ^ 2 :=
  _root_.W08ConicCap.coordinate_four_product_ne X S gp hSX e κ hk onS
    a b c d ha hb hc hd hab hac had hbc hbd hcd

/-- The five-point conclusion independently expands both the distinct
triple condition and the actual center/distance circle predicates. -/
theorem nineteen_explicit (X S : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hSX : S ⊆ X) (hS : S.card = 19)
    (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (κ : ℝ) (hk : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ) :
    ∃ Y ⊆ S, Y.card = 5 ∧
      ∀ T ⊆ Y, ∀ U ⊆ Y, T.card = 3 → U.card = 3 → T ≠ U → ∀ r : ℝ,
        (∃ o : ℝ², ∀ p ∈ T, dist p o = r) →
          ¬ (∃ o : ℝ², ∀ p ∈ U, dist p o = r) :=
  _root_.W08ConicCap.nineteen_on_normalized X S gp hSX hS e κ hk onS

/-- No-rainbow and normalization are both explicit for this same subset. -/
theorem card_cap_explicit (X S : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hSX : S ⊆ X) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (κ : ℝ) (hk : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ)
    (noRainbow : ¬ ∃ Y ⊆ S, Y.card = 5 ∧
      ∀ T ⊆ Y, ∀ U ⊆ Y, T.card = 3 → U.card = 3 → T ≠ U → ∀ r : ℝ,
        (∃ o : ℝ², ∀ p ∈ T, dist p o = r) →
          ¬ (∃ o : ℝ², ∀ p ∈ U, dist p o = r)) :
    S.card ≤ 18 :=
  _root_.W08ConicCap.normalized_card_le_eighteen X S gp hSX e κ hk onS noRainbow

end W08ConicCapGuards

#print axioms _root_.W08ConicRadius.four_onCircle_of_product
#print axioms _root_.W08ConicTransfer.onCircle_image_iff
#print axioms _root_.W08ConicScale.squared_radius_eq_scaled_phi
#print axioms _root_.W08ConicSeven.exists_five_phi_nodup
#print axioms _root_.W08ConicNineteenSelection.seven_selection
#print axioms _root_.W08OrderedParameters.exists_nineteen
#print axioms _root_.W08ConicCap.coordinate_four_product_ne
#print axioms _root_.W08ConicCap.nineteen_on_normalized
#print axioms _root_.W08ConicCap.normalized_card_le_eighteen
#print axioms _root_.W08ConicCapGuards.positive_four_product_excluded_explicit
#print axioms _root_.W08ConicCapGuards.nineteen_explicit
#print axioms _root_.W08ConicCapGuards.card_cap_explicit
