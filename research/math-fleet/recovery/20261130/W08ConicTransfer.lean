import W08ConicRadius
import W08ConicNormalization

/-!
# Actual circumradii after Euclidean conic normalization

UNCOMPILED: this new adapter requires its own exact hosted kernel check.
Its two local inputs were accepted in pass seventeen, but that acceptance
does not establish the declarations below.

The map is an affine isometry, so the radius is preserved exactly. The
canonical parameter is the first coordinate of the image of an original
point. All circle and distinct-circumradius predicates remain the original
Erdos827 definitions. A supplied radius coloring is retained unchanged.
Whole-configuration normalization is used only with an explicit same-fan
cover hypothesis; this module does not derive that hypothesis or a target.
-/

namespace W08ConicTransfer
open Finset EuclideanGeometry
open scoped Classical

/-- Circle membership at the same radius is invariant under the actual
affine isometry, in both directions and for arbitrary finite sets. -/
theorem onCircle_image_iff (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (T : Finset ℝ²) (r : ℝ) :
    _root_.Erdos827.OnCircleOfRadius (T.image e) r ↔
      _root_.Erdos827.OnCircleOfRadius T r := by
  constructor
  · rintro ⟨o, ho⟩
    refine ⟨e.symm o, ?_⟩
    intro p hp
    calc
      dist p (e.symm o) = dist (e p) (e (e.symm o)) :=
        (e.isometry.dist_eq p (e.symm o)).symm
      _ = dist (e p) o := by rw [e.apply_symm_apply]
      _ = r := ho (e p) (mem_image.mpr ⟨p, hp, rfl⟩)
  · rintro ⟨o, ho⟩
    refine ⟨e o, ?_⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact (e.isometry.dist_eq p o).trans (ho p hp)

/-- A genuine distinct-circumradius conclusion on the isometric image
pulls back to the original finite set. -/
theorem hasDistinct_of_image (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (S : Finset ℝ²)
    (h : _root_.Erdos827.HasDistinctCircumradii (S.image e)) :
    _root_.Erdos827.HasDistinctCircumradii S := by
  intro T hT U hU hT3 hU3 hTU r hrT hrU
  exact h (T.image e) (image_subset_image hT)
    (U.image e) (image_subset_image hU)
    ((card_image_of_injective T e.injective).trans hT3)
    ((card_image_of_injective U e.injective).trans hU3)
    (fun he => hTU (image_injective e.injective he)) r
    ((onCircle_image_iff e T r).mpr hrT)
    ((onCircle_image_iff e U r).mpr hrU)

theorem parameter_ne_zero (S : Finset ℝ²) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²)
    (κ : ℝ) (hκ : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ)
    {p : ℝ²} (hp : p ∈ S) : (e p) 0 ≠ 0 := by
  intro hz
  apply hκ
  have h := onS p hp
  rw [hz, zero_mul] at h
  exact h.symm

/-- No choice of parametrization is needed: its parameter is exactly the
first coordinate of the normalized point. -/
theorem point_eq (S : Finset ℝ²) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²)
    (κ : ℝ) (hκ : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ)
    {p : ℝ²} (hp : p ∈ S) :
    e p = _root_.W08ConicRadius.point κ ((e p) 0) := by
  apply _root_.OMA.FanHyperbola.ext2
  · rfl
  · change (e p) 1 = κ / (e p) 0
    apply (eq_div_iff (parameter_ne_zero S e κ hκ onS hp)).mpr
    simpa only [mul_comm] using onS p hp

theorem parameter_injOn (S : Finset ℝ²) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²)
    (κ : ℝ) (hκ : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ) :
    Set.InjOn (fun p : ℝ² => (e p) 0) (S : Set ℝ²) := by
  intro p hp q hq h
  apply e.injective
  calc
    e p = _root_.W08ConicRadius.point κ ((e p) 0) := point_eq S e κ hκ onS hp
    _ = _root_.W08ConicRadius.point κ ((e q) 0) :=
      congrArg (_root_.W08ConicRadius.point κ) h
    _ = e q := (point_eq S e κ hκ onS hq).symm

/-- The finite parameter set loses no original point and recovers exactly
the isometric image under the canonical curve map. -/
theorem parameter_image (S : Finset ℝ²) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²)
    (κ : ℝ) (hκ : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ) :
    (S.image (fun p => (e p) 0)).card = S.card ∧
      (∀ t ∈ S.image (fun p => (e p) 0), t ≠ 0) ∧
      (S.image (fun p => (e p) 0)).image (_root_.W08ConicRadius.point κ) =
        S.image e := by
  refine ⟨card_image_of_injOn (parameter_injOn S e κ hκ onS), ?_, ?_⟩
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    exact parameter_ne_zero S e κ hκ onS hp
  · rw [image_image]
    apply image_congr
    intro p hp
    exact (point_eq S e κ hκ onS hp).symm

/-- The original radius predicate for three original, distinct points is
equivalent to the exact radius formula at their canonical parameters. -/
theorem onCircle_triple_iff (S : Finset ℝ²) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²)
    (κ : ℝ) (hκ : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ)
    (a b c : ℝ²) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (r : ℝ) :
    _root_.Erdos827.OnCircleOfRadius {a, b, c} r ↔
      r = _root_.W08ConicRadius.radius κ ((e a) 0) ((e b) 0) ((e c) 0) := by
  have inj := parameter_injOn S e κ hκ onS
  have hab' : (e a) 0 ≠ (e b) 0 := fun h => hab (inj ha hb h)
  have hac' : (e a) 0 ≠ (e c) 0 := fun h => hac (inj ha hc h)
  have hbc' : (e b) 0 ≠ (e c) 0 := fun h => hbc (inj hb hc h)
  have imageTriple : ({a, b, c} : Finset ℝ²).image e =
      {_root_.W08ConicRadius.point κ ((e a) 0),
       _root_.W08ConicRadius.point κ ((e b) 0),
       _root_.W08ConicRadius.point κ ((e c) 0)} := by
    simp only [image_insert, image_singleton]
    exact congrArg₂ (fun (p : ℝ²) (T : Finset ℝ²) => insert p T) (point_eq S e κ hκ onS ha)
      (congrArg₂ (fun (p : ℝ²) (T : Finset ℝ²) => insert p T) (point_eq S e κ hκ onS hb)
        (congrArg (fun p : ℝ² => ({p} : Finset ℝ²)) (point_eq S e κ hκ onS hc)))
  calc
    _ ↔ _root_.Erdos827.OnCircleOfRadius (({a, b, c} : Finset ℝ²).image e) r :=
      (onCircle_image_iff e {a, b, c} r).symm
    _ ↔ _root_.Erdos827.OnCircleOfRadius
        {_root_.W08ConicRadius.point κ ((e a) 0),
         _root_.W08ConicRadius.point κ ((e b) 0),
         _root_.W08ConicRadius.point κ ((e c) 0)} r := by rw [imageTriple]
    _ ↔ _ := _root_.W08ConicRadius.onCircle_iff κ ((e a) 0) ((e b) 0) ((e c) 0) r hκ
      (parameter_ne_zero S e κ hκ onS ha)
      (parameter_ne_zero S e κ hκ onS hb)
      (parameter_ne_zero S e κ hκ onS hc) hab' hac' hbc'

/-- Any already chosen exact radius coloring agrees with the formula.
The original color function is supplied, not chosen again. -/
theorem color_triple_eq_radius (X S : Finset ℝ²) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²)
    (κ : ℝ) (hκ : κ ≠ 0) (hSX : S ⊆ X)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ)
    (color : Finset ℝ² → ℝ)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r)
    (a b c : ℝ²) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    color {a, b, c} =
      _root_.W08ConicRadius.radius κ ((e a) 0) ((e b) 0) ((e c) 0) := by
  have sub : ({a, b, c} : Finset ℝ²) ⊆ X := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hSX ha
    · exact hSX hb
    · exact hSX hc
  have card3 : ({a, b, c} : Finset ℝ²).card = 3 := by simp [hab, hac, hbc]
  exact (onCircle_triple_iff S e κ hκ onS a b c ha hb hc hab hac hbc
    (color {a, b, c})).mp ((realizes {a, b, c} sub card3 (color {a, b, c})).mp rfl)

/-- Instantiation with the actual normalization theorem. The full geometric
fan cover is explicit and is used for this same single isometry. -/
theorem parameters_of_fan_cover (X Q : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hQ : Q ∈ X.powersetCard 4)
    (supported : ∃ a ∈ X, a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)
    (cover : ∀ x ∈ X, x ∈ Q ∨ _root_.OMA.FanHyperbola.cycP x Q) :
    ∃ e : ℝ² ≃ᵃⁱ[ℝ] ℝ², ∃ κ : ℝ, κ ≠ 0 ∧
      (∀ p ∈ X, (e p) 0 * (e p) 1 = κ) ∧
      (∀ p ∈ X, (e p) 0 ≠ 0) ∧
      Set.InjOn (fun p : ℝ² => (e p) 0) (X : Set ℝ²) ∧
      (X.image (fun p => (e p) 0)).card = X.card ∧
      (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c → ∀ r : ℝ,
        _root_.Erdos827.OnCircleOfRadius {a, b, c} r ↔
          r = _root_.W08ConicRadius.radius κ ((e a) 0) ((e b) 0) ((e c) 0)) := by
  obtain ⟨e, κ, hκ, onX⟩ :=
    _root_.W08ConicNormalization.normalize_of_fan_cover X Q gp hQ supported cover
  refine ⟨e, κ, hκ, onX, ?_, parameter_injOn X e κ hκ onX,
    (parameter_image X e κ hκ onX).1, ?_⟩
  · intro p hp
    exact parameter_ne_zero X e κ hκ onX hp
  · intro a ha b hb c hc hab hac hbc r
    exact onCircle_triple_iff X e κ hκ onX a b c ha hb hc hab hac hbc r

end W08ConicTransfer

namespace W08ConicTransferGuards
open Finset EuclideanGeometry
open scoped Classical

/-- Both sides independently expose the actual center and distance witnesses. -/
theorem isometry_circle_explicit (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²) (T : Finset ℝ²) (r : ℝ) :
    (∃ o : ℝ², ∀ p ∈ T.image e, dist p o = r) ↔
      (∃ o : ℝ², ∀ p ∈ T, dist p o = r) :=
  _root_.W08ConicTransfer.onCircle_image_iff e T r

/-- Coordinates, injectivity, and cardinality are stated without a parameter alias. -/
theorem parameters_explicit (S : Finset ℝ²) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²)
    (κ : ℝ) (hκ : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ) :
    (∀ p ∈ S, (e p) 0 ≠ 0 ∧ (e p) 1 = κ / (e p) 0) ∧
      (∀ p ∈ S, ∀ q ∈ S, (e p) 0 = (e q) 0 → p = q) ∧
      (S.image (fun p => (e p) 0)).card = S.card ∧
      (S.image (fun p => (e p) 0)).image
          (fun t : ℝ => (WithLp.toLp 2 ![t, κ / t] : ℝ²)) = S.image e := by
  refine ⟨?_, ?_, (_root_.W08ConicTransfer.parameter_image S e κ hκ onS).1,
    (_root_.W08ConicTransfer.parameter_image S e κ hκ onS).2.2⟩
  · intro p hp
    refine ⟨_root_.W08ConicTransfer.parameter_ne_zero S e κ hκ onS hp, ?_⟩
    exact congrArg (fun q : ℝ² => q 1) (_root_.W08ConicTransfer.point_eq S e κ hκ onS hp)
  · exact _root_.W08ConicTransfer.parameter_injOn S e κ hκ onS

/-- The original circle predicate and the full square-root expression are
independent parts of this guard's specification. -/
theorem original_radius_explicit (S : Finset ℝ²) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²)
    (κ : ℝ) (hκ : κ ≠ 0)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ)
    (a b c : ℝ²) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (r : ℝ) :
    (∃ o : ℝ², ∀ p ∈ ({a, b, c} : Finset ℝ²), dist p o = r) ↔
      r = Real.sqrt
        ((((e a) 0) ^ 2 * ((e b) 0) ^ 2 + κ ^ 2) *
         (((e a) 0) ^ 2 * ((e c) 0) ^ 2 + κ ^ 2) *
         (((e b) 0) ^ 2 * ((e c) 0) ^ 2 + κ ^ 2) /
         (4 * κ ^ 2 * ((e a) 0) ^ 2 * ((e b) 0) ^ 2 * ((e c) 0) ^ 2)) :=
  _root_.W08ConicTransfer.onCircle_triple_iff S e κ hκ onS a b c ha hb hc hab hac hbc r

/-- The same supplied coloring, with its actual geometric realization premise. -/
theorem same_color_explicit (X S : Finset ℝ²) (e : ℝ² ≃ᵃⁱ[ℝ] ℝ²)
    (κ : ℝ) (hκ : κ ≠ 0) (hSX : S ⊆ X)
    (onS : ∀ p ∈ S, (e p) 0 * (e p) 1 = κ)
    (color : Finset ℝ² → ℝ)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ,
      color T = r ↔ ∃ o : ℝ², ∀ p ∈ T, dist p o = r)
    (a b c : ℝ²) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    color {a, b, c} = Real.sqrt
      ((((e a) 0) ^ 2 * ((e b) 0) ^ 2 + κ ^ 2) *
       (((e a) 0) ^ 2 * ((e c) 0) ^ 2 + κ ^ 2) *
       (((e b) 0) ^ 2 * ((e c) 0) ^ 2 + κ ^ 2) /
       (4 * κ ^ 2 * ((e a) 0) ^ 2 * ((e b) 0) ^ 2 * ((e c) 0) ^ 2)) :=
  _root_.W08ConicTransfer.color_triple_eq_radius X S e κ hκ hSX onS color realizes
    a b c ha hb hc hab hac hbc

/-- The fan-cover input is fully expanded; normalization of all of X is
never inferred from a single supported four-set. -/
theorem fan_cover_explicit (X Q : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hQX : Q ⊆ X) (hQ4 : Q.card = 4)
    (supported : ∃ a ∈ X, a ∉ Q ∧
      ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)
    (cover : ∀ x ∈ X, x ∈ Q ∨
      ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
        _root_.Erdos827.OnCircleOfRadius {x, b₁, b₂} r ∧
        _root_.Erdos827.OnCircleOfRadius {x, b₂, b₃} r ∧
        _root_.Erdos827.OnCircleOfRadius {x, b₃, b₄} r ∧
        _root_.Erdos827.OnCircleOfRadius {x, b₄, b₁} r) :
    ∃ e : ℝ² ≃ᵃⁱ[ℝ] ℝ², ∃ κ : ℝ, κ ≠ 0 ∧
      (∀ p ∈ X, (e p) 0 * (e p) 1 = κ) ∧
      (∀ p ∈ X, (e p) 0 ≠ 0) ∧
      (∀ p ∈ X, ∀ q ∈ X, (e p) 0 = (e q) 0 → p = q) ∧
      (X.image (fun p => (e p) 0)).card = X.card ∧
      (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a ≠ b → a ≠ c → b ≠ c → ∀ r : ℝ,
        (∃ o : ℝ², ∀ p ∈ ({a, b, c} : Finset ℝ²), dist p o = r) ↔
          r = Real.sqrt
            ((((e a) 0) ^ 2 * ((e b) 0) ^ 2 + κ ^ 2) *
             (((e a) 0) ^ 2 * ((e c) 0) ^ 2 + κ ^ 2) *
             (((e b) 0) ^ 2 * ((e c) 0) ^ 2 + κ ^ 2) /
             (4 * κ ^ 2 * ((e a) 0) ^ 2 * ((e b) 0) ^ 2 * ((e c) 0) ^ 2))) :=
  _root_.W08ConicTransfer.parameters_of_fan_cover X Q gp
    (mem_powersetCard.mpr ⟨hQX, hQ4⟩) supported cover

end W08ConicTransferGuards

#print axioms _root_.W08ConicRadius.onCircle_iff
#print axioms _root_.W08ConicNormalization.normalize_of_fan_cover
#print axioms _root_.W08ConicTransfer.onCircle_image_iff
#print axioms _root_.W08ConicTransfer.hasDistinct_of_image
#print axioms _root_.W08ConicTransfer.parameter_ne_zero
#print axioms _root_.W08ConicTransfer.point_eq
#print axioms _root_.W08ConicTransfer.parameter_injOn
#print axioms _root_.W08ConicTransfer.parameter_image
#print axioms _root_.W08ConicTransfer.onCircle_triple_iff
#print axioms _root_.W08ConicTransfer.color_triple_eq_radius
#print axioms _root_.W08ConicTransfer.parameters_of_fan_cover
#print axioms _root_.W08ConicTransferGuards.isometry_circle_explicit
#print axioms _root_.W08ConicTransferGuards.parameters_explicit
#print axioms _root_.W08ConicTransferGuards.original_radius_explicit
#print axioms _root_.W08ConicTransferGuards.same_color_explicit
#print axioms _root_.W08ConicTransferGuards.fan_cover_explicit
