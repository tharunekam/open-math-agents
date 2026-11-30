import Mathlib
import W08HyperbolaSupport

/-!
# Euclidean normalization of the actual fan conic

UNCOMPILED research source until these exact bytes and the required dependency
reports pass a hosted check. This module uses the original `cf`, `on_hyp`,
`label`, and general-position predicates. It introduces no geometric axiom.

The center is exactly M / 4. A unit complex square root supplies a rotation,
so the normalizing map is an affine isometry, without a similarity scale.
Five original points in general position exclude the zero-product conic.

Original fan-conic source: tharunekam/open-math-agents at
9022c04362ddea54f83818720ab39cf3251986c7, H3 proof blob
038270f2f0f784441c5e29905911ccc56f85c6d0, credited to @bnb9001.
See W08ConicNormalization-notes.md for exact provenance and scope.
-/

open Finset EuclideanGeometry
open scoped Classical BigOperators

noncomputable section

namespace W08ConicNormalization

/-- Completing the square for the original coefficient vector introduces
the explicit center M / 4 and no linear change of scale. -/
theorem centered_cf (M x : ℝ²) (U0 U1 W0 W1 : ℝ) :
    _root_.OMA.FanHyperbola.ev (_root_.OMA.FanHyperbola.cf M U0 U1 W0 W1)
        (x 0) (x 1) =
      16 * ((U1 - W1) * ((x 0 - M 0 / 4) ^ 2 - (x 1 - M 1 / 4) ^ 2) +
        2 * (W0 - U0) * (x 0 - M 0 / 4) * (x 1 - M 1 / 4)) +
        (U0 * W1 - U1 * W0) := by
  simp [_root_.OMA.FanHyperbola.ev, _root_.OMA.FanHyperbola.cf]
  ring

private theorem rotation_coefficients (δ ε : ℝ) (nd : δ ^ 2 + ε ^ 2 ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ w : Circle,
      ρ * ((w : ℂ).re ^ 2 - (w : ℂ).im ^ 2) = ε ∧
      2 * ρ * (w : ℂ).re * (w : ℂ).im = δ := by
  let z : ℂ := ⟨ε, δ⟩
  have hz : z ≠ 0 := by
    intro h
    have hε : ε = 0 := by simpa [z] using congrArg Complex.re h
    have hδ : δ = 0 := by simpa [z] using congrArg Complex.im h
    apply nd
    rw [hε, hδ]
    norm_num
  let ρ : ℝ := ‖z‖
  have hρ : 0 < ρ := norm_pos_iff.mpr hz
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z / (ρ : ℂ))
    (show 0 < (2 : ℕ) by decide)
  have hwSq : ‖w‖ ^ 2 = 1 := by
    calc
      ‖w‖ ^ 2 = ‖w ^ 2‖ := (norm_pow w 2).symm
      _ = ‖z / (ρ : ℂ)‖ := congrArg norm hw
      _ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
        change ρ / ρ = 1
        exact div_self hρ.ne'
  have hwNorm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  let u : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hwNorm⟩
  have prod : (ρ : ℂ) * w ^ 2 = z := by
    rw [hw]
    field_simp [hρC] <;> ring
  have hre := congrArg Complex.re prod
  have him := congrArg Complex.im prod
  simp [z, pow_two] at hre him
  refine ⟨ρ, hρ, u, ?_, ?_⟩
  · change ρ * (w.re ^ 2 - w.im ^ 2) = ε
    nlinarith only [hre]
  · change 2 * ρ * w.re * w.im = δ
    nlinarith only [him]

private def planeRotation (w : Circle) : ℝ² ≃ₗᵢ[ℝ] ℝ² :=
  (Complex.orthonormalBasisOneI.repr.symm.trans (_root_.rotation w)).trans
    Complex.orthonormalBasisOneI.repr

private def normalMap (M : ℝ²) (w : Circle) : ℝ² ≃ᵃⁱ[ℝ] ℝ² :=
  ((AffineIsometryEquiv.vaddConst ℝ ((1 / 4 : ℝ) • M)).symm).trans
    (planeRotation w).toAffineIsometryEquiv

private theorem normalMap_zero (M x : ℝ²) (w : Circle) :
    (normalMap M w x) 0 =
      (w : ℂ).re * (x 0 - M 0 / 4) - (w : ℂ).im * (x 1 - M 1 / 4) := by
  change (((w : ℂ) *
    (((x - (1 / 4 : ℝ) • M) 0 : ℂ) +
      ((x - (1 / 4 : ℝ) • M) 1 : ℂ) * Complex.I)).re) = _
  simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem normalMap_one (M x : ℝ²) (w : Circle) :
    (normalMap M w x) 1 =
      (w : ℂ).im * (x 0 - M 0 / 4) + (w : ℂ).re * (x 1 - M 1 / 4) := by
  change (((w : ℂ) *
    (((x - (1 / 4 : ℝ) • M) 0 : ℂ) +
      ((x - (1 / 4 : ℝ) • M) 1 : ℂ) * Complex.I)).im) = _
  simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem normalMap_cross (M a b c : ℝ²) (w : Circle) :
    ((normalMap M w b) 0 - (normalMap M w a) 0) *
        ((normalMap M w c) 1 - (normalMap M w a) 1) -
      ((normalMap M w b) 1 - (normalMap M w a) 1) *
        ((normalMap M w c) 0 - (normalMap M w a) 0) =
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  have hn : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe w
  simp only [normalMap_zero, normalMap_one]
  calc
    _ = ((w : ℂ).re ^ 2 + (w : ℂ).im ^ 2) *
        ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) := by ring
    _ = _ := by rw [hn, one_mul]

private theorem axis_card_le_two (X S : Finset ℝ²) (M : ℝ²) (w : Circle)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hSX : S ⊆ X) (i : Fin 2) :
    (S.filter (fun x => (normalMap M w x) i = 0)).card ≤ 2 := by
  by_contra h
  have hthree : 2 < (S.filter (fun x => (normalMap M w x) i = 0)).card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hthree
  obtain ⟨haS, hai⟩ := mem_filter.mp ha
  obtain ⟨hbS, hbi⟩ := mem_filter.mp hb
  obtain ⟨hcS, hci⟩ := mem_filter.mp hc
  have cross : (b 0 - a 0) * (c 1 - a 1) -
      (b 1 - a 1) * (c 0 - a 0) = 0 := by
    rw [← normalMap_cross M a b c w]
    fin_cases i
    · change (normalMap M w a) 0 = 0 at hai
      change (normalMap M w b) 0 = 0 at hbi
      change (normalMap M w c) 0 = 0 at hci
      rw [hai, hbi, hci]
      ring
    · change (normalMap M w a) 1 = 0 at hai
      change (normalMap M w b) 1 = 0 at hbi
      change (normalMap M w c) 1 = 0 at hci
      rw [hai, hbi, hci]
      ring
  exact gp.1 (hSX haS) (hSX hbS) (hSX hcS) hab hbc hac
    (_root_.OMA.FanHyperbola.collinear_of_cr3 hab cross)

private theorem zero_product_card_le_four (X S : Finset ℝ²) (M : ℝ²) (w : Circle)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hSX : S ⊆ X)
    (zero : ∀ x ∈ S, (normalMap M w x) 0 * (normalMap M w x) 1 = 0) :
    S.card ≤ 4 := by
  have sub : S ⊆ (S.filter (fun x => (normalMap M w x) 0 = 0)) ∪
      (S.filter (fun x => (normalMap M w x) 1 = 0)) := by
    intro x hx
    rcases mul_eq_zero.mp (zero x hx) with h0 | h1
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, h0⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h1⟩)
  have hs := card_le_card sub
  have hu := card_union_le
    (S.filter (fun x => (normalMap M w x) 0 = 0))
    (S.filter (fun x => (normalMap M w x) 1 = 0))
  have h0 := axis_card_le_two X S M w gp hSX 0
  have h1 := axis_card_le_two X S M w gp hSX 1
  omega

/-- An original trace-zero fan coefficient vector through at least five points
in general position is isometric to xy = κ with κ nonzero. -/
theorem normalize_cf (X S : Finset ℝ²) (M : ℝ²) (U0 U1 W0 W1 : ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hSX : S ⊆ X) (hS : 5 ≤ S.card)
    (nd : (U1 - W1) ^ 2 + (W0 - U0) ^ 2 ≠ 0)
    (onS : ∀ x ∈ S,
      _root_.OMA.FanHyperbola.ev (_root_.OMA.FanHyperbola.cf M U0 U1 W0 W1)
        (x 0) (x 1) = 0) :
    ∃ e : ℝ² ≃ᵃⁱ[ℝ] ℝ², ∃ κ : ℝ, κ ≠ 0 ∧
      ∀ x ∈ S, (e x) 0 * (e x) 1 = κ := by
  obtain ⟨ρ, hρ, w, hε, hδ⟩ := rotation_coefficients (U1 - W1) (W0 - U0) nd
  have algebra (x : ℝ²) :
      _root_.OMA.FanHyperbola.ev (_root_.OMA.FanHyperbola.cf M U0 U1 W0 W1)
          (x 0) (x 1) =
        32 * ρ * ((normalMap M w x) 0 * (normalMap M w x) 1) +
          (U0 * W1 - U1 * W0) := by
    rw [centered_cf, normalMap_zero, normalMap_one, ← hε, ← hδ]
    ring
  have hρ32 : 32 * ρ ≠ 0 := mul_ne_zero (by norm_num) hρ.ne'
  have constant_ne : U0 * W1 - U1 * W0 ≠ 0 := by
    intro hconstant
    have zero : ∀ x ∈ S, (normalMap M w x) 0 * (normalMap M w x) 1 = 0 := by
      intro x hx
      have h := onS x hx
      rw [algebra, hconstant, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hρ32
    have bound := zero_product_card_le_four X S M w gp hSX zero
    omega
  refine ⟨normalMap M w, -(U0 * W1 - U1 * W0) / (32 * ρ),
    div_ne_zero (neg_ne_zero.mpr constant_ne) hρ32, ?_⟩
  intro x hx
  have h := onS x hx
  rw [algebra] at h
  apply (eq_div_iff hρ32).mpr
  nlinarith only [h]

/-- A supported fan four-set and all its actual external apexes lie on one
nonzero normalized rectangular hyperbola under one affine isometry. -/
theorem normalize_fan_support (X Q : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hQ : Q ∈ X.powersetCard 4)
    (supported : ∃ a ∈ X, a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q) :
    ∃ e : ℝ² ≃ᵃⁱ[ℝ] ℝ², ∃ κ : ℝ, κ ≠ 0 ∧
      ∀ x : ℝ², x ∈ Q ∨
        (x ∈ X ∧ x ∉ Q ∧ _root_.OMA.FanHyperbola.cycP x Q) →
        (e x) 0 * (e x) 1 = κ := by
  obtain ⟨b₁, b₂, hb₁, hb₂, nd⟩ := _root_.OMA.FanHyperbola.label gp hQ supported
  obtain ⟨a, ha, haQ, fan⟩ := supported
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  let M : ℝ² := ∑ z ∈ Q, z
  let S := Q ∪ X.filter (fun x => x ∉ Q ∧ _root_.OMA.FanHyperbola.cycP x Q)
  have hSX : S ⊆ X := by
    intro x hx
    rcases mem_union.mp hx with hxQ | hxA
    · exact QX hxQ
    · exact (mem_filter.mp hxA).1
  have insert_sub : insert a Q ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxQ
    · exact mem_union_right _ (mem_filter.mpr ⟨ha, haQ, fan⟩)
    · exact mem_union_left _ hxQ
  have hS : 5 ≤ S.card := by
    have h := card_le_card insert_sub
    simpa only [card_insert_of_notMem haQ, Q4] using h
  have onS : ∀ x ∈ S,
      _root_.OMA.FanHyperbola.ev
        (_root_.OMA.FanHyperbola.cf M
          (_root_.OMA.FanHyperbola.sqx M b₁) (_root_.OMA.FanHyperbola.sqy M b₁)
          (_root_.OMA.FanHyperbola.sqx M b₂) (_root_.OMA.FanHyperbola.sqy M b₂))
        (x 0) (x 1) = 0 := by
    intro x hx
    rw [_root_.OMA.FanHyperbola.ev_cf, ← _root_.OMA.FanHyperbola.colz_eq]
    rcases mem_union.mp hx with hxQ | hxA
    · exact (_root_.OMA.FanHyperbola.on_hyp gp hQ ha haQ fan).2 x hxQ b₁ hb₁ b₂ hb₂
    · obtain ⟨hxX, hxQ, hxFan⟩ := mem_filter.mp hxA
      exact (_root_.OMA.FanHyperbola.on_hyp gp hQ hxX hxQ hxFan).1 b₁ hb₁ b₂ hb₂
  obtain ⟨e, κ, hκ, he⟩ := normalize_cf X S M
    (_root_.OMA.FanHyperbola.sqx M b₁) (_root_.OMA.FanHyperbola.sqy M b₁)
    (_root_.OMA.FanHyperbola.sqx M b₂) (_root_.OMA.FanHyperbola.sqy M b₂)
    gp hSX hS nd onS
  refine ⟨e, κ, hκ, ?_⟩
  intro x hx
  apply he x
  rcases hx with hxQ | hxA
  · exact mem_union_left _ hxQ
  · exact mem_union_right _ (mem_filter.mpr hxA)

/-- The whole configuration is normalized only when the same actual fan
supports every point outside its four vertices. -/
theorem normalize_of_fan_cover (X Q : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hQ : Q ∈ X.powersetCard 4)
    (supported : ∃ a ∈ X, a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)
    (cover : ∀ x ∈ X, x ∈ Q ∨ _root_.OMA.FanHyperbola.cycP x Q) :
    ∃ e : ℝ² ≃ᵃⁱ[ℝ] ℝ², ∃ κ : ℝ, κ ≠ 0 ∧
      ∀ x ∈ X, (e x) 0 * (e x) 1 = κ := by
  obtain ⟨e, κ, hκ, he⟩ := normalize_fan_support X Q gp hQ supported
  refine ⟨e, κ, hκ, ?_⟩
  intro x hx
  apply he x
  by_cases hxQ : x ∈ Q
  · exact Or.inl hxQ
  · exact Or.inr ⟨hx, hxQ, (cover x hx).resolve_left hxQ⟩

end W08ConicNormalization

namespace W08ConicNormalizationGuards

/-- The conic hypothesis is independently expanded in centered coordinates. -/
theorem normalization_explicit (X S : Finset ℝ²) (M : ℝ²) (U0 U1 W0 W1 : ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hSX : S ⊆ X) (hS : 5 ≤ S.card)
    (nd : (U1 - W1) ^ 2 + (W0 - U0) ^ 2 ≠ 0)
    (onS : ∀ x ∈ S,
      16 * ((U1 - W1) * ((x 0 - M 0 / 4) ^ 2 - (x 1 - M 1 / 4) ^ 2) +
        2 * (W0 - U0) * (x 0 - M 0 / 4) * (x 1 - M 1 / 4)) +
        (U0 * W1 - U1 * W0) = 0) :
    ∃ e : ℝ² ≃ᵃⁱ[ℝ] ℝ², ∃ κ : ℝ, κ ≠ 0 ∧
      ∀ x ∈ S, (e x) 0 * (e x) 1 = κ := by
  apply _root_.W08ConicNormalization.normalize_cf X S M U0 U1 W0 W1 gp hSX hS nd
  intro x hx
  rw [_root_.W08ConicNormalization.centered_cf]
  exact onS x hx

/-- The support condition uses the original four-circle fan predicate in full. -/
theorem fan_support_explicit (X Q : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hQX : Q ⊆ X) (hQ4 : Q.card = 4)
    (supported : ∃ a ∈ X, a ∉ Q ∧
      ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r) :
    ∃ e : ℝ² ≃ᵃⁱ[ℝ] ℝ², ∃ κ : ℝ, κ ≠ 0 ∧
      ∀ x : ℝ², x ∈ Q ∨ (x ∈ X ∧ x ∉ Q ∧
        ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
          _root_.Erdos827.OnCircleOfRadius {x, b₁, b₂} r ∧
          _root_.Erdos827.OnCircleOfRadius {x, b₂, b₃} r ∧
          _root_.Erdos827.OnCircleOfRadius {x, b₃, b₄} r ∧
          _root_.Erdos827.OnCircleOfRadius {x, b₄, b₁} r) →
        (e x) 0 * (e x) 1 = κ := by
  exact _root_.W08ConicNormalization.normalize_fan_support X Q gp
    (mem_powersetCard.mpr ⟨hQX, hQ4⟩) supported

/-- Normalizing every point requires the independently stated full fan cover. -/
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
      ∀ x ∈ X, (e x) 0 * (e x) 1 = κ := by
  exact _root_.W08ConicNormalization.normalize_of_fan_cover X Q gp
    (mem_powersetCard.mpr ⟨hQX, hQ4⟩) supported cover

end W08ConicNormalizationGuards

#print axioms _root_.OMA.FanHyperbola.on_hyp
#print axioms _root_.OMA.FanHyperbola.label
#print axioms _root_.W08ConicNormalization.centered_cf
#print axioms _root_.W08ConicNormalization.normalize_cf
#print axioms _root_.W08ConicNormalization.normalize_fan_support
#print axioms _root_.W08ConicNormalization.normalize_of_fan_cover
#print axioms _root_.W08ConicNormalizationGuards.normalization_explicit
#print axioms _root_.W08ConicNormalizationGuards.fan_support_explicit
#print axioms _root_.W08ConicNormalizationGuards.fan_cover_explicit
