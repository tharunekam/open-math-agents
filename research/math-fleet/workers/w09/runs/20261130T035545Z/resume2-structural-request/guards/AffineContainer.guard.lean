/-!
Explicit selected theorem types for AffineContainer.
All source-defined types and source theorem references are root-qualified.
This fragment has not been compiled; immutable guard binding is pending.
-/

namespace OMA.Research.Structural.AffineContainer.Guards

universe u v w

theorem conjugation_translation_apply {V : Type u} [AddGroup V] (g : Equiv.Perm V) (a b : V)
    (h : g * _root_.TranslationNormalizerAffine.translation a * g⁻¹ = _root_.TranslationNormalizerAffine.translation b) (x : V) :
    g (a + x) = b + g x :=
  _root_.TranslationNormalizerAffine.conjugation_translation_apply (V := V) g a b h x

theorem normalizes_of_intertwines {V : Type u} [AddGroup V] (g : Equiv.Perm V)
    (h : ∀ a : V, ∃ b : V, ∀ x : V, g (a + x) = b + g x) :
    _root_.TranslationNormalizerAffine.NormalizesTranslations g :=
  _root_.TranslationNormalizerAffine.normalizes_of_intertwines (V := V) g h

theorem additivePart_apply {V : Type u} [AddGroup V] (g : Equiv.Perm V) (hg : _root_.TranslationNormalizerAffine.NormalizesTranslations g)
    (x : V) : _root_.TranslationNormalizerAffine.additivePart g hg x = g x - g 0 :=
  _root_.TranslationNormalizerAffine.additivePart_apply (V := V) g hg x

theorem affine_formula_right {V : Type u} [AddGroup V] (g : Equiv.Perm V) (hg : _root_.TranslationNormalizerAffine.NormalizesTranslations g)
    (x : V) : g x = _root_.TranslationNormalizerAffine.additivePart g hg x + g 0 :=
  _root_.TranslationNormalizerAffine.affine_formula_right (V := V) g hg x

theorem additivePart_intertwines {V : Type u} [AddGroup V] (g : Equiv.Perm V) (hg : _root_.TranslationNormalizerAffine.NormalizesTranslations g)
    (a x : V) : g (a + x) = _root_.TranslationNormalizerAffine.additivePart g hg a + g x :=
  _root_.TranslationNormalizerAffine.additivePart_intertwines (V := V) g hg a x

theorem normalizes_one {V : Type u} [AddGroup V] : _root_.TranslationNormalizerAffine.NormalizesTranslations (1 : Equiv.Perm V) :=
  _root_.TranslationNormalizerAffine.normalizes_one (V := V)

theorem normalizes_mul {V : Type u} [AddGroup V] (g h : Equiv.Perm V)
    (hg : _root_.TranslationNormalizerAffine.NormalizesTranslations g) (hh : _root_.TranslationNormalizerAffine.NormalizesTranslations h) :
    _root_.TranslationNormalizerAffine.NormalizesTranslations (g * h) :=
  _root_.TranslationNormalizerAffine.normalizes_mul (V := V) g h hg hh

theorem normalizes_inv {V : Type u} [AddGroup V] (g : Equiv.Perm V) (hg : _root_.TranslationNormalizerAffine.NormalizesTranslations g) :
    _root_.TranslationNormalizerAffine.NormalizesTranslations g⁻¹ :=
  _root_.TranslationNormalizerAffine.normalizes_inv (V := V) g hg

theorem zmod_smul_eq_nsmul {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (c : ZMod p) (x : V) : c • x = c.val • x :=
  _root_.TranslationNormalizerAffine.zmod_smul_eq_nsmul (p := p) (V := V) c x

theorem linearPart_apply {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (g : Equiv.Perm V) (hg : _root_.TranslationNormalizerAffine.NormalizesTranslations g)
    (x : V) : _root_.TranslationNormalizerAffine.linearPart (p := p) g hg x = g x - g 0 :=
  _root_.TranslationNormalizerAffine.linearPart_apply (p := p) (V := V) g hg x

theorem affine_formula {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (g : Equiv.Perm V) (hg : _root_.TranslationNormalizerAffine.NormalizesTranslations g)
    (x : V) : g x = g 0 + _root_.TranslationNormalizerAffine.linearPart (p := p) g hg x :=
  _root_.TranslationNormalizerAffine.affine_formula (p := p) (V := V) g hg x

theorem existsUnique_linearPart {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (g : Equiv.Perm V) (hg : _root_.TranslationNormalizerAffine.NormalizesTranslations g) :
    ∃! L : V ≃ₗ[ZMod p] V, ∀ x : V, g x = g 0 + L x :=
  _root_.TranslationNormalizerAffine.existsUnique_linearPart (p := p) (V := V) g hg

theorem affine_parameters_injective {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] :
    Function.Injective
      (fun g : _root_.TranslationNormalizerAffine.normalizers (V := V) => (g.1 0, _root_.TranslationNormalizerAffine.linearPartHom (p := p) g)) :=
  _root_.TranslationNormalizerAffine.affine_parameters_injective (p := p) (V := V)

theorem inCoordinates_apply {V : Type u} {α : Type v} (e : V ≃ α) (g : Equiv.Perm α) (x : V) :
    _root_.TranslationNormalizerAffine.inCoordinates e g x = e.symm (g (e x)) :=
  _root_.TranslationNormalizerAffine.inCoordinates_apply (V := V) (α := α) e g x

theorem inCoordinates_intertwines {V : Type u} {α : Type v} (e : V ≃ α) (g : Equiv.Perm α) (x : V) :
    e (_root_.TranslationNormalizerAffine.inCoordinates e g x) = g (e x) :=
  _root_.TranslationNormalizerAffine.inCoordinates_intertwines (V := V) (α := α) e g x

theorem inCoordinates_injective {V : Type u} {α : Type v} (e : V ≃ α) : Function.Injective (_root_.TranslationNormalizerAffine.inCoordinates e) :=
  _root_.TranslationNormalizerAffine.inCoordinates_injective (V := V) (α := α) e

theorem orbit_bijective {α : Type u}
    (D : Subgroup (Equiv.Perm α)) (N : Subgroup D)
    (hcomm : ∀ a b : N, a * b = b * a) (x₀ : α)
    (htrans : ∀ y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x₀ = y) :
    Function.Bijective (fun a : N => ((a : D) : Equiv.Perm α) x₀) :=
  _root_.TranslationNormalizerAffine.orbit_bijective (α := α) D N hcomm x₀ htrans

theorem regularCoordinates_apply {α : Type u}
    (D : Subgroup (Equiv.Perm α)) (N : Subgroup D)
    (hcomm : ∀ a b : N, a * b = b * a) (x₀ : α)
    (htrans : ∀ y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x₀ = y) (a : Additive N) :
    _root_.TranslationNormalizerAffine.regularCoordinates D N hcomm x₀ htrans a =
      (((Additive.toMul a : N) : D) : Equiv.Perm α) x₀ :=
  _root_.TranslationNormalizerAffine.regularCoordinates_apply (α := α) D N hcomm x₀ htrans a

theorem regularCoordinates_add {α : Type u}
    (D : Subgroup (Equiv.Perm α)) (N : Subgroup D)
    (hcomm : ∀ a b : N, a * b = b * a) (x₀ : α)
    (htrans : ∀ y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x₀ = y) (a b : Additive N) :
    _root_.TranslationNormalizerAffine.regularCoordinates D N hcomm x₀ htrans (a + b) =
      (((Additive.toMul a : N) : D) : Equiv.Perm α)
        (_root_.TranslationNormalizerAffine.regularCoordinates D N hcomm x₀ htrans b) :=
  _root_.TranslationNormalizerAffine.regularCoordinates_add (α := α) D N hcomm x₀ htrans a b

theorem regularCoordinates_normalizes {α : Type u}
    (D : Subgroup (Equiv.Perm α)) (N : Subgroup D)
    (hcomm : ∀ a b : N, a * b = b * a) (x₀ : α)
    (htrans : ∀ y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x₀ = y) (hN : N.Normal) (g : D) :
    _root_.TranslationNormalizerAffine.NormalizesTranslations
      (_root_.TranslationNormalizerAffine.inCoordinates (_root_.TranslationNormalizerAffine.regularCoordinates D N hcomm x₀ htrans) (g : Equiv.Perm α)) :=
  _root_.TranslationNormalizerAffine.regularCoordinates_normalizes (α := α) D N hcomm x₀ htrans hN g

theorem regularNormalizerHom_injective {α : Type u}
    (D : Subgroup (Equiv.Perm α)) (N : Subgroup D)
    (hcomm : ∀ a b : N, a * b = b * a) (x₀ : α)
    (htrans : ∀ y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x₀ = y) (hN : N.Normal) :
    Function.Injective (_root_.TranslationNormalizerAffine.regularNormalizerHom D N hcomm x₀ htrans hN) :=
  _root_.TranslationNormalizerAffine.regularNormalizerHom_injective (α := α) D N hcomm x₀ htrans hN

theorem exists_soluble_affine_coordinates {α : Type u}
    (D : Subgroup (Equiv.Perm α)) (N : Subgroup D) [Group.IsSolvable D]
    (hN : N.Normal) (hcomm : ∀ a b : N, a * b = b * a)
    (p : ℕ) [Fact p.Prime] (hpow : ∀ a : N, a ^ p = 1)
    (x₀ : α)
    (htrans : ∀ y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x₀ = y) :
    letI : CommGroup N := _root_.TranslationNormalizerAffine.commGroupOfCommuting D N hcomm
    letI : Module (ZMod p) (Additive N) :=
      _root_.TranslationNormalizerAffine.primeTorsionModule p (fun a : Additive N => hpow (Additive.toMul a))
    ∃ (e : Additive N ≃ α) (L : D →* (Additive N ≃ₗ[ZMod p] Additive N)),
      e 0 = x₀ ∧
      Function.Injective (fun g : D => (e.symm ((g : Equiv.Perm α) x₀), L g)) ∧
      Group.IsSolvable L.range ∧
      ∀ (g : D) (x : Additive N),
        e.symm ((g : Equiv.Perm α) (e x)) =
          e.symm ((g : Equiv.Perm α) x₀) + L g x :=
  _root_.TranslationNormalizerAffine.exists_soluble_affine_coordinates (α := α) D N hN hcomm p hpow x₀ htrans

theorem mem_affineSubgroup_normalizer {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (H : Subgroup (V ≃ₗ[ZMod p] V))
    (g : Equiv.Perm V) :
    g ∈ _root_.AffineContainer.affineSubgroup H ↔
      ∃ hg : _root_.TranslationNormalizerAffine.NormalizesTranslations g, _root_.TranslationNormalizerAffine.linearPart (p := p) g hg ∈ H :=
  _root_.AffineContainer.mem_affineSubgroup_normalizer (p := p) (V := V) H g

theorem mem_affineSubgroup_iff {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (H : Subgroup (V ≃ₗ[ZMod p] V))
    (g : Equiv.Perm V) :
    g ∈ _root_.AffineContainer.affineSubgroup H ↔
      ∃ (b : V) (L : V ≃ₗ[ZMod p] V), L ∈ H ∧ ∀ x : V, g x = b + L x :=
  _root_.AffineContainer.mem_affineSubgroup_iff (p := p) (V := V) H g

theorem translation_mem {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (H : Subgroup (V ≃ₗ[ZMod p] V)) (b : V) :
    _root_.TranslationNormalizerAffine.translation b ∈ _root_.AffineContainer.affineSubgroup H :=
  _root_.AffineContainer.translation_mem (p := p) (V := V) H b

theorem affineSubgroup_transitive {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    ∀ x y : V, ∃ g : _root_.AffineContainer.affineSubgroup H, (g : Equiv.Perm V) x = y :=
  _root_.AffineContainer.affineSubgroup_transitive (p := p) (V := V) H

theorem linearProjection_kernel_comm {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    ∀ a b : (_root_.AffineContainer.linearProjection H).ker, a * b = b * a :=
  _root_.AffineContainer.linearProjection_kernel_comm (p := p) (V := V) H

theorem linearPreimage_isSolvable {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (H : Subgroup (V ≃ₗ[ZMod p] V))
    [Group.IsSolvable H] : Group.IsSolvable (_root_.AffineContainer.linearPreimage H) :=
  _root_.AffineContainer.linearPreimage_isSolvable (p := p) (V := V) H

theorem toAffine_surjective {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Function.Surjective (_root_.AffineContainer.toAffine H) :=
  _root_.AffineContainer.toAffine_surjective (p := p) (V := V) H

theorem affineSubgroup_isSolvable {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] (H : Subgroup (V ≃ₗ[ZMod p] V))
    [Group.IsSolvable H] : Group.IsSolvable (_root_.AffineContainer.affineSubgroup H) :=
  _root_.AffineContainer.affineSubgroup_isSolvable (p := p) (V := V) H

theorem card_soluble_affine_family_le {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card (Set.range (fun H : {H : Subgroup (V ≃ₗ[ZMod p] V) // Group.IsSolvable H} =>
      _root_.AffineContainer.affineSubgroup H.1)) ≤ Nat.card (Subgroup (V ≃ₗ[ZMod p] V)) :=
  _root_.AffineContainer.card_soluble_affine_family_le (p := p) (V := V)

end OMA.Research.Structural.AffineContainer.Guards
