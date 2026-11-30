import Mathlib

/-! Standalone affine-container candidate; source review and pinned-runtime compilation pending. -/

/-!
Translations and affine coordinates for a regular normal abelian subgroup.

This is an independently developed research helper, not an OMA target proof.
The source has not been elaborated or kernel-checked in this workspace.
The regular-orbit argument follows the pinned same-repository H3 proof;
exact provenance is recorded in DEVELOPMENT.md and MANIFEST.json.
-/

namespace TranslationNormalizerAffine

section Additive

variable {V : Type*} [AddGroup V]

/-- Left translation, also for a noncommutative additive group. -/
def translation (a : V) : Equiv.Perm V where
  toFun x := a + x
  invFun x := -a + x
  left_inv x := by simp [← add_assoc]
  right_inv x := by simp [← add_assoc]

/-- Each conjugate of a left translation is a left translation. -/
def NormalizesTranslations (g : Equiv.Perm V) : Prop :=
  ∀ a : V, ∃ b : V, g * translation a * g⁻¹ = translation b

theorem conjugation_translation_apply (g : Equiv.Perm V) (a b : V)
    (h : g * translation a * g⁻¹ = translation b) (x : V) :
    g (a + x) = b + g x := by
  have hx := congrArg (fun f : Equiv.Perm V => f (g x)) h
  change g (a + g.symm (g x)) = b + g x at hx
  simpa only [g.symm_apply_apply] using hx

theorem normalizes_of_intertwines (g : Equiv.Perm V)
    (h : ∀ a : V, ∃ b : V, ∀ x : V, g (a + x) = b + g x) :
    NormalizesTranslations g := by
  intro a
  obtain ⟨b, hb⟩ := h a
  refine ⟨b, ?_⟩
  ext x
  change g (a + g.symm x) = b + x
  rw [hb, g.apply_symm_apply]

/-- Removing the image of zero gives an additive automorphism. -/
def additivePart (g : Equiv.Perm V) (hg : NormalizesTranslations g) : V ≃+ V where
  toFun x := g x - g 0
  invFun y := g.symm (y + g 0)
  left_inv x := by
    change g.symm ((g x - g 0) + g 0) = x
    simpa using g.symm_apply_apply x
  right_inv y := by
    change g (g.symm (y + g 0)) - g 0 = y
    rw [g.apply_symm_apply]
    simp
  map_add' x y := by
    obtain ⟨b, hb⟩ := hg x
    have hxy := conjugation_translation_apply g x b hb y
    have hx0 := conjugation_translation_apply g x b hb 0
    simp only [add_zero] at hx0
    change g (x + y) - g 0 = (g x - g 0) + (g y - g 0)
    rw [hxy, hx0]
    simp [sub_eq_add_neg, add_assoc]

theorem additivePart_apply (g : Equiv.Perm V) (hg : NormalizesTranslations g)
    (x : V) : additivePart g hg x = g x - g 0 := rfl

theorem affine_formula_right (g : Equiv.Perm V) (hg : NormalizesTranslations g)
    (x : V) : g x = additivePart g hg x + g 0 := by
  change g x = (g x - g 0) + g 0
  simp

theorem additivePart_intertwines (g : Equiv.Perm V) (hg : NormalizesTranslations g)
    (a x : V) : g (a + x) = additivePart g hg a + g x := by
  calc
    g (a + x) = additivePart g hg (a + x) + g 0 := affine_formula_right g hg _
    _ = (additivePart g hg a + additivePart g hg x) + g 0 := by rw [map_add]
    _ = additivePart g hg a + (additivePart g hg x + g 0) := add_assoc _ _ _
    _ = additivePart g hg a + g x := by rw [← affine_formula_right g hg x]

theorem normalizes_one : NormalizesTranslations (1 : Equiv.Perm V) := by
  intro a
  exact ⟨a, by group⟩

theorem normalizes_mul (g h : Equiv.Perm V)
    (hg : NormalizesTranslations g) (hh : NormalizesTranslations h) :
    NormalizesTranslations (g * h) := by
  intro a
  obtain ⟨b, hb⟩ := hh a
  obtain ⟨c, hc⟩ := hg b
  refine ⟨c, ?_⟩
  calc
    (g * h) * translation a * (g * h)⁻¹ =
        g * (h * translation a * h⁻¹) * g⁻¹ := by group
    _ = g * translation b * g⁻¹ := by rw [hb]
    _ = translation c := hc

theorem normalizes_inv (g : Equiv.Perm V) (hg : NormalizesTranslations g) :
    NormalizesTranslations g⁻¹ := by
  apply normalizes_of_intertwines
  intro a
  refine ⟨(additivePart g hg).symm a, ?_⟩
  intro x
  apply g.injective
  change g (g.symm (a + x)) = g ((additivePart g hg).symm a + g.symm x)
  rw [g.apply_symm_apply, additivePart_intertwines,
    (additivePart g hg).apply_symm_apply, g.apply_symm_apply]

/-- The translation normalizers, defined by their explicit conjugation condition. -/
def normalizers : Subgroup (Equiv.Perm V) where
  carrier := {g | NormalizesTranslations g}
  one_mem' := normalizes_one
  mul_mem' := fun hg hh => normalizes_mul _ _ hg hh
  inv_mem' := fun hg => normalizes_inv _ hg

end Additive

section PrimeTorsion

variable {V : Type*} [AddCommGroup V]

/-- The explicit prime-field module structure on an abelian group of exponent p. -/
def primeTorsionModule (p : ℕ) [Fact p.Prime] (hV : ∀ x : V, p • x = 0) :
    Module (ZMod p) V where
  smul c x := c.val • x
  one_smul x := by
    have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    change (1 : ZMod p).val • x = x
    rw [h1, one_nsmul]
  mul_smul c₁ c₂ x := by
    change (c₁ * c₂).val • x = c₁.val • (c₂.val • x)
    rw [ZMod.val_mul, ← mul_nsmul, mul_comm c₂.val c₁.val]
    have hmod : c₁.val * c₂.val =
        p * (c₁.val * c₂.val / p) + (c₁.val * c₂.val % p) :=
      (Nat.div_add_mod _ _).symm
    conv_rhs => rw [hmod, add_nsmul, mul_comm p, mul_nsmul, hV, zero_add]
  smul_zero c := smul_zero c.val
  smul_add c x y := smul_add c.val x y
  add_smul c₁ c₂ x := by
    change (c₁ + c₂).val • x = c₁.val • x + c₂.val • x
    rw [ZMod.val_add, ← add_nsmul]
    have hmod : c₁.val + c₂.val =
        p * ((c₁.val + c₂.val) / p) + ((c₁.val + c₂.val) % p) :=
      (Nat.div_add_mod _ _).symm
    conv_rhs => rw [hmod, add_nsmul, mul_comm p, mul_nsmul, hV, zero_add]
  zero_smul x := by
    change (0 : ZMod p).val • x = 0
    rw [ZMod.val_zero, zero_nsmul]

end PrimeTorsion

section PrimeField

variable {p : ℕ} [Fact p.Prime]
variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- Prime-field scalars act by the corresponding natural repeated addition. -/
theorem zmod_smul_eq_nsmul (c : ZMod p) (x : V) : c • x = c.val • x := by
  have hn : ∀ n : ℕ, (n : ZMod p) • x = n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      change ((n + 1 : ℕ) : ZMod p) • x = (n + 1) • x
      rw [Nat.cast_add, Nat.cast_one, add_smul, add_nsmul, one_smul, one_nsmul, ih]
  have hc : (c.val : ZMod p) = c := by simp
  calc
    c • x = (c.val : ZMod p) • x := by rw [hc]
    _ = c.val • x := hn c.val

/-- Every additive automorphism of a prime-field module is linear. -/
def linearEquivOfAddEquiv (f : V ≃+ V) : V ≃ₗ[ZMod p] V where
  toFun := f
  invFun := f.symm
  left_inv := f.symm_apply_apply
  right_inv := f.apply_symm_apply
  map_add' := f.map_add
  map_smul' c x := by
    change f (c • x) = c • f x
    rw [zmod_smul_eq_nsmul, zmod_smul_eq_nsmul]
    exact f.map_nsmul c.val x

def linearPart (g : Equiv.Perm V) (hg : NormalizesTranslations g) :
    V ≃ₗ[ZMod p] V :=
  linearEquivOfAddEquiv (additivePart g hg)

theorem linearPart_apply (g : Equiv.Perm V) (hg : NormalizesTranslations g)
    (x : V) : linearPart (p := p) g hg x = g x - g 0 := rfl

theorem affine_formula (g : Equiv.Perm V) (hg : NormalizesTranslations g)
    (x : V) : g x = g 0 + linearPart (p := p) g hg x := by
  change g x = g 0 + (g x - g 0)
  abel

theorem existsUnique_linearPart (g : Equiv.Perm V) (hg : NormalizesTranslations g) :
    ∃! L : V ≃ₗ[ZMod p] V, ∀ x : V, g x = g 0 + L x := by
  refine ⟨linearPart (p := p) g hg, affine_formula g hg, ?_⟩
  intro L hL
  ext x
  exact add_left_cancel ((hL x).symm.trans (affine_formula g hg x))

/-- Taking the linear part respects composition. -/
def linearPartHom : normalizers (V := V) →* (V ≃ₗ[ZMod p] V) where
  toFun g := linearPart g.1 g.2
  map_one' := by
    ext x
    change x - (0 : V) = x
    simp
  map_mul' g h := by
    ext x
    change g.1 (h.1 x) - g.1 (h.1 0) =
      linearPart (p := p) g.1 g.2 (h.1 x - h.1 0)
    rw [map_sub]
    change g.1 (h.1 x) - g.1 (h.1 0) =
      (g.1 (h.1 x) - g.1 0) - (g.1 (h.1 0) - g.1 0)
    abel

/-- The translation vector together with the linear part determines the permutation. -/
theorem affine_parameters_injective :
    Function.Injective
      (fun g : normalizers (V := V) => (g.1 0, linearPartHom (p := p) g)) := by
  intro g h heq
  have hb : g.1 0 = h.1 0 := congrArg Prod.fst heq
  have hL : linearPart (p := p) g.1 g.2 = linearPart (p := p) h.1 h.2 :=
    congrArg Prod.snd heq
  apply Subtype.ext
  ext x
  rw [affine_formula g.1 g.2 x, affine_formula h.1 h.2 x, hb, hL]

end PrimeField

section Coordinates

variable {V α : Type*}

/-- Transport a permutation to the coordinates specified by an equivalence. -/
def inCoordinates (e : V ≃ α) (g : Equiv.Perm α) : Equiv.Perm V :=
  (e.trans g).trans e.symm

theorem inCoordinates_apply (e : V ≃ α) (g : Equiv.Perm α) (x : V) :
    inCoordinates e g x = e.symm (g (e x)) := rfl

theorem inCoordinates_intertwines (e : V ≃ α) (g : Equiv.Perm α) (x : V) :
    e (inCoordinates e g x) = g (e x) := e.apply_symm_apply _

def inCoordinatesHom (e : V ≃ α) : Equiv.Perm α →* Equiv.Perm V where
  toFun := inCoordinates e
  map_one' := by
    ext x
    exact e.symm_apply_apply x
  map_mul' g h := by
    ext x
    change e.symm (g (h (e x))) = e.symm (g (e (e.symm (h (e x)))))
    rw [e.apply_symm_apply]

theorem inCoordinates_injective (e : V ≃ α) : Function.Injective (inCoordinates e) := by
  intro g h heq
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx := congrArg (fun f : Equiv.Perm V => e (f x)) heq
  simpa only [inCoordinates_intertwines] using hx

end Coordinates

section RegularNormal

variable {α : Type*} (D : Subgroup (Equiv.Perm α)) (N : Subgroup D)
variable (hcomm : ∀ a b : N, a * b = b * a)
variable (x₀ : α)
variable (htrans : ∀ y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x₀ = y)

/-- A transitive abelian permutation subgroup acts regularly. -/
theorem orbit_bijective :
    Function.Bijective (fun a : N => ((a : D) : Equiv.Perm α) x₀) := by
  refine ⟨?_, htrans⟩
  intro a b heq
  let c : N := b⁻¹ * a
  have hc₀ : ((c : D) : Equiv.Perm α) x₀ = x₀ := by
    change ((b⁻¹ : D) : Equiv.Perm α) (((a : D) : Equiv.Perm α) x₀) = x₀
    rw [heq]
    change (((b⁻¹ * b : N) : D) : Equiv.Perm α) x₀ = x₀
    simp
  have hc : c = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    ext y
    obtain ⟨k, hk⟩ := htrans y
    rw [← hk]
    change (((c * k : N) : D) : Equiv.Perm α) x₀ =
      ((k : D) : Equiv.Perm α) x₀
    rw [hcomm c k]
    change ((k : D) : Equiv.Perm α) (((c : D) : Equiv.Perm α) x₀) =
      ((k : D) : Equiv.Perm α) x₀
    rw [hc₀]
  exact (eq_of_inv_mul_eq_one hc).symm

/-- Coordinates supplied by the orbit map of the regular abelian subgroup. -/
noncomputable def regularCoordinates : Additive N ≃ α :=
  Additive.toMul.trans
    (Equiv.ofBijective _ (orbit_bijective D N hcomm x₀ htrans))

theorem regularCoordinates_apply (a : Additive N) :
    regularCoordinates D N hcomm x₀ htrans a =
      (((Additive.toMul a : N) : D) : Equiv.Perm α) x₀ := rfl

theorem regularCoordinates_add (a b : Additive N) :
    regularCoordinates D N hcomm x₀ htrans (a + b) =
      (((Additive.toMul a : N) : D) : Equiv.Perm α)
        (regularCoordinates D N hcomm x₀ htrans b) := rfl

/-- Normality makes the transported action normalize the translation group. -/
theorem regularCoordinates_normalizes (hN : N.Normal) (g : D) :
    NormalizesTranslations
      (inCoordinates (regularCoordinates D N hcomm x₀ htrans) (g : Equiv.Perm α)) := by
  let e : Additive N ≃ α := regularCoordinates D N hcomm x₀ htrans
  apply normalizes_of_intertwines
  intro a
  let b : Additive N := Additive.ofMul
    ⟨g * (Additive.toMul a).1 * g⁻¹,
      hN.conj_mem (Additive.toMul a).1 (Additive.toMul a).2 g⟩
  refine ⟨b, ?_⟩
  intro x
  apply e.injective
  have hmul : g * (Additive.toMul a).1 = (Additive.toMul b).1 * g := by
    change g * (Additive.toMul a).1 =
      (g * (Additive.toMul a).1 * g⁻¹) * g
    group
  have hact := congrArg (fun d : D => (d : Equiv.Perm α) (e x)) hmul
  change (g : Equiv.Perm α)
      ((((Additive.toMul a : N) : D) : Equiv.Perm α) (e x)) =
    (((Additive.toMul b : N) : D) : Equiv.Perm α)
      ((g : Equiv.Perm α) (e x)) at hact
  calc
    e (inCoordinates e (g : Equiv.Perm α) (a + x)) =
        (g : Equiv.Perm α) (e (a + x)) := inCoordinates_intertwines _ _ _
    _ = (g : Equiv.Perm α)
        ((((Additive.toMul a : N) : D) : Equiv.Perm α) (e x)) := rfl
    _ = (((Additive.toMul b : N) : D) : Equiv.Perm α)
        ((g : Equiv.Perm α) (e x)) := hact
    _ = (((Additive.toMul b : N) : D) : Equiv.Perm α)
        (e (inCoordinates e (g : Equiv.Perm α) x)) := by
          rw [inCoordinates_intertwines]
    _ = e (b + inCoordinates e (g : Equiv.Perm α) x) := rfl

/-- The coordinate embedding lands in the subgroup of translation normalizers. -/
noncomputable def regularNormalizerHom (hN : N.Normal) :
    D →* normalizers (V := Additive N) where
  toFun g :=
    ⟨inCoordinates (regularCoordinates D N hcomm x₀ htrans) (g : Equiv.Perm α),
      regularCoordinates_normalizes D N hcomm x₀ htrans hN g⟩
  map_one' := by
    apply Subtype.ext
    exact (inCoordinatesHom (regularCoordinates D N hcomm x₀ htrans)).map_one
  map_mul' g h := by
    apply Subtype.ext
    exact (inCoordinatesHom (regularCoordinates D N hcomm x₀ htrans)).map_mul
      (g : Equiv.Perm α) (h : Equiv.Perm α)

theorem regularNormalizerHom_injective (hN : N.Normal) :
    Function.Injective (regularNormalizerHom D N hcomm x₀ htrans hN) := by
  intro g h heq
  apply Subtype.ext
  apply inCoordinates_injective (regularCoordinates D N hcomm x₀ htrans)
  exact congrArg Subtype.val heq

end RegularNormal


section AffineRepresentation

variable {α : Type*} (D : Subgroup (Equiv.Perm α)) (N : Subgroup D)

/-- Add commutativity without replacing any underlying subgroup group operation. -/
def commGroupOfCommuting (hcomm : ∀ a b : N, a * b = b * a) : CommGroup N :=
  { (inferInstance : Group N) with mul_comm := hcomm }

/--
A regular normal elementary abelian subgroup supplies explicit affine coordinates.
The linear image is soluble when the original permutation group is soluble.
All module and coordinate structures are constructed from the stated inputs.
-/
theorem exists_soluble_affine_coordinates [Group.IsSolvable D]
    (hN : N.Normal) (hcomm : ∀ a b : N, a * b = b * a)
    (p : ℕ) [Fact p.Prime] (hpow : ∀ a : N, a ^ p = 1)
    (x₀ : α)
    (htrans : ∀ y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x₀ = y) :
    letI : CommGroup N := commGroupOfCommuting D N hcomm
    letI : Module (ZMod p) (Additive N) :=
      primeTorsionModule p (fun a : Additive N => hpow (Additive.toMul a))
    ∃ (e : Additive N ≃ α) (L : D →* (Additive N ≃ₗ[ZMod p] Additive N)),
      e 0 = x₀ ∧
      Function.Injective (fun g : D => (e.symm ((g : Equiv.Perm α) x₀), L g)) ∧
      Group.IsSolvable L.range ∧
      ∀ (g : D) (x : Additive N),
        e.symm ((g : Equiv.Perm α) (e x)) =
          e.symm ((g : Equiv.Perm α) x₀) + L g x := by
  letI : CommGroup N := commGroupOfCommuting D N hcomm
  letI : Module (ZMod p) (Additive N) :=
    primeTorsionModule p (fun a : Additive N => hpow (Additive.toMul a))
  let e : Additive N ≃ α := regularCoordinates D N hcomm x₀ htrans
  let ρ : D →* normalizers (V := Additive N) :=
    regularNormalizerHom D N hcomm x₀ htrans hN
  let L : D →* (Additive N ≃ₗ[ZMod p] Additive N) :=
    (linearPartHom (p := p)).comp ρ
  refine ⟨e, L, rfl, ?_, ?_, ?_⟩
  · intro g h heq
    apply regularNormalizerHom_injective D N hcomm x₀ htrans hN
    apply affine_parameters_injective (p := p)
    exact heq
  · exact Group.isSolvable_of_surjective L.rangeRestrict_surjective
  · intro g x
    exact affine_formula (ρ g).1 (ρ g).2 x

end AffineRepresentation

end TranslationNormalizerAffine

/-!
Actual affine overgroups attached to linear subgroups. This section is appended
to the frozen TranslationNormalizerAffine source in the standalone bundle.
The public Mathlib Solvable documentation supplies the extension and injective
solvability API names; actual pinned-runtime compilation remains outstanding.
-/

namespace AffineContainer

open TranslationNormalizerAffine

universe u

variable {p : ℕ} [Fact p.Prime]
variable {V : Type u} [AddCommGroup V] [Module (ZMod p) V]

def linearPreimage (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Subgroup (normalizers (V := V)) :=
  H.comap (linearPartHom (p := p))

def affineSubgroup (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Subgroup (Equiv.Perm V) :=
  (linearPreimage H).map (normalizers (V := V)).subtype

theorem mem_affineSubgroup_normalizer (H : Subgroup (V ≃ₗ[ZMod p] V))
    (g : Equiv.Perm V) :
    g ∈ affineSubgroup H ↔
      ∃ hg : NormalizesTranslations g, linearPart (p := p) g hg ∈ H := by
  change (∃ z : normalizers (V := V),
      linearPartHom (p := p) z ∈ H ∧ (z : Equiv.Perm V) = g) ↔ _
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  · rintro ⟨hg, hL⟩
    exact ⟨⟨g, hg⟩, hL, rfl⟩

/-- This subgroup is exactly the full affine group with linear part in H. -/
theorem mem_affineSubgroup_iff (H : Subgroup (V ≃ₗ[ZMod p] V))
    (g : Equiv.Perm V) :
    g ∈ affineSubgroup H ↔
      ∃ (b : V) (L : V ≃ₗ[ZMod p] V), L ∈ H ∧ ∀ x : V, g x = b + L x := by
  constructor
  · intro hg
    obtain ⟨hn, hL⟩ := (mem_affineSubgroup_normalizer H g).mp hg
    exact ⟨g 0, linearPart (p := p) g hn, hL, affine_formula g hn⟩
  · rintro ⟨b, L, hL, hformula⟩
    have hg0 : g 0 = b := by simpa using hformula 0
    have hn : NormalizesTranslations g := by
      apply normalizes_of_intertwines
      intro a
      refine ⟨L a, ?_⟩
      intro x
      rw [hformula (a + x), map_add, hformula x]
      abel
    have hpart : linearPart (p := p) g hn = L := by
      ext x
      change g x - g 0 = L x
      rw [hformula x, hg0]
      abel
    apply (mem_affineSubgroup_normalizer H g).mpr
    exact ⟨hn, hpart.symm ▸ hL⟩

theorem translation_mem (H : Subgroup (V ≃ₗ[ZMod p] V)) (b : V) :
    translation b ∈ affineSubgroup H := by
  apply (mem_affineSubgroup_iff H (translation b)).mpr
  refine ⟨b, 1, H.one_mem, ?_⟩
  intro x
  rfl

/-- The translations make the full affine subgroup transitive. -/
theorem affineSubgroup_transitive (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    ∀ x y : V, ∃ g : affineSubgroup H, (g : Equiv.Perm V) x = y := by
  intro x y
  refine ⟨⟨translation (y - x), translation_mem H (y - x)⟩, ?_⟩
  change (y - x) + x = y
  exact sub_add_cancel y x

def linearProjection (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    linearPreimage H →* H where
  toFun g := ⟨linearPartHom (p := p) g.1, g.2⟩
  map_one' := by
    apply Subtype.ext
    exact (linearPartHom (p := p)).map_one
  map_mul' g h := by
    apply Subtype.ext
    exact (linearPartHom (p := p)).map_mul g.1 h.1

/-- Elements in the kernel have identity linear part and hence are translations.
Their commutativity is proved directly from the explicit affine formula. -/
theorem linearProjection_kernel_comm (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    ∀ a b : (linearProjection H).ker, a * b = b * a := by
  intro a b
  have ha : linearPartHom (p := p) a.1.1 = 1 := by
    have h : linearProjection H a.1 = 1 := a.2
    exact congrArg Subtype.val h
  have hb : linearPartHom (p := p) b.1.1 = 1 := by
    have h : linearProjection H b.1 = 1 := b.2
    exact congrArg Subtype.val h
  have hfa (x : V) : a.1.1.1 x = a.1.1.1 0 + x := by
    have h := affine_formula (p := p) a.1.1.1 a.1.1.2 x
    change a.1.1.1 x = a.1.1.1 0 + (linearPartHom (p := p) a.1.1) x at h
    rw [ha] at h
    simpa using h
  have hfb (x : V) : b.1.1.1 x = b.1.1.1 0 + x := by
    have h := affine_formula (p := p) b.1.1.1 b.1.1.2 x
    change b.1.1.1 x = b.1.1.1 0 + (linearPartHom (p := p) b.1.1) x at h
    rw [hb] at h
    simpa using h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  ext x
  change a.1.1.1 (b.1.1.1 x) = b.1.1.1 (a.1.1.1 x)
  calc
    a.1.1.1 (b.1.1.1 x) = a.1.1.1 0 + (b.1.1.1 0 + x) := by rw [hfa, hfb]
    _ = b.1.1.1 0 + (a.1.1.1 0 + x) := by abel
    _ = b.1.1.1 (a.1.1.1 x) := by rw [hfb (a.1.1.1 x), hfa x]

theorem linearPreimage_isSolvable (H : Subgroup (V ≃ₗ[ZMod p] V))
    [Group.IsSolvable H] : Group.IsSolvable (linearPreimage H) := by
  let φ := linearProjection H
  letI : Group.IsSolvable φ.ker :=
    Group.isSolvable_of_comm (linearProjection_kernel_comm H)
  apply Group.isSolvable_of_ker_le_range φ.ker.subtype φ
  intro g hg
  exact ⟨⟨g, hg⟩, rfl⟩

def toAffine (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    linearPreimage H →* affineSubgroup H where
  toFun g := ⟨g.1.1,
    (mem_affineSubgroup_normalizer H g.1.1).mpr ⟨g.1.2, g.2⟩⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem toAffine_surjective (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Function.Surjective (toAffine H) := by
  rintro ⟨g, hg⟩
  obtain ⟨hn, hL⟩ := (mem_affineSubgroup_normalizer H g).mp hg
  refine ⟨⟨⟨g, hn⟩, hL⟩, ?_⟩
  exact Subtype.ext rfl

/-- The constructed overgroup is itself soluble when its linear subgroup is. -/
theorem affineSubgroup_isSolvable (H : Subgroup (V ≃ₗ[ZMod p] V))
    [Group.IsSolvable H] : Group.IsSolvable (affineSubgroup H) := by
  letI : Group.IsSolvable (linearPreimage H) := linearPreimage_isSolvable H
  exact Group.isSolvable_of_surjective (toAffine_surjective H)

/-- Counting the actual family of full affine overgroups costs no more than
counting all linear subgroups. The solvability filter remains in the family. -/
theorem card_soluble_affine_family_le [Finite V] :
    Nat.card (Set.range (fun H : {H : Subgroup (V ≃ₗ[ZMod p] V) // Group.IsSolvable H} =>
      affineSubgroup H.1)) ≤ Nat.card (Subgroup (V ≃ₗ[ZMod p] V)) := by
  classical
  letI : Finite (V ≃ₗ[ZMod p] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let D := {H : Subgroup (V ≃ₗ[ZMod p] V) // Group.IsSolvable H}
  let build : D → Subgroup (Equiv.Perm V) := fun H => affineSubgroup H.1
  let onto : D → Set.range build := fun H => ⟨build H, ⟨H, rfl⟩⟩
  have honto : Function.Surjective onto := by
    rintro ⟨g, H, hH⟩
    exact ⟨H, Subtype.ext hH⟩
  letI : Finite (Set.range build) := Finite.of_surjective onto honto
  calc
    Nat.card (Set.range build) ≤ Nat.card D := Nat.card_le_card_of_surjective onto honto
    _ ≤ Nat.card (Subgroup (V ≃ₗ[ZMod p] V)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end AffineContainer
