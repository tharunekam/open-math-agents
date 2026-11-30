import Mathlib

/-! Complete standard-coordinate research bundle; uncompiled. -/


/-! Standalone primitive soluble affine-coordinate research bundle.
No Lean compilation or kernel acceptance is claimed. -/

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

/-! Public primitive-soluble structural input. -/

/-!
Public structural inputs extracted from the same-repository primitive soluble
permutation proof.  This candidate has not been compiled or kernel-checked.
The complete normal elementary-abelian construction is retained from the pinned
H3 source, with its private visibility removed and its namespace changed.
-/

namespace PrimitiveSolubleAction

open scoped Classical commutatorElement

variable {α : Type*}

/-- Transitivity of a concrete permutation subgroup. -/
def IsTransitive (D : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ x y : α, ∃ g : D, (g : Equiv.Perm α) x = y

/--
A primitive action is transitive and has no proper invariant equivalence relation
containing two distinct related points.  Faithfulness is built into the concrete
subgroup of permutations rather than supplied as an additional abstract action.
-/
def IsPrimitive (D : Subgroup (Equiv.Perm α)) : Prop :=
  IsTransitive D ∧
    ∀ s : Setoid α,
      (∀ (g : D) (x y : α), s.r x y →
        s.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y)) →
      (∃ x y : α, x ≠ y ∧ s.r x y) →
      ∀ u v : α, s.r u v

theorem exists_normal_elem_abelian {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : Nontrivial G) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup G),
      N.Normal ∧ N ≠ ⊥ ∧ (∀ x y : N, x * y = y * x) ∧ (∀ x : N, x ^ p = 1) := by
  have hex : ∃ m, derivedSeries G m = ⊥ := Group.IsSolvable.solvable
  let m := Nat.find hex
  have hm : derivedSeries G m = ⊥ := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, derivedSeries_zero] at hm
    obtain ⟨x, y, hxy⟩ := hG
    have hx : x = 1 := (Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top x))
    have hy : y = 1 := (Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top y))
    exact hxy (hx.trans hy.symm)
  let k := m - 1
  have hkm : k + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
  let A : Subgroup G := derivedSeries G k
  have hA_ne : A ≠ ⊥ := Nat.find_min hex (show k < m by omega)
  have hA_norm : A.Normal := derivedSeries_normal G k
  have hA_comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    intro x hx y hy
    have hcomm : ⁅x, y⁆ ∈ derivedSeries G (k + 1) := by
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hx hy
    rw [hkm, hm, Subgroup.mem_bot] at hcomm
    rw [commutatorElement_def] at hcomm
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hcomm]
      _ = y * x := one_mul _
  have hA_nontriv : Nontrivial A := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    exact hA_ne
  let _ : Fintype A := Fintype.ofFinite A
  have hcardA : 1 < Fintype.card A := Fintype.one_lt_card
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hcardA)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card (G := A) p hpdvd
  let N : Subgroup G := {
    carrier := {g : G | g ∈ A ∧ g ^ p = 1}
    one_mem' := ⟨A.one_mem, one_pow p⟩
    mul_mem' := fun {x y} hx hy => by
      refine ⟨A.mul_mem hx.1 hy.1, ?_⟩
      rw [(show Commute x y from hA_comm x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]
    inv_mem' := fun {x} hx => ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩
  }
  have hN_norm : N.Normal := {
    conj_mem := fun n hn g => by
      refine ⟨hA_norm.conj_mem n hn.1 g, ?_⟩
      rw [conj_pow, hn.2, mul_one, mul_inv_cancel]
  }
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have haN : (a : G) ∈ N := by
      refine ⟨a.2, ?_⟩
      have h1 : a ^ p = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
      have h2 := congrArg Subtype.val h1
      simpa using h2
    rw [hbot, Subgroup.mem_bot] at haN
    have ha1 : a = 1 := Subtype.ext haN
    rw [ha1, orderOf_one] at ha_ord
    exact hp.ne_one ha_ord.symm
  refine ⟨p, ⟨hp⟩, N, hN_norm, hN_ne, ?_, ?_⟩
  · intro x y
    exact Subtype.ext (hA_comm x.1 x.2.1 y.1 y.2.1)
  · intro x
    exact Subtype.ext x.2.2

/-- A transitive action on a nontrivial set has a nontrivial permutation group. -/
theorem nontrivial_of_transitive [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) (htrans : IsTransitive D) : Nontrivial D := by
  obtain ⟨x, y, hxy⟩ := (inferInstance : Nontrivial α)
  obtain ⟨g, hg⟩ := htrans x y
  refine ⟨⟨g, 1, ?_⟩⟩
  intro h1
  rw [h1] at hg
  exact hxy hg

/-- Every nontrivial normal subgroup of a primitive permutation group is transitive. -/
theorem normal_subgroup_transitive
    (D : Subgroup (Equiv.Perm α)) (hprim : IsPrimitive D)
    (N : Subgroup D) (hN : N.Normal) (hN_ne : N ≠ ⊥) :
    ∀ x y : α, ∃ g : N, ((g : D) : Equiv.Perm α) x = y := by
  let sN : Setoid α := {
    r := fun x y => ∃ g : N, ((g : D) : Equiv.Perm α) x = y
    iseqv := {
      refl := fun x => ⟨1, rfl⟩
      symm := fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, by
        rw [← hg]
        change (((g⁻¹ * g : N) : D) : Equiv.Perm α) x = x
        simp⟩
      trans := fun {x y z} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by
        change ((g₂ : D) : Equiv.Perm α) (((g₁ : D) : Equiv.Perm α) x) = z
        rw [h₁, h₂]⟩
    }
  }
  have hsN_inv : ∀ (g : D) (x y : α), sN.r x y →
      sN.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y) := by
    intro g x y ⟨a, ha⟩
    refine ⟨⟨g * a.1 * g⁻¹, hN.conj_mem a.1 a.2 g⟩, ?_⟩
    change ((g : Equiv.Perm α) (((a : D) : Equiv.Perm α)
      (((g⁻¹ : D) : Equiv.Perm α) ((g : Equiv.Perm α) x)))) =
        (g : Equiv.Perm α) y
    have hcancel : (((g⁻¹ : D) : Equiv.Perm α) ((g : Equiv.Perm α) x)) = x := by
      change ((g⁻¹ * g : D) : Equiv.Perm α) x = x
      simp
    rw [hcancel, ha]
  have hsN_nondiag : ∃ x y : α, x ≠ y ∧ sN.r x y := by
    have hexN : ∃ g : N, g ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hN_ne
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      exact congrArg Subtype.val (hall ⟨g, hg⟩)
    obtain ⟨g, hgne⟩ := hexN
    have hperm_ne : ((g : D) : Equiv.Perm α) ≠ 1 := by
      intro h1
      exact hgne (Subtype.ext (Subtype.ext h1))
    have hex_x : ∃ x : α, ((g : D) : Equiv.Perm α) x ≠ x := by
      by_contra hall
      push Not at hall
      apply hperm_ne
      ext x
      exact hall x
    obtain ⟨x, hx⟩ := hex_x
    exact ⟨x, ((g : D) : Equiv.Perm α) x, hx.symm, g, rfl⟩
  exact hprim.2 sN hsN_inv hsN_nondiag

/-- A finite nontrivial primitive soluble permutation group has a transitive elementary abelian normal subgroup. -/
theorem exists_normal_elem_abelian_transitive [Fintype α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D] (hprim : IsPrimitive D) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup D),
      N.Normal ∧ N ≠ ⊥ ∧ (∀ a b : N, a * b = b * a) ∧
      (∀ a : N, a ^ p = 1) ∧
      (∀ x y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x = y) := by
  obtain ⟨p, hp, N, hN, hN_ne, hcomm, hpow⟩ :=
    exists_normal_elem_abelian (G := D) (nontrivial_of_transitive D hprim.1)
  exact ⟨p, hp, N, hN, hN_ne, hcomm, hpow,
    normal_subgroup_transitive D hprim N hN hN_ne⟩

end PrimitiveSolubleAction

/-! Composition and positive prime-power degree. -/

namespace PrimitiveSolubleAction

/--
A finite nontrivial primitive soluble permutation group admits faithful affine
coordinates over a prime field, and its degree is the corresponding prime power.
The normal elementary abelian subgroup is derived from the primitive/soluble
hypotheses, rather than assumed.
-/
theorem exists_primitive_soluble_affine_coordinates
    {α : Type*} [Fintype α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (hprim : IsPrimitive D) (x₀ : α) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (N : Subgroup D)
      (hcomm : ∀ a b : N, a * b = b * a) (hpow : ∀ a : N, a ^ p = 1),
      letI : Fact p.Prime := hp
      letI : CommGroup N := TranslationNormalizerAffine.commGroupOfCommuting D N hcomm
      letI : Module (ZMod p) (Additive N) :=
        TranslationNormalizerAffine.primeTorsionModule p
          (fun a : Additive N => hpow (Additive.toMul a))
      ∃ (e : Additive N ≃ α) (L : D →* (Additive N ≃ₗ[ZMod p] Additive N)),
        N.Normal ∧ N ≠ ⊥ ∧ e 0 = x₀ ∧
        1 ≤ Module.finrank (ZMod p) (Additive N) ∧
        Fintype.card α = p ^ Module.finrank (ZMod p) (Additive N) ∧
        Function.Injective (fun g : D => (e.symm ((g : Equiv.Perm α) x₀), L g)) ∧
        Group.IsSolvable L.range ∧
        ∀ (g : D) (x : Additive N),
          e.symm ((g : Equiv.Perm α) (e x)) =
            e.symm ((g : Equiv.Perm α) x₀) + L g x := by
  obtain ⟨p, hp, N, hN, hN_ne, hcomm, hpow, htrans⟩ :=
    exists_normal_elem_abelian_transitive D hprim
  letI : Fact p.Prime := hp
  letI : CommGroup N := TranslationNormalizerAffine.commGroupOfCommuting D N hcomm
  letI : Module (ZMod p) (Additive N) :=
    TranslationNormalizerAffine.primeTorsionModule p
      (fun a : Additive N => hpow (Additive.toMul a))
  obtain ⟨e, L, he₀, hinj, hsolv, hformula⟩ :=
    TranslationNormalizerAffine.exists_soluble_affine_coordinates
      D N hN hcomm p hpow x₀ (htrans x₀)
  letI : Fintype N := Fintype.ofFinite N
  letI : Fintype (Additive N) := Fintype.ofFinite (Additive N)
  let d := Module.finrank (ZMod p) (Additive N)
  have hcard : Fintype.card α = p ^ d := by
    calc
      Fintype.card α = Fintype.card (Additive N) := (Fintype.card_congr e).symm
      _ = (Fintype.card (ZMod p)) ^ d :=
        Module.card_eq_pow_finrank (K := ZMod p) (V := Additive N)
      _ = p ^ d := by rw [ZMod.card]
  have hd : 1 ≤ d := by
    have hα : 1 < Fintype.card α := Fintype.one_lt_card
    by_contra hlt
    have hd₀ : d = 0 := by omega
    rw [hd₀, pow_zero] at hcard
    omega
  exact ⟨p, hp, N, hcomm, hpow, e, L, hN, hN_ne, he₀, hd, hcard,
    hinj, hsolv, hformula⟩

end PrimitiveSolubleAction


/-!
Transport affine representations to one fixed finite-function vector space.
The basis API was checked in current official Mathlib documentation, not against
the pinned runtime.  This complete source candidate has not been compiled.
-/

namespace StandardAffineCoordinates

open scoped Classical

section Conjugacy

variable {F V W : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

def conjugateLinear (c : V ≃ₗ[F] W) (A : V ≃ₗ[F] V) : W ≃ₗ[F] W :=
  (c.symm.trans A).trans c

theorem conjugateLinear_apply (c : V ≃ₗ[F] W) (A : V ≃ₗ[F] V) (x : W) :
    conjugateLinear c A x = c (A (c.symm x)) := rfl

def conjugateLinearHom (c : V ≃ₗ[F] W) :
    (V ≃ₗ[F] V) →* (W ≃ₗ[F] W) where
  toFun := conjugateLinear c
  map_one' := by
    ext x
    exact c.apply_symm_apply x
  map_mul' A B := by
    ext x
    change c (A (B (c.symm x))) = c (A (c.symm (c (B (c.symm x)))))
    rw [c.symm_apply_apply]

theorem conjugateLinearHom_injective (c : V ≃ₗ[F] W) :
    Function.Injective (conjugateLinearHom c) := by
  intro A B h
  ext x
  apply c.injective
  have hx := congrArg (fun L : W ≃ₗ[F] W => L (c x)) h
  change c (A (c.symm (c x))) = c (B (c.symm (c x))) at hx
  simpa only [c.symm_apply_apply] using hx

theorem conjugateLinearHom_surjective (c : V ≃ₗ[F] W) :
    Function.Surjective (conjugateLinearHom c) := by
  intro B
  refine ⟨(c.trans B).trans c.symm, ?_⟩
  ext x
  change c (c.symm (B (c (c.symm x)))) = B x
  simp only [c.apply_symm_apply]

theorem conjugate_subgroups_injective (c : V ≃ₗ[F] W) :
    Function.Injective
      (fun H : Subgroup (V ≃ₗ[F] V) => H.map (conjugateLinearHom c)) := by
  intro H K hHK
  apply le_antisymm
  · intro A hA
    have hA' : conjugateLinearHom c A ∈ H.map (conjugateLinearHom c) :=
      ⟨A, hA, rfl⟩
    rw [hHK] at hA'
    obtain ⟨B, hB, hBA⟩ := hA'
    have hBA' : B = A := conjugateLinearHom_injective c hBA
    exact hBA' ▸ hB
  · intro A hA
    have hA' : conjugateLinearHom c A ∈ K.map (conjugateLinearHom c) :=
      ⟨A, hA, rfl⟩
    rw [← hHK] at hA'
    obtain ⟨B, hB, hBA⟩ := hA'
    have hBA' : B = A := conjugateLinearHom_injective c hBA
    exact hBA' ▸ hB

theorem conjugate_subgroups_surjective (c : V ≃ₗ[F] W) :
    Function.Surjective
      (fun H : Subgroup (V ≃ₗ[F] V) => H.map (conjugateLinearHom c)) := by
  intro K
  refine ⟨K.comap (conjugateLinearHom c), ?_⟩
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact hB
  · intro hA
    obtain ⟨B, rfl⟩ := conjugateLinearHom_surjective c A
    exact ⟨B, hA, rfl⟩

/-- Choosing linear coordinates does not multiply the number of subgroup choices. -/
theorem card_subgroups_eq (c : V ≃ₗ[F] W) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) = Nat.card (Subgroup (W ≃ₗ[F] W)) := by
  exact Nat.card_congr (Equiv.ofBijective
    (fun H : Subgroup (V ≃ₗ[F] V) => H.map (conjugateLinearHom c))
    ⟨conjugate_subgroups_injective c, conjugate_subgroups_surjective c⟩)

def transportLinearHom {G : Type*} [Group G]
    (c : V ≃ₗ[F] W) (L : G →* (V ≃ₗ[F] V)) : G →* (W ≃ₗ[F] W) :=
  (conjugateLinearHom c).comp L

theorem transportLinearHom_apply {G : Type*} [Group G]
    (c : V ≃ₗ[F] W) (L : G →* (V ≃ₗ[F] V)) (g : G) (x : W) :
    transportLinearHom c L g x = c (L g (c.symm x)) := rfl

theorem transport_linear_image_soluble {G : Type*} [Group G] [Group.IsSolvable G]
    (c : V ≃ₗ[F] W) (L : G →* (V ≃ₗ[F] V)) :
    Group.IsSolvable (transportLinearHom c L).range :=
  Group.isSolvable_of_surjective (transportLinearHom c L).rangeRestrict_surjective

end Conjugacy

section AffineTransport

variable {F V W α : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

def transportCoordinates (c : V ≃ₗ[F] W) (e : V ≃ α) : W ≃ α :=
  c.symm.toEquiv.trans e

theorem transportCoordinates_apply (c : V ≃ₗ[F] W) (e : V ≃ α) (x : W) :
    transportCoordinates c e x = e (c.symm x) := rfl

theorem transportCoordinates_symm_apply (c : V ≃ₗ[F] W) (e : V ≃ α) (x : α) :
    (transportCoordinates c e).symm x = c (e.symm x) := rfl

theorem transportCoordinates_zero (c : V ≃ₗ[F] W) (e : V ≃ α)
    (x₀ : α) (he : e 0 = x₀) : transportCoordinates c e 0 = x₀ := by
  change e (c.symm 0) = x₀
  rw [map_zero, he]

theorem transport_affine_formula
    (c : V ≃ₗ[F] W) (D : Subgroup (Equiv.Perm α)) (x₀ : α)
    (e : V ≃ α) (L : D →* (V ≃ₗ[F] V))
    (hformula : ∀ (g : D) (x : V),
      e.symm ((g : Equiv.Perm α) (e x)) = e.symm ((g : Equiv.Perm α) x₀) + L g x)
    (g : D) (x : W) :
    (transportCoordinates c e).symm
      ((g : Equiv.Perm α) (transportCoordinates c e x)) =
      (transportCoordinates c e).symm ((g : Equiv.Perm α) x₀) +
        transportLinearHom c L g x := by
  change c (e.symm ((g : Equiv.Perm α) (e (c.symm x)))) =
    c (e.symm ((g : Equiv.Perm α) x₀)) + c (L g (c.symm x))
  rw [hformula, map_add]

theorem transport_parameters_injective
    (c : V ≃ₗ[F] W) (D : Subgroup (Equiv.Perm α)) (x₀ : α)
    (e : V ≃ α) (L : D →* (V ≃ₗ[F] V))
    (hinj : Function.Injective (fun g : D => (e.symm ((g : Equiv.Perm α) x₀), L g))) :
    Function.Injective (fun g : D =>
      ((transportCoordinates c e).symm ((g : Equiv.Perm α) x₀),
        transportLinearHom c L g)) := by
  intro g h heq
  apply hinj
  have hb : c (e.symm ((g : Equiv.Perm α) x₀)) =
      c (e.symm ((h : Equiv.Perm α) x₀)) := congrArg Prod.fst heq
  have hL : conjugateLinearHom c (L g) = conjugateLinearHom c (L h) :=
    congrArg Prod.snd heq
  exact Prod.ext (c.injective hb) (conjugateLinearHom_injective c hL)

end AffineTransport

section StandardModel

variable (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
variable [FiniteDimensional F V]

/-- One fixed finite-basis coordinate map; bases are not an additional family index. -/
noncomputable def standardCoordinates :
    V ≃ₗ[F] (Fin (Module.finrank F V) → F) :=
  (Module.finBasis F V).equivFun

theorem standard_subgroup_count :
    Nat.card (Subgroup (V ≃ₗ[F] V)) =
      Nat.card (Subgroup
        ((Fin (Module.finrank F V) → F) ≃ₗ[F] (Fin (Module.finrank F V) → F))) :=
  card_subgroups_eq (standardCoordinates F V)

theorem exists_standard_affine_coordinates
    {α : Type*} (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (x₀ : α) (e : V ≃ α) (L : D →* (V ≃ₗ[F] V))
    (he : e 0 = x₀)
    (hinj : Function.Injective (fun g : D => (e.symm ((g : Equiv.Perm α) x₀), L g)))
    (hformula : ∀ (g : D) (x : V),
      e.symm ((g : Equiv.Perm α) (e x)) = e.symm ((g : Equiv.Perm α) x₀) + L g x) :
    ∃ (E : (Fin (Module.finrank F V) → F) ≃ α)
      (A : D →* ((Fin (Module.finrank F V) → F) ≃ₗ[F]
        (Fin (Module.finrank F V) → F))),
      E 0 = x₀ ∧
      Function.Injective (fun g : D => (E.symm ((g : Equiv.Perm α) x₀), A g)) ∧
      Group.IsSolvable A.range ∧
      ∀ (g : D) (x : Fin (Module.finrank F V) → F),
        E.symm ((g : Equiv.Perm α) (E x)) = E.symm ((g : Equiv.Perm α) x₀) + A g x := by
  let c := standardCoordinates F V
  refine ⟨transportCoordinates c e, transportLinearHom c L, ?_, ?_, ?_, ?_⟩
  · exact transportCoordinates_zero c e x₀ he
  · exact transport_parameters_injective c D x₀ e L hinj
  · exact transport_linear_image_soluble c L
  · exact transport_affine_formula c D x₀ e L hformula

end StandardModel

end StandardAffineCoordinates


/-!
Uniqueness of positive prime-power presentations for canonical degree indexing.
Complete source candidate; no Lean compilation or kernel acceptance is claimed.
-/

namespace PrimePowerPresentation

theorem prime_power_unique {p q d e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hd : 0 < d) (he : 0 < e)
    (hpow : p ^ d = q ^ e) : p = q ∧ d = e := by
  have hpdiv : p ∣ p ^ d := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
    rw [hk, pow_succ]
    exact ⟨p ^ k, Nat.mul_comm _ _⟩
  have hpdivq : p ∣ q ^ e := by rw [← hpow]; exact hpdiv
  have hpq : p ∣ q := hp.dvd_of_dvd_pow hpdivq
  have hp_eq_q : p = q := ((Nat.dvd_prime hq).1 hpq).resolve_left hp.ne_one
  refine ⟨hp_eq_q, ?_⟩
  rw [← hp_eq_q] at hpow
  have hp_one : 1 < p := by have := hp.two_le; omega
  apply Nat.le_antisymm
  · exact (Nat.pow_le_pow_iff_right hp_one).1 hpow.le
  · exact (Nat.pow_le_pow_iff_right hp_one).1 hpow.symm.le

def Data := {pd : ℕ × ℕ // pd.1.Prime ∧ 0 < pd.2}

def degree (a : Data) : ℕ := a.1.1 ^ a.1.2

theorem degree_injective : Function.Injective degree := by
  intro a b h
  obtain ⟨hp, hd⟩ := prime_power_unique a.2.1 b.2.1 a.2.2 b.2.2 h
  exact Subtype.ext (Prod.ext hp hd)

theorem presentation_subsingleton (n : ℕ) : Subsingleton {a : Data // degree a = n} := by
  refine ⟨?_⟩
  intro a b
  apply Subtype.ext
  exact degree_injective (a.2.trans b.2.symm)

end PrimePowerPresentation


namespace StandardAffineCoordinates

/-- Primitive soluble actions use a fixed standard vector space for their degree. -/
theorem primitive_soluble_standard_model
    {α : Type*} [Fintype α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (hprim : PrimitiveSolubleAction.IsPrimitive D) (x₀ : α) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (d : ℕ),
      letI : Fact p.Prime := hp
      ∃ (E : (Fin d → ZMod p) ≃ α)
        (A : D →* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p))),
        1 ≤ d ∧ Fintype.card α = p ^ d ∧ E 0 = x₀ ∧
        Function.Injective (fun g : D => (E.symm ((g : Equiv.Perm α) x₀), A g)) ∧
        Group.IsSolvable A.range ∧
        ∀ (g : D) (x : Fin d → ZMod p),
          E.symm ((g : Equiv.Perm α) (E x)) = E.symm ((g : Equiv.Perm α) x₀) + A g x := by
  obtain ⟨p, hp, N, hcomm, hpow, hrep⟩ :=
    PrimitiveSolubleAction.exists_primitive_soluble_affine_coordinates D hprim x₀
  letI : Fact p.Prime := hp
  letI : CommGroup N := TranslationNormalizerAffine.commGroupOfCommuting D N hcomm
  letI : Module (ZMod p) (Additive N) :=
    TranslationNormalizerAffine.primeTorsionModule p
      (fun a : Additive N => hpow (Additive.toMul a))
  obtain ⟨e, L, hN, hN_ne, he₀, hd, hcard, hinj, hsolv, hformula⟩ := hrep
  letI : FiniteDimensional (ZMod p) (Additive N) :=
    FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨E, A, hE, hAinj, hAsolv, hAformula⟩ :=
    exists_standard_affine_coordinates (ZMod p) (Additive N)
      D x₀ e L he₀ hinj hformula
  exact ⟨p, hp, Module.finrank (ZMod p) (Additive N), E, A,
    hd, hcard, hE, hAinj, hAsolv, hAformula⟩

end StandardAffineCoordinates
