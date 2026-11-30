import Mathlib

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
Two finite counting steps for the labelled orbit-family assembly.

An equivalence relation is recovered from its canonical representative map,
so the number of partitions of an n-point labelled set is at most n^n.
Independent permutations of the fibers of a dependent sum inject into all
permutations of that sum. These statements include empty types.

Status: source candidate, awaiting independent review and Lean compilation.
No orbit-container coverage theorem or catalog target is claimed here.
-/

namespace LabelledPartitionCount

universe u v

theorem exists_quotient_representative {α : Type u} (r : Setoid α)
    (q : Quotient r) : ∃ x : α, Quotient.mk r x = q := by
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x, rfl⟩

noncomputable def representative {α : Type u} (r : Setoid α)
    (q : Quotient r) : α :=
  Classical.choose (exists_quotient_representative r q)

theorem representative_spec {α : Type u} (r : Setoid α) (q : Quotient r) :
    Quotient.mk r (representative r q) = q :=
  Classical.choose_spec (exists_quotient_representative r q)

noncomputable def partitionCode {α : Type u} (r : Setoid α) : α → α :=
  fun x => representative r (Quotient.mk r x)

theorem partitionCode_eq_iff {α : Type u} (r : Setoid α) (x y : α) :
    partitionCode r x = partitionCode r y ↔ r.r x y := by
  constructor
  · intro h
    apply Quotient.exact
    calc
      Quotient.mk r x = Quotient.mk r (partitionCode r x) :=
        (representative_spec r (Quotient.mk r x)).symm
      _ = Quotient.mk r (partitionCode r y) := congrArg (Quotient.mk r) h
      _ = Quotient.mk r y := representative_spec r (Quotient.mk r y)
  · intro h
    have hq : Quotient.mk r x = Quotient.mk r y := Quotient.sound h
    exact congrArg (representative r) hq

theorem partitionCode_injective {α : Type u} :
    Function.Injective (@partitionCode α) := by
  intro r s heq
  apply Setoid.ext
  intro x y
  rw [← partitionCode_eq_iff r x y, ← partitionCode_eq_iff s x y, heq]

theorem finite_setoids (α : Type u) [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (@partitionCode α) partitionCode_injective

theorem card_setoids_le (α : Type u) [Finite α] :
    Nat.card (Setoid α) ≤ (Nat.card α) ^ (Nat.card α) := by
  let _ : Finite (Setoid α) := finite_setoids α
  simpa only [Nat.card_fun] using
    (Nat.card_le_card_of_injective (@partitionCode α) partitionCode_injective)

/-- The labelled partition bound, also valid at n=0 because 0^0=1. -/
theorem card_partitions_fin_le (n : ℕ) :
    Nat.card (Setoid (Fin n)) ≤ n ^ n := by
  simpa only [Nat.card_fin] using card_setoids_le (Fin n)

/-- Independently permuting each fiber gives a permutation of the whole sum. -/
def fiberPermutation {ι : Type u} {β : ι → Type v}
    (p : ∀ i : ι, Equiv.Perm (β i)) : Equiv.Perm (Sigma β) where
  toFun x := ⟨x.1, p x.1 x.2⟩
  invFun x := ⟨x.1, (p x.1).symm x.2⟩
  left_inv := by
    rintro ⟨i, x⟩
    simp
  right_inv := by
    rintro ⟨i, x⟩
    simp

theorem fiberPermutation_injective {ι : Type u} {β : ι → Type v} :
    Function.Injective (@fiberPermutation ι β) := by
  intro p q heq
  funext i
  apply Equiv.ext
  intro x
  have h := congrArg (fun e : Equiv.Perm (Sigma β) => e ⟨i, x⟩) heq
  change (Sigma.mk i (p i x) : Sigma β) = Sigma.mk i (q i x) at h
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, eq_self_iff_true, true_and] using h

theorem card_fiber_permutations_le (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] :
    Nat.card (∀ i, Equiv.Perm (β i)) ≤ Nat.card (Equiv.Perm (Sigma β)) :=
  Nat.card_le_card_of_injective (@fiberPermutation ι β) fiberPermutation_injective

/-- This gives the product-of-block-factorials bound without introducing
additional labels or a choice of an ordering of the blocks. -/
theorem card_fiber_permutations_le_factorial (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] :
    Nat.card (∀ i, Equiv.Perm (β i)) ≤ Nat.factorial (Nat.card (Sigma β)) := by
  classical
  let _ : Fintype (Sigma β) := Fintype.ofFinite (Sigma β)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_perm] using
    card_fiber_permutations_le ι β

end LabelledPartitionCount

/-!
Actual products of orbit containers on a dependent sum.
Candidate source only: no compiler or kernel result is asserted.
-/

namespace OrbitContainerAssembly

open scoped Classical
open TranslationNormalizerAffine

universe u v w

/-- A finite dependent product of soluble groups is soluble. -/
theorem fin_pi_isSolvable (n : ℕ) :
    ∀ (G : Fin n → Type u) [∀ i, Group (G i)] [∀ i, Group.IsSolvable (G i)],
      Group.IsSolvable (∀ i, G i) := by
  induction n with
  | zero =>
      intro G _ _
      apply Group.isSolvable_of_comm
      intro a b
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      intro G _ _
      letI : Group.IsSolvable (∀ i : Fin n, G i.succ) := ih (fun i => G i.succ)
      let headInclusion : G 0 →* (∀ i : Fin (n + 1), G i) := {
        toFun := fun a => Fin.cases a (fun _ => 1)
        map_one' := by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            rfl
        map_mul' := fun a b => by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            change (1 : G j.succ) = 1 * 1
            simp
      }
      let tailProjection : (∀ i : Fin (n + 1), G i) →* (∀ i : Fin n, G i.succ) := {
        toFun := fun f i => f i.succ
        map_one' := rfl
        map_mul' := fun _ _ => rfl
      }
      have hkernel : tailProjection.ker ≤ headInclusion.range := by
        intro f hf
        refine ⟨f 0, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          have ht : tailProjection f = 1 := hf
          exact (congrArg (fun z : ∀ k : Fin n, G k.succ => z j) ht).symm
      exact Group.isSolvable_of_ker_le_range headInclusion tailProjection hkernel

theorem finite_pi_isSolvable (ι : Type u) (G : ι → Type v)
    [Finite ι] [∀ i, Group (G i)] [∀ i, Group.IsSolvable (G i)] :
    Group.IsSolvable (∀ i, G i) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  letI : Group.IsSolvable (∀ j : Fin (Fintype.card ι), G (e.symm j)) :=
    fin_pi_isSolvable (Fintype.card ι) (fun j => G (e.symm j))
  let push : (∀ i, G i) →* (∀ j : Fin (Fintype.card ι), G (e.symm j)) := {
    toFun := fun f j => f (e.symm j)
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  have hinj : Function.Injective push := by
    intro f g h
    funext i
    have hi := congrArg
      (fun z : ∀ j : Fin (Fintype.card ι), G (e.symm j) => z (e i)) h
    change f (e.symm (e i)) = g (e.symm (e i)) at hi
    simpa only [e.symm_apply_apply] using hi
  exact Group.isSolvable_of_isSolvable_injective hinj

section ProductAction

variable {ι : Type u} {β : ι → Type v}
variable (H : ∀ i, Subgroup (Equiv.Perm (β i)))

def fiberHom : (∀ i, H i) →* Equiv.Perm (Sigma β) where
  toFun p := LabelledPartitionCount.fiberPermutation (fun i => (p i : Equiv.Perm (β i)))
  map_one' := by
    apply Equiv.ext
    rintro ⟨i, x⟩
    rfl
  map_mul' p q := by
    apply Equiv.ext
    rintro ⟨i, x⟩
    rfl

theorem fiberHom_injective : Function.Injective (fiberHom H) := by
  intro p q h
  have hperm : (fun i => (p i : Equiv.Perm (β i))) =
      (fun i => (q i : Equiv.Perm (β i))) :=
    LabelledPartitionCount.fiberPermutation_injective h
  funext i
  exact Subtype.ext (congrFun hperm i)

def productContainer : Subgroup (Equiv.Perm (Sigma β)) := (fiberHom H).range

theorem mem_productContainer (f : Equiv.Perm (Sigma β)) :
    f ∈ productContainer H ↔
      ∃ p : ∀ i, H i, ∀ (i : ι) (x : β i),
        f ⟨i, x⟩ = ⟨i, (p i : Equiv.Perm (β i)) x⟩ := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, fun _ _ => rfl⟩
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    apply Equiv.ext
    rintro ⟨i, x⟩
    exact (hp i x).symm

def productOnto : (∀ i, H i) →* productContainer H where
  toFun p := ⟨fiberHom H p, ⟨p, rfl⟩⟩
  map_one' := Subtype.ext (fiberHom H).map_one
  map_mul' p q := Subtype.ext ((fiberHom H).map_mul p q)

theorem productOnto_surjective : Function.Surjective (productOnto H) := by
  rintro ⟨f, p, hp⟩
  exact ⟨p, Subtype.ext hp⟩

theorem productContainer_isSolvable [Finite ι] [∀ i, Group.IsSolvable (H i)] :
    Group.IsSolvable (productContainer H) := by
  letI : Group.IsSolvable (∀ i, H i) := finite_pi_isSolvable ι (fun i => H i)
  exact Group.isSolvable_of_surjective (productOnto_surjective H)

/-- With transitive local factors, the actual product orbits are exactly
the fibers; this does not assert that an arbitrary subgroup has these orbits. -/
theorem productContainer_orbit_iff
    (htrans : ∀ i (x y : β i), ∃ g : H i, (g : Equiv.Perm (β i)) x = y)
    (x y : Sigma β) :
    (∃ g : productContainer H, (g : Equiv.Perm (Sigma β)) x = y) ↔ x.1 = y.1 := by
  classical
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨p, hp⟩ := g.2
    have hi : (fiberHom H p ⟨i, x⟩).1 = j := by
      rw [hp]
      exact congrArg Sigma.fst hg
    exact hi
  · intro hij
    cases hij
    obtain ⟨k, hk⟩ := htrans i x y
    let p : ∀ j, H j := Function.update (fun _ => 1) i k
    refine ⟨⟨fiberHom H p, ⟨p, rfl⟩⟩, ?_⟩
    change (Sigma.mk i ((p i : Equiv.Perm (β i)) x) : Sigma β) = Sigma.mk i y
    have hp : p i = k := by simp [p]
    rw [hp, hk]

end ProductAction

end OrbitContainerAssembly

/-!
Canonical coordinates for the actual orbits of a concrete permutation subgroup.
No orbit partition or transitivity of the restricted images is assumed.
-/

namespace OrbitContainerAssembly

open scoped Classical
open TranslationNormalizerAffine

universe u

variable {α : Type u} (D : Subgroup (Equiv.Perm α))

def orbitRelation : Setoid α where
  r x y := ∃ g : D, (g : Equiv.Perm α) x = y
  iseqv := ⟨
    fun x => ⟨1, rfl⟩,
    by
      rintro x y ⟨g, hg⟩
      refine ⟨g⁻¹, ?_⟩
      rw [← hg]
      exact (g : Equiv.Perm α).symm_apply_apply x,
    by
      rintro x y z ⟨g, hg⟩ ⟨h, hh⟩
      refine ⟨h * g, ?_⟩
      change (h : Equiv.Perm α) ((g : Equiv.Perm α) x) = z
      rw [hg, hh]⟩

abbrev OrbitIndex := Quotient (orbitRelation D)
abbrev OrbitFiber (q : OrbitIndex D) := {x : α // Quotient.mk (orbitRelation D) x = q}

theorem orbitFiber_nonempty (q : OrbitIndex D) : Nonempty (OrbitFiber D q) := by
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨⟨x, rfl⟩⟩

def orbitCoordinates : (Σ q : OrbitIndex D, OrbitFiber D q) ≃ α where
  toFun z := z.2.1
  invFun x := ⟨Quotient.mk (orbitRelation D) x, ⟨x, rfl⟩⟩
  left_inv := by
    rintro ⟨q, x, hx⟩
    cases hx
    rfl
  right_inv := fun _ => rfl

theorem card_orbit_fibers :
    Nat.card (Σ q : OrbitIndex D, OrbitFiber D q) = Nat.card α :=
  Nat.card_congr (orbitCoordinates D)

def orbitFiberPerm (q : OrbitIndex D) (g : D) : Equiv.Perm (OrbitFiber D q) where
  toFun x := ⟨(g : Equiv.Perm α) x.1,
    (Quotient.sound (show (orbitRelation D).r x.1 ((g : Equiv.Perm α) x.1)
      from ⟨g, rfl⟩)).symm.trans x.2⟩
  invFun x := ⟨((g⁻¹ : D) : Equiv.Perm α) x.1,
    (Quotient.sound (show (orbitRelation D).r x.1 (((g⁻¹ : D) : Equiv.Perm α) x.1)
      from ⟨g⁻¹, rfl⟩)).symm.trans x.2⟩
  left_inv x := Subtype.ext ((g : Equiv.Perm α).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((g : Equiv.Perm α).apply_symm_apply x.1)

def orbitFiberHom (q : OrbitIndex D) : D →* Equiv.Perm (OrbitFiber D q) where
  toFun := orbitFiberPerm D q
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl
  map_mul' g h := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl

def orbitImage (q : OrbitIndex D) : Subgroup (Equiv.Perm (OrbitFiber D q)) :=
  (orbitFiberHom D q).range

def orbitImageOnto (q : OrbitIndex D) : D →* orbitImage D q where
  toFun g := ⟨orbitFiberHom D q g, ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (orbitFiberHom D q).map_one
  map_mul' g h := Subtype.ext ((orbitFiberHom D q).map_mul g h)

theorem orbitImageOnto_surjective (q : OrbitIndex D) :
    Function.Surjective (orbitImageOnto D q) := by
  rintro ⟨f, g, hg⟩
  exact ⟨g, Subtype.ext hg⟩

theorem orbitImage_isSolvable [Group.IsSolvable D] (q : OrbitIndex D) :
    Group.IsSolvable (orbitImage D q) :=
  Group.isSolvable_of_surjective (orbitImageOnto_surjective D q)

/-- Each restricted image is actually transitive, by the definition of the
original orbit relation. -/
theorem orbitImage_transitive (q : OrbitIndex D) (x y : OrbitFiber D q) :
    ∃ g : orbitImage D q, (g : Equiv.Perm (OrbitFiber D q)) x = y := by
  have hxy : Quotient.mk (orbitRelation D) x.1 = Quotient.mk (orbitRelation D) y.1 :=
    x.2.trans y.2.symm
  obtain ⟨g, hg⟩ := Quotient.exact hxy
  refine ⟨⟨orbitFiberHom D q g, ⟨g, rfl⟩⟩, ?_⟩
  exact Subtype.ext hg

theorem orbitCoordinates_intertwines (q : OrbitIndex D) (g : D) (x : OrbitFiber D q) :
    inCoordinates (orbitCoordinates D) (g : Equiv.Perm α) ⟨q, x⟩ =
      ⟨q, orbitFiberPerm D q g x⟩ := by
  apply (orbitCoordinates D).injective
  rw [inCoordinates_intertwines]
  rfl

/-- Any actual overgroup of each transitive orbit image covers the original
subgroup after the single fixed orbit-coordinate equivalence. -/
theorem covered_by_orbit_product
    (C : ∀ q : OrbitIndex D, Subgroup (Equiv.Perm (OrbitFiber D q)))
    (hC : ∀ q, orbitImage D q ≤ C q) :
    D.map (inCoordinatesHom (orbitCoordinates D)) ≤ productContainer C := by
  rintro f ⟨g, hg, rfl⟩
  let d : D := ⟨g, hg⟩
  apply (mem_productContainer C _).2
  refine ⟨fun q => ⟨orbitFiberHom D q d, hC q ⟨d, rfl⟩⟩, ?_⟩
  intro q x
  exact orbitCoordinates_intertwines D q d x

theorem covered_by_actual_orbit_images :
    D.map (inCoordinatesHom (orbitCoordinates D)) ≤
      productContainer (orbitImage D) :=
  covered_by_orbit_product D (orbitImage D) (fun _ => le_rfl)

theorem actual_orbit_product_isSolvable [Finite α] [Group.IsSolvable D] :
    Group.IsSolvable (productContainer (orbitImage D)) := by
  letI : ∀ q : OrbitIndex D, Group.IsSolvable (orbitImage D q) :=
    fun q => orbitImage_isSolvable D q
  exact productContainer_isSolvable (orbitImage D)

theorem actual_orbit_product_orbit_iff
    (x y : Σ q : OrbitIndex D, OrbitFiber D q) :
    (∃ g : productContainer (orbitImage D),
      (g : Equiv.Perm (Σ q : OrbitIndex D, OrbitFiber D q)) x = y) ↔ x.1 = y.1 :=
  productContainer_orbit_iff (orbitImage D) (orbitImage_transitive D) x y

end OrbitContainerAssembly

