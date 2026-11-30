import Mathlib


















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








/- Begin exact body: FiniteGroupGeneratorBound.lean; SHA-256 13e71b206a61a0b0d03f27dccdfd3c49a6d23d474a94db0993bf716f1f2442a9. -/












namespace FiniteGroupGeneratorBound

section Tuples

variable {G : Type*} [Group G]

/-- Prepend one element to an indexed generating tuple. -/
def prepend {t : ℕ} (g : G) (x : Fin t → G) : Fin (t + 1) → G :=
  Fin.cases g x

theorem mem_closure_prepend {t : ℕ} (g : G) (x : Fin t → G) :
    g ∈ Subgroup.closure (Set.range (prepend g x)) := by
  exact Subgroup.subset_closure ⟨0, by simp [prepend]⟩

theorem closure_le_closure_prepend {t : ℕ} (g : G) (x : Fin t → G) :
    Subgroup.closure (Set.range x) ≤
      Subgroup.closure (Set.range (prepend g x)) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  exact Subgroup.subset_closure ⟨i.succ, by simp [prepend]⟩

theorem closure_prepend_le {t : ℕ} (H : Subgroup G) (g : G) (x : Fin t → G)
    (hg : g ∈ H) (hx : Subgroup.closure (Set.range x) ≤ H) :
    Subgroup.closure (Set.range (prepend g x)) ≤ H := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ ?_ i
  · simpa [prepend] using hg
  · intro j
    simpa [prepend] using hx (Subgroup.subset_closure ⟨j, rfl⟩)

/-- Adding an identity gives an exact longer tuple with the same closure. -/
theorem closure_prepend_one_eq {t : ℕ} (x : Fin t → G) :
    Subgroup.closure (Set.range (prepend 1 x)) =
      Subgroup.closure (Set.range x) := by
  apply le_antisymm
  · exact closure_prepend_le _ 1 x
      (Subgroup.closure (Set.range x)).one_mem le_rfl
  · exact closure_le_closure_prepend 1 x

/-- At-most-length tuples can be padded to the prescribed exact length. -/
theorem exists_padding {j t : ℕ} (hjt : j ≤ t) (x : Fin j → G) :
    ∃ y : Fin t → G,
      Subgroup.closure (Set.range y) = Subgroup.closure (Set.range x) := by
  induction t, hjt using Nat.le_induction with
  | base => exact ⟨x, rfl⟩
  | succ k hk ih =>
      obtain ⟨y, hy⟩ := ih
      exact ⟨prepend 1 y, (closure_prepend_one_eq y).trans hy⟩

private theorem exists_mem_not_mem_of_ne (K H : Subgroup G)
    (hKH : K ≤ H) (hne : K ≠ H) : ∃ g ∈ H, g ∉ K := by
  classical
  by_contra h
  apply hne
  apply le_antisymm hKH
  intro g hg
  by_contra hgK
  exact h ⟨g, hg, hgK⟩

end Tuples

section Finite

variable {G : Type*} [Group G] [Finite G]

private theorem one_le_card_subgroup (H : Subgroup G) : 1 ≤ Nat.card H := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  have hpos' : 0 < Nat.card H := by
    simpa only [Nat.card_eq_fintype_card] using hpos
  omega

/-- A proper subgroup and one of its distinct left cosets give two disjoint
copies of it inside any subgroup containing both. -/
theorem two_mul_card_le_of_mem_not_mem (K L : Subgroup G) (hKL : K ≤ L)
    (g : G) (hgL : g ∈ L) (hgK : g ∉ K) :
    2 * Nat.card K ≤ Nat.card L := by
  classical
  let code : Fin 2 × K → L := fun p =>
    if p.1 = 0 then
      ⟨(p.2 : G), hKL p.2.2⟩
    else
      ⟨g * (p.2 : G), L.mul_mem hgL (hKL p.2.2)⟩
  have hcode : Function.Injective code := by
    rintro ⟨i, a⟩ ⟨j, b⟩ heq
    have hvalue := congrArg (fun z : L => (z : G)) heq
    fin_cases i <;> fin_cases j
    · have hab : a = b := Subtype.ext (by simpa [code] using hvalue)
      cases hab
      rfl
    · have hab : (a : G) = g * (b : G) := by
        simpa [code] using hvalue
      exfalso
      apply hgK
      have hmem : (a : G) * (b : G)⁻¹ ∈ K :=
        K.mul_mem a.2 (K.inv_mem b.2)
      rw [hab] at hmem
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using hmem
    · have hab : g * (a : G) = (b : G) := by
        simpa [code] using hvalue
      exfalso
      apply hgK
      have hmem : (b : G) * (a : G)⁻¹ ∈ K :=
        K.mul_mem b.2 (K.inv_mem a.2)
      rw [← hab] at hmem
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using hmem
    · have hab : g * (a : G) = g * (b : G) := by
        simpa [code] using hvalue
      have hab' : a = b := Subtype.ext (mul_left_cancel hab)
      cases hab'
      rfl
  simpa only [Nat.card_prod, Nat.card_fin] using
    (Nat.card_le_card_of_injective code hcode)

/-- After `t` greedy choices, either the tuple already generates `H`, or
its generated subgroup has order at least `2^t`.  Once generation is
complete, further choices are identities. -/
theorem exists_tuple_with_order_growth (H : Subgroup G) (t : ℕ) :
    ∃ x : Fin t → G, Subgroup.closure (Set.range x) ≤ H ∧
      (Subgroup.closure (Set.range x) = H ∨
        2 ^ t ≤ Nat.card (Subgroup.closure (Set.range x))) := by
  classical
  induction t with
  | zero =>
      let x : Fin 0 → G := Fin.elim0
      refine ⟨x, ?_, Or.inr ?_⟩
      · apply (Subgroup.closure_le _).mpr
        rintro _ ⟨i, rfl⟩
        exact Fin.elim0 i
      · simpa only [pow_zero] using
          one_le_card_subgroup (Subgroup.closure (Set.range x))
  | succ t ih =>
      obtain ⟨x, hxle, hxgrowth⟩ := ih
      let K : Subgroup G := Subgroup.closure (Set.range x)
      have hKH : K ≤ H := hxle
      by_cases hKH_eq : K = H
      · refine ⟨prepend 1 x, ?_, Or.inl ?_⟩
        · exact closure_prepend_le H 1 x H.one_mem hxle
        · exact (closure_prepend_one_eq x).trans hKH_eq
      · obtain ⟨g, hgH, hgK⟩ := exists_mem_not_mem_of_ne K H hKH hKH_eq
        have hsize : 2 ^ t ≤ Nat.card K := hxgrowth.resolve_left hKH_eq
        let y : Fin (t + 1) → G := prepend g x
        let L : Subgroup G := Subgroup.closure (Set.range y)
        have hKL : K ≤ L := closure_le_closure_prepend g x
        have hgL : g ∈ L := mem_closure_prepend g x
        refine ⟨y, ?_, Or.inr ?_⟩
        · exact closure_prepend_le H g x hgH hxle
        · calc
            2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
            _ ≤ 2 * Nat.card K := Nat.mul_le_mul_left 2 hsize
            _ ≤ Nat.card L := two_mul_card_le_of_mem_not_mem K L hKL g hgL hgK

/-- The sharper subgroup-specific form of the order-to-generators bound. -/
theorem subgroup_exists_generating_tuple_of_card_le (H : Subgroup G) (t : ℕ)
    (hcard : Nat.card H ≤ 2 ^ t) :
    ∃ x : Fin t → G, Subgroup.closure (Set.range x) = H := by
  classical
  obtain ⟨x, hxle, hxgrowth⟩ := exists_tuple_with_order_growth H t
  by_cases hgen : Subgroup.closure (Set.range x) = H
  · exact ⟨x, hgen⟩
  · have hsize : 2 ^ t ≤ Nat.card (Subgroup.closure (Set.range x)) :=
      hxgrowth.resolve_left hgen
    obtain ⟨g, hgH, hgK⟩ :=
      exists_mem_not_mem_of_ne (Subgroup.closure (Set.range x)) H hxle hgen
    have hdouble : 2 * Nat.card (Subgroup.closure (Set.range x)) ≤ Nat.card H :=
      two_mul_card_le_of_mem_not_mem _ H hxle g hgH hgK
    have hgrowth : 2 * 2 ^ t ≤ Nat.card H :=
      (Nat.mul_le_mul_left 2 hsize).trans hdouble
    have hpositive : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    exfalso
    omega

/-- An order bound for `G` gives an exact-length generating tuple for every
subgroup of `G`, including the trivial group and `t = 0`. -/
theorem every_subgroup_generated_by_tuple (t : ℕ) (hG : Nat.card G ≤ 2 ^ t) :
    ∀ H : Subgroup G, ∃ x : Fin t → G,
      Subgroup.closure (Set.range x) = H := by
  intro H
  apply subgroup_exists_generating_tuple_of_card_le H t
  have hH : Nat.card H ≤ Nat.card G :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact hH.trans hG

/-- Count subgroups by the exact-length tuples generating them. -/
theorem card_subgroup_le_pow_of_card_le (t : ℕ) (hG : Nat.card G ≤ 2 ^ t) :
    Nat.card (Subgroup G) ≤ (Nat.card G) ^ t := by
  let generate : (Fin t → G) → Subgroup G :=
    fun x => Subgroup.closure (Set.range x)
  have hgenerate : Function.Surjective generate := by
    intro H
    exact every_subgroup_generated_by_tuple t hG H
  simpa only [Nat.card_fun, Nat.card_fin] using
    (Nat.card_le_card_of_surjective generate hgenerate)

end Finite

end FiniteGroupGeneratorBound

/- End exact body: FiniteGroupGeneratorBound.lean. -/

/- Begin exact body: CoarseContainerArithmetic.lean; SHA-256 bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652. -/









namespace CoarseContainerArithmetic

/-- Above six, the fourth power grows by a factor at most two per step. -/
theorem fourth_succ_le_twice (m : ℕ) (hm : 6 ≤ m) :
    (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
  let u := m - 6
  have hm_eq : m = u + 6 := by
    dsimp [u]
    omega
  rw [hm_eq]
  calc
    (u + 6 + 1) ^ 4 ≤ (u + 6 + 1) ^ 4 +
        (u ^ 4 + 20 * u ^ 3 + 138 * u ^ 2 + 356 * u + 191) :=
      Nat.le_add_right _ _
    _ = 2 * (u + 6) ^ 4 := by ring

/-- The discrete estimate used to count subgroups of an affine factor. -/
theorem fourth_le_64_mul_two_pow_pred (m : ℕ) (hm : 1 ≤ m) :
    m ^ 4 ≤ 64 * 2 ^ (m - 1) := by
  revert hm
  induction m with
  | zero =>
      intro hm
      omega
  | succ m ih =>
      intro hm
      change (m + 1) ^ 4 ≤ 64 * 2 ^ m
      by_cases hsmall : m ≤ 5
      · interval_cases m <;> decide +kernel
      · have hm6 : 6 ≤ m := by omega
        have hprev : m ^ 4 ≤ 64 * 2 ^ (m - 1) := ih (by omega)
        calc
          (m + 1) ^ 4 ≤ 2 * m ^ 4 := fourth_succ_le_twice m hm6
          _ ≤ 2 * (64 * 2 ^ (m - 1)) := Nat.mul_le_mul_left 2 hprev
          _ = 64 * 2 ^ ((m - 1) + 1) := by
            rw [pow_succ]
            ring
          _ = 64 * 2 ^ m := by
            rw [show m - 1 + 1 = m by omega]

/-- Two integers at least two have sum at most their product. -/
theorem add_le_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b := by
  let u := a - 2
  let v := b - 2
  have ha_eq : a = u + 2 := by
    dsimp [u]
    omega
  have hb_eq : b = v + 2 := by
    dsimp [v]
    omega
  rw [ha_eq, hb_eq]
  calc
    (u + 2) + (v + 2) ≤ (u + 2) + (v + 2) + (u * v + u + v) :=
      Nat.le_add_right _ _
    _ = (u + 2) * (v + 2) := by ring

/-- A degree chain has sum at most product. The empty chain is included. -/
theorem list_sum_le_prod_of_two_le (l : List ℕ)
    (hl : ∀ a ∈ l, 2 ≤ a) : l.sum ≤ l.prod := by
  revert hl
  induction l with
  | nil =>
      intro hl
      simp
  | cons a l ih =>
      intro hl
      have ha : 2 ≤ a := hl a (by simp)
      have htail : ∀ b ∈ l, 2 ≤ b := by
        intro b hb
        exact hl b (by simp only [List.mem_cons]; exact Or.inr hb)
      have ihl : l.sum ≤ l.prod := ih htail
      cases l with
      | nil => simp
      | cons b t =>
          have hb : 2 ≤ b := htail b (by simp)
          have hsum : 2 ≤ (b :: t).sum := by
            simp only [List.sum_cons]
            omega
          have hprod : 2 ≤ (b :: t).prod := hsum.trans ihl
          calc
            (a :: b :: t).sum = a + (b :: t).sum := by
              simp only [List.sum_cons]
            _ ≤ a + (b :: t).prod := Nat.add_le_add_left ihl a
            _ ≤ a * (b :: t).prod := add_le_mul_of_two_le a _ ha hprod
            _ = (a :: b :: t).prod := by
              simp only [List.prod_cons]

/-- The purely natural exponent chain after bounding the fourth power. -/
theorem pow_sq_le_two_pow_of_fourth_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hfourth : m ^ 4 ≤ 64 * q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) := by
  calc
    M ^ (m ^ 2) ≤ (2 ^ (m ^ 2)) ^ (m ^ 2) :=
      Nat.pow_le_pow_left hM _
    _ = 2 ^ (m ^ 4) := by
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ 2 ^ (64 * q) := Nat.pow_le_pow_right (by omega) hfourth

/-- The affine-factor counting estimate from a dyadic lower bound for q. -/
theorem pow_sq_le_two_pow_of_dyadic_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hm : 1 ≤ m)
    (hq : 2 ^ (m - 1) ≤ q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) := by
  apply pow_sq_le_two_pow_of_fourth_bound M m q hM
  exact (fourth_le_64_mul_two_pow_pred m hm).trans
    (Nat.mul_le_mul_left 64 hq)

end CoarseContainerArithmetic

/- End exact body: CoarseContainerArithmetic.lean. -/

/- Begin exact body: LinearAutomorphismCardinality.lean; SHA-256 f90aa43de639418ce8dedf5e0d85865c090302c07246caf3398d4452806b53a1. -/









namespace LinearAutomorphismCardinality

universe u v

variable {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V]

/-- Forgetting linear structure embeds the automorphism type into all functions.
This bound only needs the underlying vector space to be a finite type. -/
theorem card_linearEquiv_le_card_fun [Finite V] :
    Nat.card (V ≃ₗ[F] V) ≤ (Nat.card V) ^ (Nat.card V) := by
  have h : Nat.card (V ≃ₗ[F] V) ≤ Nat.card (V → V) :=
    Nat.card_le_card_of_injective DFunLike.coe DFunLike.coe_injective
  simpa only [Nat.card_fun] using h

/-- The two field elements zero and one give the required cardinal lower bound. -/
theorem two_le_card_field [Finite F] : 2 ≤ Nat.card F := by
  let pair : Bool → F := fun b => if b then 1 else 0
  have hpair : Function.Injective pair := by
    intro a b h
    cases a <;> cases b <;> simp_all [pair]
  have h : Nat.card Bool ≤ Nat.card F :=
    Nat.card_le_card_of_injective pair hpair
  have htwo : Nat.card Bool = 2 := by
    norm_num [Nat.card_eq_fintype_card]
  simpa only [htwo] using h

section FiniteField

variable [Finite F] [Finite V] [FiniteDimensional F V]

/-- A linear endomorphism is specified by a square matrix in any basis. -/
theorem card_linearMap_eq_pow_finrank_sq :
    Nat.card (V →ₗ[F] V) =
      (Nat.card F) ^ (Module.finrank F V * Module.finrank F V) := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype V := Fintype.ofFinite V
  letI : Finite (V →ₗ[F] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI : Fintype (V →ₗ[F] V) := Fintype.ofFinite _
  have h : Fintype.card (V →ₗ[F] V) =
      (Fintype.card F) ^ Module.finrank F (V →ₗ[F] V) :=
    Module.card_eq_pow_finrank
  rw [Module.finrank_linearMap] at h
  simpa only [Nat.card_eq_fintype_card] using h

/-- The invertible linear maps inject into all linear maps. -/
theorem card_linearEquiv_le_pow_finrank_sq :
    Nat.card (V ≃ₗ[F] V) ≤
      (Nat.card F) ^ (Module.finrank F V * Module.finrank F V) := by
  letI : Finite (V →ₗ[F] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let forget : (V ≃ₗ[F] V) → (V →ₗ[F] V) := fun e => e.toLinearMap
  have hforget : Function.Injective forget := by
    intro e f h
    apply DFunLike.coe_injective
    funext x
    exact congrArg (fun L : V →ₗ[F] V => L x) h
  exact (Nat.card_le_card_of_injective forget hforget).trans
    (le_of_eq (card_linearMap_eq_pow_finrank_sq (F := F) (V := V)))

end FiniteField

/-- An upper dyadic bound for `p^d`, with `p` at least two, bounds `d`. -/
theorem exponent_le_of_pow_le_two_pow (p d m : ℕ)
    (hp : 2 ≤ p) (hupper : p ^ d ≤ 2 ^ m) : d ≤ m := by
  by_contra hnot
  have hmd : m + 1 ≤ d := by omega
  have hbad : 2 ^ (m + 1) ≤ 2 ^ m :=
    (Nat.pow_le_pow_right (by omega) hmd).trans
      ((Nat.pow_le_pow_left hp d).trans hupper)
  have hpositive : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ] at hbad
  omega

/-- Every positive natural number has a dyadic bracket with a positive index.
The choice `m = 1` also covers `q = 1`. -/
theorem exists_dyadic_bracket (q : ℕ) (hq : 1 ≤ q) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 ^ (m - 1) ≤ q ∧ q ≤ 2 ^ m := by
  have hsucc : ∀ k : ℕ,
      ∃ m : ℕ, 1 ≤ m ∧ 2 ^ (m - 1) ≤ k + 1 ∧ k + 1 ≤ 2 ^ m := by
    intro k
    induction k with
    | zero =>
        refine ⟨1, by omega, ?_, ?_⟩ <;> norm_num
    | succ k ih =>
        obtain ⟨m, hm, hlower, hupper⟩ := ih
        by_cases hnext : k + 1 + 1 ≤ 2 ^ m
        · refine ⟨m, hm, ?_, ?_⟩ <;> omega
        · have heq : k + 1 = 2 ^ m := by omega
          refine ⟨m + 1, by omega, ?_, ?_⟩
          · have hexponent : m + 1 - 1 = m := by omega
            rw [hexponent]
            omega
          · rw [pow_succ]
            have hpositive : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            omega
  obtain ⟨m, hm, hlower, hupper⟩ := hsucc (q - 1)
  exact ⟨m, hm, by omega, by omega⟩

/-- The square-matrix bound in the dyadic form used by subgroup counting.
The field cardinal and the dimension are supplied as exact equalities. -/
theorem card_linearEquiv_le_two_pow_sq
    [Finite F] [Finite V] [FiniteDimensional F V]
    (p d m : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d)
    (hp : 2 ≤ p) (hupper : p ^ d ≤ 2 ^ m) :
    Nat.card (V ≃ₗ[F] V) ≤ 2 ^ (m ^ 2) := by
  have hdm : d ≤ m := exponent_le_of_pow_le_two_pow p d m hp hupper
  calc
    Nat.card (V ≃ₗ[F] V) ≤ p ^ (d * d) := by
      simpa only [hF, hd] using
        (card_linearEquiv_le_pow_finrank_sq (F := F) (V := V))
    _ = (p ^ d) ^ d := by rw [pow_mul]
    _ ≤ (2 ^ m) ^ d := Nat.pow_le_pow_left hupper d
    _ = 2 ^ (m * d) := by rw [pow_mul]
    _ ≤ 2 ^ (m * m) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left m hdm)
    _ = 2 ^ (m ^ 2) := by rw [pow_two]

end LinearAutomorphismCardinality

/- End exact body: LinearAutomorphismCardinality.lean. -/

namespace LinearAutomorphismSubgroupBound

universe u v

variable {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V]
variable [Finite F] [Finite V] [FiniteDimensional F V]

/-- Compose the matrix, tuple-counting, and quartic estimates with an explicit
dyadic bracket. No subgroup-counting inequality is a premise. -/
theorem card_subgroup_linearEquiv_le_of_dyadic
    (p d m : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d)
    (hm : 1 ≤ m) (hlower : 2 ^ (m - 1) ≤ p ^ d)
    (hupper : p ^ d ≤ 2 ^ m) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2 ^ (64 * p ^ d) := by
  letI : Finite (V ≃ₗ[F] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hp : 2 ≤ p := by
    simpa only [hF] using
      (LinearAutomorphismCardinality.two_le_card_field (F := F))
  have horder : Nat.card (V ≃ₗ[F] V) ≤ 2 ^ (m ^ 2) :=
    LinearAutomorphismCardinality.card_linearEquiv_le_two_pow_sq
      (F := F) (V := V) p d m hF hd hp hupper
  have hsubgroups : Nat.card (Subgroup (V ≃ₗ[F] V)) ≤
      (Nat.card (V ≃ₗ[F] V)) ^ (m ^ 2) :=
    FiniteGroupGeneratorBound.card_subgroup_le_pow_of_card_le
      (G := V ≃ₗ[F] V) (m ^ 2) horder
  exact hsubgroups.trans
    (CoarseContainerArithmetic.pow_sq_le_two_pow_of_dyadic_bound
      (Nat.card (V ≃ₗ[F] V)) m (p ^ d) horder hm hlower)

/-- The elementary `2^(64*p^d)` bound under exact field-cardinality and
dimension premises. This includes dimension zero. -/
theorem card_subgroup_linearEquiv_le_of_card_eq
    (p d : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2 ^ (64 * p ^ d) := by
  have hp : 2 ≤ p := by
    simpa only [hF] using
      (LinearAutomorphismCardinality.two_le_card_field (F := F))
  have hpositive : 0 < p ^ d := pow_pos (by omega) d
  obtain ⟨m, hm, hlower, hupper⟩ :=
    LinearAutomorphismCardinality.exists_dyadic_bracket (p ^ d) (by omega)
  exact card_subgroup_linearEquiv_le_of_dyadic
    (F := F) (V := V) p d m hF hd hm hlower hupper

/-- The same bound with the field cardinal and dimension written canonically. -/
theorem card_subgroup_linearEquiv_le :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤
      2 ^ (64 * (Nat.card F) ^ (Module.finrank F V)) := by
  exact card_subgroup_linearEquiv_le_of_card_eq
    (F := F) (V := V) (Nat.card F) (Module.finrank F V) rfl rfl

end LinearAutomorphismSubgroupBound










namespace FiniteDependentFamilyCount

universe u v w

/-- A tuple with one choice from each degree-indexed factor family. -/
def Choices (A : ℕ → Type u) : List ℕ → Type u
  | [] => PUnit
  | q :: l => A q × Choices A l

theorem choices_finite (A : ℕ → Type u) [∀ q, Finite (A q)] (l : List ℕ) :
    Finite (Choices A l) := by
  induction l with
  | nil =>
      change Finite PUnit
      infer_instance
  | cons q l ih =>
      let _ : Finite (Choices A l) := ih
      change Finite (A q × Choices A l)
      infer_instance

/-- Multiplying the individual factor counts adds their degree exponents. -/
theorem card_choices_le (A : ℕ → Type u) [∀ q, Finite (A q)] (c : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (l : List ℕ) (hl : ∀ q ∈ l, 2 ≤ q) :
    Nat.card (Choices A l) ≤ 2 ^ (c * l.sum) := by
  revert hl
  induction l with
  | nil =>
      intro hl
      simp [Choices]
  | cons q l ih =>
      intro hl
      have hq : 2 ≤ q := hl q (by simp)
      have htail : ∀ a ∈ l, 2 ≤ a := by
        intro a ha
        exact hl a (by simp only [List.mem_cons]; exact Or.inr ha)
      have hrest := ih htail
      calc
        Nat.card (Choices A (q :: l)) =
            Nat.card (A q) * Nat.card (Choices A l) := by
          simp only [Choices, Nat.card_prod]
        _ ≤ 2 ^ (c * q) * 2 ^ (c * l.sum) := Nat.mul_le_mul (hA q hq) hrest
        _ = 2 ^ (c * (q :: l).sum) := by
          rw [← pow_add, List.sum_cons, Nat.mul_add]

/-- A finite dependent sum with uniformly bounded fibers injects into the
index type times `Fin M`. No uniform choice of fiber identifications is assumed. -/
theorem card_sigma_le_const (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] (M : ℕ)
    (hβ : ∀ i, Nat.card (β i) ≤ M) :
    Nat.card (Sigma β) ≤ Nat.card ι * M := by
  classical
  let _ : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite (β i)
  have hsize (i : ι) : Fintype.card (β i) ≤ M := by
    simpa only [Nat.card_eq_fintype_card] using hβ i
  let encode (i : ι) (b : β i) : Fin M :=
    ⟨(Fintype.equivFin (β i) b).val,
      Nat.lt_of_lt_of_le (Fintype.equivFin (β i) b).isLt (hsize i)⟩
  let code : Sigma β → ι × Fin M := fun x => (x.1, encode x.1 x.2)
  have hcode : Function.Injective code := by
    rintro ⟨i, b⟩ ⟨j, d⟩ heq
    have hij : i = j := congrArg Prod.fst heq
    subst j
    have hbd : b = d := by
      apply (Fintype.equivFin (β i)).injective
      apply Fin.ext
      have hval := congrArg (fun z : ι × Fin M => z.2.val) heq
      exact hval
    subst d
    rfl
  simpa only [Nat.card_prod, Nat.card_fin] using
    (Nat.card_le_card_of_injective code hcode)

/-- At most `2^n` degree lists, each with degree sum at most `n`, and
factor-family bounds `2^(c*q)` give at most `2^((c+1)*n)` actual choice tuples. -/
theorem card_indexed_choices_le (ι : Type u) (A : ℕ → Type v)
    [Finite ι] [∀ q, Finite (A q)] (l : ι → List ℕ) (c n : ℕ)
    (hι : Nat.card ι ≤ 2 ^ n)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (hpos : ∀ i q, q ∈ l i → 2 ≤ q)
    (hsum : ∀ i, (l i).sum ≤ n) :
    Nat.card (Σ i : ι, Choices A (l i)) ≤ 2 ^ ((c + 1) * n) := by
  let _ : ∀ i, Finite (Choices A (l i)) := fun i => choices_finite A (l i)
  have hfiber (i : ι) : Nat.card (Choices A (l i)) ≤ 2 ^ (c * n) := by
    calc
      _ ≤ 2 ^ (c * (l i).sum) := card_choices_le A c hA (l i) (hpos i)
      _ ≤ 2 ^ (c * n) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left c (hsum i))
  calc
    Nat.card (Σ i : ι, Choices A (l i)) ≤ Nat.card ι * 2 ^ (c * n) :=
      card_sigma_le_const ι (fun i => Choices A (l i)) (2 ^ (c * n)) hfiber
    _ ≤ 2 ^ n * 2 ^ (c * n) := Nat.mul_le_mul_right _ hι
    _ = 2 ^ ((c + 1) * n) := by
      rw [← pow_add]
      congr 1
      ring

/-- Passing from the choice tuples to their canonical image cannot increase
the cardinality, even when different tuples build the same container. -/
theorem card_range_le (D : Type u) (T : Type v) [Finite D] (build : D → T) :
    Nat.card (Set.range build) ≤ Nat.card D := by
  let onto : D → Set.range build := fun d => ⟨build d, ⟨d, rfl⟩⟩
  have honto : Function.Surjective onto := by
    rintro ⟨t, d, hd⟩
    exact ⟨d, Subtype.ext hd⟩
  let _ : Finite (Set.range build) := Finite.of_surjective onto honto
  exact Nat.card_le_card_of_surjective onto honto

/-- The complete numerical bound for any canonical construction from the
indexed factor choices. This does not assume the image-cardinality conclusion. -/
theorem card_constructed_family_le (ι : Type u) (A : ℕ → Type v) (T : Type w)
    [Finite ι] [∀ q, Finite (A q)] (l : ι → List ℕ) (c n : ℕ)
    (hι : Nat.card ι ≤ 2 ^ n)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (hpos : ∀ i q, q ∈ l i → 2 ≤ q)
    (hsum : ∀ i, (l i).sum ≤ n)
    (build : (Σ i : ι, Choices A (l i)) → T) :
    Nat.card (Set.range build) ≤ 2 ^ ((c + 1) * n) := by
  let _ : ∀ i, Finite (Choices A (l i)) := fun i => choices_finite A (l i)
  exact (card_range_le (Σ i : ι, Choices A (l i)) T build).trans
    (card_indexed_choices_le ι A l c n hι hA hpos hsum)

end FiniteDependentFamilyCount








namespace CanonicalAffineFamily

open TranslationNormalizerAffine

open scoped Classical

abbrev Data := PrimePowerPresentation.Data
abbrev Presentation (n : ℕ) := {a : Data // PrimePowerPresentation.degree a = n}
abbrev Vector (a : Data) := Fin a.1.2 → ZMod a.1.1
abbrev Linear (a : Data) := Vector a ≃ₗ[ZMod a.1.1] Vector a
abbrev LinearFamily (a : Data) := {H : Subgroup (Linear a) // Group.IsSolvable H}
abbrev Index (n : ℕ) := Σ a : Presentation n, LinearFamily a.1

instance presentation_subsingleton (n : ℕ) : Subsingleton (Presentation n) :=
  PrimePowerPresentation.presentation_subsingleton n

instance presentation_finite (n : ℕ) : Finite (Presentation n) := inferInstance

instance vector_finite (a : Data) : Finite (Vector a) := by
  letI : Fact a.1.1.Prime := ⟨a.2.1⟩
  change Finite (Fin a.1.2 → ZMod a.1.1)
  infer_instance

instance linear_finite (a : Data) : Finite (Linear a) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

instance linear_family_finite (a : Data) : Finite (LinearFamily a) := inferInstance
instance index_finite (n : ℕ) : Finite (Index n) := inferInstance

theorem vector_card (a : Data) : Nat.card (Vector a) = PrimePowerPresentation.degree a := by
  letI : Fact a.1.1.Prime := ⟨a.2.1⟩
  change Nat.card (Fin a.1.2 → ZMod a.1.1) = a.1.1 ^ a.1.2
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

/-- There is at most one positive prime-power presentation at any degree. -/
theorem card_presentations_le_one (n : ℕ) : Nat.card (Presentation n) ≤ 1 := by
  have hinj : Function.Injective (fun _ : Presentation n => (PUnit.unit : PUnit)) := by
    intro a b _
    exact Subsingleton.elim a b
  simpa using Nat.card_le_card_of_injective _ hinj

theorem card_linear_family_le (a : Data) :
    Nat.card (LinearFamily a) ≤ 2 ^ (64 * PrimePowerPresentation.degree a) := by
  letI : Fact a.1.1.Prime := ⟨a.2.1⟩
  letI : FiniteDimensional (ZMod a.1.1) (Vector a) := inferInstance
  letI : Fintype (Vector a) := Fintype.ofFinite _
  have hcard : Nat.card (Vector a) =
      (Nat.card (ZMod a.1.1)) ^ Module.finrank (ZMod a.1.1) (Vector a) := by
    simpa only [Nat.card_eq_fintype_card] using
      (Module.card_eq_pow_finrank (K := ZMod a.1.1) (V := Vector a))
  have hdegree : (Nat.card (ZMod a.1.1)) ^ Module.finrank (ZMod a.1.1) (Vector a) =
      PrimePowerPresentation.degree a := hcard.symm.trans (vector_card a)
  have hbound := LinearAutomorphismSubgroupBound.card_subgroup_linearEquiv_le
    (F := ZMod a.1.1) (V := Vector a)
  calc
    Nat.card (LinearFamily a) ≤ Nat.card (Subgroup (Linear a)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ 2 ^ (64 * PrimePowerPresentation.degree a) := by
      simpa only [hdegree] using hbound

theorem card_index_le (n : ℕ) : Nat.card (Index n) ≤ 2 ^ (64 * n) := by
  have hfiber (a : Presentation n) : Nat.card (LinearFamily a.1) ≤ 2 ^ (64 * n) := by
    simpa only [a.2] using card_linear_family_le a.1
  calc
    Nat.card (Index n) ≤ Nat.card (Presentation n) * 2 ^ (64 * n) :=
      FiniteDependentFamilyCount.card_sigma_le_const
        (Presentation n) (fun a => LinearFamily a.1) (2 ^ (64 * n)) hfiber
    _ ≤ 1 * 2 ^ (64 * n) := Nat.mul_le_mul_right _ (card_presentations_le_one n)
    _ = 2 ^ (64 * n) := one_mul _

/-- Fix one labelling of the standard vector space, without indexing by labels. -/
noncomputable def label {n : ℕ} (a : Presentation n) : Vector a.1 ≃ Fin n := by
  letI : Fintype (Vector a.1) := Fintype.ofFinite _
  have hcard : Fintype.card (Vector a.1) = n := by
    simpa only [Nat.card_eq_fintype_card] using (vector_card a.1).trans a.2
  exact Fintype.equivFinOfCardEq hcard

noncomputable def container (n : ℕ) (i : Index n) : Subgroup (Equiv.Perm (Fin n)) := by
  letI : Fact i.1.1.1.1.Prime := ⟨i.1.1.2.1⟩
  exact (AffineContainer.affineSubgroup i.2.1).map
    (inCoordinatesHom (label i.1).symm)

def family (n : ℕ) : Set (Subgroup (Equiv.Perm (Fin n))) := Set.range (container n)

theorem card_family_le (n : ℕ) : Nat.card (family n) ≤ 2 ^ (64 * n) := by
  exact (FiniteDependentFamilyCount.card_range_le
    (Index n) (Subgroup (Equiv.Perm (Fin n))) (container n)).trans (card_index_le n)

section MapSolvability

variable {G K : Type*} [Group G] [Group K]

def mapOnto (H : Subgroup G) (f : G →* K) : H →* H.map f where
  toFun h := ⟨f h.1, ⟨h.1, h.2, rfl⟩⟩
  map_one' := Subtype.ext f.map_one
  map_mul' x y := Subtype.ext (f.map_mul x.1 y.1)

theorem mapOnto_surjective (H : Subgroup G) (f : G →* K) :
    Function.Surjective (mapOnto H f) := by
  rintro ⟨x, y, hy, hyx⟩
  exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

theorem subgroup_map_isSolvable (H : Subgroup G) (f : G →* K)
    [Group.IsSolvable H] : Group.IsSolvable (H.map f) :=
  Group.isSolvable_of_surjective (mapOnto_surjective H f)

end MapSolvability

theorem container_isSolvable (n : ℕ) (i : Index n) : Group.IsSolvable (container n i) := by
  letI : Fact i.1.1.1.1.Prime := ⟨i.1.1.2.1⟩
  letI : Group.IsSolvable i.2.1 := i.2.2
  letI : Group.IsSolvable (AffineContainer.affineSubgroup i.2.1) :=
    AffineContainer.affineSubgroup_isSolvable i.2.1
  exact subgroup_map_isSolvable (AffineContainer.affineSubgroup i.2.1)
    (inCoordinatesHom (label i.1).symm)

theorem container_transitive (n : ℕ) (i : Index n) :
    ∀ x y : Fin n, ∃ g : container n i, (g : Equiv.Perm (Fin n)) x = y := by
  letI : Fact i.1.1.1.1.Prime := ⟨i.1.1.2.1⟩
  intro x y
  obtain ⟨g, hg⟩ := AffineContainer.affineSubgroup_transitive i.2.1
    ((label i.1).symm x) ((label i.1).symm y)
  refine ⟨⟨inCoordinatesHom (label i.1).symm g.1, ⟨g.1, g.2, rfl⟩⟩, ?_⟩
  change label i.1 (g.1 ((label i.1).symm x)) = y
  rw [hg, (label i.1).apply_symm_apply]

/-- Every finite nontrivial primitive soluble permutation action is contained,
in one final coordinate system, in a member of the canonical degree family. -/
theorem covers_primitive
    {α : Type*} [Fintype α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (hprim : PrimitiveSolubleAction.IsPrimitive D) (x₀ : α)
    (n : ℕ) (hn : Fintype.card α = n) :
    ∃ (i : Index n) (e : Fin n ≃ α),
      ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ container n i := by
  obtain ⟨p, hp, d, E, A, hd, hcard, hE, hinj, hsolv, hformula⟩ :=
    StandardAffineCoordinates.primitive_soluble_standard_model D hprim x₀
  letI : Fact p.Prime := hp
  let a : Data := ⟨(p, d), hp.out, by omega⟩
  have ha : PrimePowerPresentation.degree a = n := hcard.symm.trans hn
  let t : Presentation n := ⟨a, ha⟩
  let i : Index n := ⟨t, ⟨A.range, hsolv⟩⟩
  let e : Fin n ≃ α := (label t).symm.trans E
  refine ⟨i, e, ?_⟩
  intro g
  have hstd : inCoordinates E (g : Equiv.Perm α) ∈ AffineContainer.affineSubgroup A.range := by
    apply (AffineContainer.mem_affineSubgroup_iff A.range _).mpr
    refine ⟨E.symm ((g : Equiv.Perm α) x₀), A g, ⟨g, rfl⟩, ?_⟩
    intro x
    exact hformula g x
  change inCoordinates e (g : Equiv.Perm α) ∈
    (AffineContainer.affineSubgroup A.range).map (inCoordinatesHom (label t).symm)
  refine ⟨inCoordinates E (g : Equiv.Perm α), hstd, ?_⟩
  ext x
  rfl

/-- The canonical family itself consists of soluble transitive groups. -/
theorem family_properties (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (hH : H ∈ family n) :
    Group.IsSolvable H ∧
      (∀ x y : Fin n, ∃ g : H, (g : Equiv.Perm (Fin n)) x = y) := by
  obtain ⟨i, rfl⟩ := hH
  exact ⟨container_isSolvable n i, container_transitive n i⟩

end CanonicalAffineFamily










namespace ConcreteWreathAction

section Action

variable {α β : Type*}
variable (P : Subgroup (Equiv.Perm α)) (Q : Subgroup (Equiv.Perm β))

/-- An input-block-indexed local permutation family and a top permutation. -/
def action (p : β → P) (q : Q) : Equiv.Perm (α × β) where
  toFun z := (((p z.2 : P) : Equiv.Perm α) z.1, (q : Equiv.Perm β) z.2)
  invFun z :=
    (((p ((q : Equiv.Perm β).symm z.2) : Equiv.Perm α).symm) z.1,
      (q : Equiv.Perm β).symm z.2)
  left_inv z := by
    rcases z with ⟨x, b⟩
    simp
  right_inv z := by
    rcases z with ⟨x, b⟩
    simp

theorem action_apply (p : β → P) (q : Q) (x : α) (b : β) :
    action P Q p q (x, b) =
      (((p b : P) : Equiv.Perm α) x, (q : Equiv.Perm β) b) := rfl

theorem action_one : action P Q (fun _ => 1) 1 = 1 := by
  apply Equiv.ext
  rintro ⟨x, b⟩
  rfl

theorem action_mul (p r : β → P) (q s : Q) :
    action P Q p q * action P Q r s =
      action P Q (fun b => p ((s : Equiv.Perm β) b) * r b) (q * s) := by
  apply Equiv.ext
  rintro ⟨x, b⟩
  rfl

theorem action_inv (p : β → P) (q : Q) :
    (action P Q p q)⁻¹ =
      action P Q (fun b => (p ((q : Equiv.Perm β).symm b))⁻¹) q⁻¹ := by
  apply Equiv.ext
  rintro ⟨x, b⟩
  rfl

theorem action_mul_one (p r : β → P) :
    action P Q p 1 * action P Q r 1 = action P Q (p * r) 1 := by
  apply Equiv.ext
  rintro ⟨x, b⟩
  rfl

/-- The concrete subgroup of permutations with one common local factor P. -/
def wreath : Subgroup (Equiv.Perm (α × β)) where
  carrier := {g | ∃ q : Q, ∃ p : β → P, g = action P Q p q}
  one_mem' := ⟨1, fun _ => 1, (action_one P Q).symm⟩
  mul_mem' := by
    intro g h hg hh
    obtain ⟨q, p, rfl⟩ := hg
    obtain ⟨s, r, rfl⟩ := hh
    exact ⟨q * s, fun b => p ((s : Equiv.Perm β) b) * r b,
      action_mul P Q p r q s⟩
  inv_mem' := by
    intro g hg
    obtain ⟨q, p, rfl⟩ := hg
    exact ⟨q⁻¹, fun b => (p ((q : Equiv.Perm β).symm b))⁻¹,
      action_inv P Q p q⟩

theorem action_mem (p : β → P) (q : Q) : action P Q p q ∈ wreath P Q :=
  ⟨q, p, rfl⟩

/-- A blockwise transporter formula gives actual membership in the subgroup. -/
theorem mem_of_local_components (g : Equiv.Perm (α × β))
    (h : ∃ q : Q, ∀ b : β, ∃ p : P, ∀ x : α,
      g (x, b) = ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)) :
    g ∈ wreath P Q := by
  classical
  obtain ⟨q, hq⟩ := h
  choose p hp using hq
  refine ⟨q, p, ?_⟩
  apply Equiv.ext
  rintro ⟨x, b⟩
  exact hp b x

/-- Local parameters are recoverable without a nonemptiness assumption. -/
theorem base_eq_of_action_eq (p r : β → P) (q s : Q)
    (h : action P Q p q = action P Q r s) : p = r := by
  funext b
  apply Subtype.ext
  apply Equiv.ext
  intro x
  exact congrArg (fun g : Equiv.Perm (α × β) => (g (x, b)).1) h

/-- Recovering the top parameter needs a point in the local action domain. -/
theorem top_eq_of_action_eq [Nonempty α] (p r : β → P) (q s : Q)
    (h : action P Q p q = action P Q r s) : q = s := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  apply Subtype.ext
  apply Equiv.ext
  intro b
  exact congrArg (fun g : Equiv.Perm (α × β) => (g (x₀, b)).2) h

theorem action_parameters_injective [Nonempty α] :
    Function.Injective (fun t : (β → P) × Q => action P Q t.1 t.2) := by
  rintro ⟨p, q⟩ ⟨r, s⟩ h
  exact Prod.ext (base_eq_of_action_eq P Q p r q s h)
    (top_eq_of_action_eq P Q p r q s h)

/-- Transitivity uses a constant local family; it needs no finite index set. -/
theorem wreath_transitive
    (hP : ∀ x y : α, ∃ p : P, (p : Equiv.Perm α) x = y)
    (hQ : ∀ b c : β, ∃ q : Q, (q : Equiv.Perm β) b = c) :
    ∀ u v : α × β, ∃ g : wreath P Q, (g : Equiv.Perm (α × β)) u = v := by
  rintro ⟨x, b⟩ ⟨y, c⟩
  obtain ⟨p, hp⟩ := hP x y
  obtain ⟨q, hq⟩ := hQ b c
  refine ⟨⟨action P Q (fun _ => p) q, action_mem P Q _ q⟩, ?_⟩
  change ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b) = (y, c)
  rw [hp, hq]

noncomputable def chosenTop (g : wreath P Q) : Q :=
  Classical.choose g.2

private theorem exists_base_for_chosenTop (g : wreath P Q) :
    ∃ p : β → P, (g : Equiv.Perm (α × β)) = action P Q p (chosenTop P Q g) :=
  Classical.choose_spec g.2

noncomputable def chosenBase (g : wreath P Q) : β → P :=
  Classical.choose (exists_base_for_chosenTop P Q g)

theorem chosen_representation (g : wreath P Q) :
    (g : Equiv.Perm (α × β)) =
      action P Q (chosenBase P Q g) (chosenTop P Q g) :=
  Classical.choose_spec (exists_base_for_chosenTop P Q g)

private theorem chosenBase_one : chosenBase P Q (1 : wreath P Q) = 1 := by
  apply base_eq_of_action_eq P Q _ _ (chosenTop P Q 1) 1
  exact (chosen_representation P Q 1).symm.trans (action_one P Q).symm

private theorem chosenTop_eq_of_representation [Nonempty α]
    (g : wreath P Q) (p : β → P) (q : Q)
    (h : (g : Equiv.Perm (α × β)) = action P Q p q) :
    chosenTop P Q g = q :=
  top_eq_of_action_eq P Q _ p _ q ((chosen_representation P Q g).symm.trans h)

/-- The genuine quotient-coordinate homomorphism on a nonempty local domain. -/
noncomputable def topProjection [Nonempty α] : wreath P Q →* Q where
  toFun := chosenTop P Q
  map_one' := chosenTop_eq_of_representation P Q 1 (fun _ => 1) 1
    (action_one P Q).symm
  map_mul' g h := by
    apply chosenTop_eq_of_representation P Q (g * h)
      (fun b => chosenBase P Q g ((chosenTop P Q h : Equiv.Perm β) b) * chosenBase P Q h b)
      (chosenTop P Q g * chosenTop P Q h)
    change (g : Equiv.Perm (α × β)) * (h : Equiv.Perm (α × β)) = _
    rw [chosen_representation P Q g, chosen_representation P Q h,
      action_mul]

theorem topProjection_action [Nonempty α] (p : β → P) (q : Q) :
    topProjection P Q ⟨action P Q p q, action_mem P Q p q⟩ = q :=
  chosenTop_eq_of_representation P Q _ p q rfl

theorem topProjection_surjective [Nonempty α] :
    Function.Surjective (topProjection P Q) := by
  intro q
  exact ⟨⟨action P Q (fun _ => 1) q, action_mem P Q _ q⟩,
    topProjection_action P Q _ q⟩

theorem kernel_representation [Nonempty α] (g : (topProjection P Q).ker) :
    (g.1 : Equiv.Perm (α × β)) = action P Q (chosenBase P Q g.1) 1 := by
  have htop : chosenTop P Q g.1 = 1 := g.2
  simpa only [htop] using chosen_representation P Q g.1

/-- The top kernel embeds into the pointwise group of local components. -/
noncomputable def kernelBaseHom [Nonempty α] :
    (topProjection P Q).ker →* (β → P) where
  toFun g := chosenBase P Q g.1
  map_one' := chosenBase_one P Q
  map_mul' g h := by
    apply base_eq_of_action_eq P Q _ _ (1 : Q) 1
    calc
      action P Q (chosenBase P Q (g * h).1) 1 =
          ((g * h).1 : Equiv.Perm (α × β)) := (kernel_representation P Q (g * h)).symm
      _ = (g.1 : Equiv.Perm (α × β)) * (h.1 : Equiv.Perm (α × β)) := rfl
      _ = action P Q (chosenBase P Q g.1) 1 *
          action P Q (chosenBase P Q h.1) 1 := by
            rw [kernel_representation P Q g, kernel_representation P Q h]
      _ = action P Q (chosenBase P Q g.1 * chosenBase P Q h.1) 1 :=
        action_mul_one P Q _ _

theorem kernelBaseHom_injective [Nonempty α] :
    Function.Injective (kernelBaseHom P Q) := by
  intro g h heq
  have hb : chosenBase P Q g.1 = chosenBase P Q h.1 := heq
  apply Subtype.ext
  apply Subtype.ext
  calc
    (g.1 : Equiv.Perm (α × β)) = action P Q (chosenBase P Q g.1) 1 :=
      kernel_representation P Q g
    _ = action P Q (chosenBase P Q h.1) 1 := by rw [hb]
    _ = (h.1 : Equiv.Perm (α × β)) := (kernel_representation P Q h).symm

end Action

section Coordinates

variable {α β γ : Type*}
variable (P : Subgroup (Equiv.Perm α)) (Q : Subgroup (Equiv.Perm β))

/-- Transport from an arbitrary action domain to the common block coordinates. -/
def coordinate (e : (α × β) ≃ γ) (g : Equiv.Perm γ) : Equiv.Perm (α × β) :=
  (e.trans g).trans e.symm

theorem coordinate_intertwines (e : (α × β) ≃ γ) (g : Equiv.Perm γ) (z : α × β) :
    e (coordinate e g z) = g (e z) := e.apply_symm_apply _

def coordinateHom (e : (α × β) ≃ γ) : Equiv.Perm γ →* Equiv.Perm (α × β) where
  toFun := coordinate e
  map_one' := by
    apply Equiv.ext
    intro z
    exact e.symm_apply_apply z
  map_mul' g h := by
    apply Equiv.ext
    intro z
    change e.symm (g (h (e z))) = e.symm (g (e (e.symm (h (e z)))))
    rw [e.apply_symm_apply]

theorem coordinate_injective (e : (α × β) ≃ γ) : Function.Injective (coordinate e) := by
  intro g h heq
  apply Equiv.ext
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  have hz := congrArg (fun f : Equiv.Perm (α × β) => e (f z)) heq
  simpa only [coordinate_intertwines] using hz

/-- The explicit transporter equation supplies a member of the wreath subgroup. -/
theorem coordinate_mem (e : (α × β) ≃ γ) (g : Equiv.Perm γ) (q : Q)
    (h : ∀ b : β, ∃ p : P, ∀ x : α,
      g (e (x, b)) = e ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)) :
    coordinate e g ∈ wreath P Q := by
  apply mem_of_local_components P Q
  refine ⟨q, ?_⟩
  intro b
  obtain ⟨p, hp⟩ := h b
  refine ⟨p, ?_⟩
  intro x
  apply e.injective
  exact (coordinate_intertwines e g (x, b)).trans (hp x)

theorem coordinate_subgroup_le (D : Subgroup (Equiv.Perm γ)) (e : (α × β) ≃ γ)
    (h : ∀ g : D, ∃ q : Q, ∀ b : β, ∃ p : P, ∀ x : α,
      (g : Equiv.Perm γ) (e (x, b)) =
        e ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)) :
    D.map (coordinateHom e) ≤ wreath P Q := by
  rintro g ⟨d, hd, rfl⟩
  obtain ⟨q, hq⟩ := h ⟨d, hd⟩
  exact coordinate_mem P Q e d q hq

/-- A faithful homomorphism, with the uniform P requirement in its hypothesis. -/
noncomputable def transporterHom
    (D : Subgroup (Equiv.Perm γ)) (e : (α × β) ≃ γ)
    (h : ∀ g : D, ∃ q : Q, ∀ b : β, ∃ p : P, ∀ x : α,
      (g : Equiv.Perm γ) (e (x, b)) =
        e ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)) :
    D →* wreath P Q where
  toFun g := ⟨coordinate e (g : Equiv.Perm γ), by
    obtain ⟨q, hq⟩ := h g
    exact coordinate_mem P Q e (g : Equiv.Perm γ) q hq⟩
  map_one' := by
    apply Subtype.ext
    exact (coordinateHom e).map_one
  map_mul' g k := by
    apply Subtype.ext
    exact (coordinateHom e).map_mul (g : Equiv.Perm γ) (k : Equiv.Perm γ)

theorem transporterHom_injective
    (D : Subgroup (Equiv.Perm γ)) (e : (α × β) ≃ γ)
    (h : ∀ g : D, ∃ q : Q, ∀ b : β, ∃ p : P, ∀ x : α,
      (g : Equiv.Perm γ) (e (x, b)) =
        e ((p : Equiv.Perm α) x, (q : Equiv.Perm β) b)) :
    Function.Injective (transporterHom P Q D e h) := by
  intro g k heq
  apply Subtype.ext
  apply coordinate_injective e
  exact congrArg Subtype.val heq

end Coordinates

section Solvability

/-- Finite products of one soluble group, proved by a head/tail exact sequence. -/
theorem fin_function_isSolvable (G : Type*) [Group G] [Group.IsSolvable G] (n : ℕ) :
    Group.IsSolvable (Fin n → G) := by
  induction n with
  | zero =>
      let collapse : G →* (Fin 0 → G) := {
        toFun := fun _ _ => 1
        map_one' := rfl
        map_mul' := fun _ _ => by
          funext i
          exact Fin.elim0 i
      }
      have hsurj : Function.Surjective collapse := by
        intro f
        refine ⟨1, ?_⟩
        funext i
        exact Fin.elim0 i
      exact Group.isSolvable_of_surjective hsurj
  | succ n ih =>
      letI : Group.IsSolvable (Fin n → G) := ih
      let headInclusion : G →* (Fin (n + 1) → G) := {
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
            change (1 : G) = 1 * 1
            simp
      }
      let tailProjection : (Fin (n + 1) → G) →* (Fin n → G) := {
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
          exact (congrArg (fun z : Fin n → G => z j) ht).symm
      exact Group.isSolvable_of_ker_le_range headInclusion tailProjection hkernel

/-- Transfer the Fin-indexed product proof along a finite indexing equivalence. -/
theorem finite_function_isSolvable (G ι : Type*)
    [Group G] [Group.IsSolvable G] [Finite ι] : Group.IsSolvable (ι → G) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  letI : Group.IsSolvable (Fin (Fintype.card ι) → G) :=
    fin_function_isSolvable G (Fintype.card ι)
  let pull : (Fin (Fintype.card ι) → G) →* (ι → G) := {
    toFun := fun f i => f (e i)
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  have hsurj : Function.Surjective pull := by
    intro f
    refine ⟨fun j => f (e.symm j), ?_⟩
    funext i
    change f (e.symm (e i)) = f i
    rw [e.symm_apply_apply]
  exact Group.isSolvable_of_surjective hsurj

/-- Solubility follows from an actual kernel embedding and a soluble target. -/
theorem isSolvable_of_kernel_embedding
    {A B K : Type*} [Group A] [Group B] [Group K]
    [Group.IsSolvable B] [Group.IsSolvable K]
    (π : A →* B) (i : π.ker →* K) (hi : Function.Injective i) :
    Group.IsSolvable A := by
  letI : Group.IsSolvable π.ker :=
    Group.isSolvable_of_isSolvable_injective hi
  apply Group.isSolvable_of_ker_le_range π.ker.subtype π
  intro a ha
  exact ⟨⟨a, ha⟩, rfl⟩

variable {α β : Type*}
variable (P : Subgroup (Equiv.Perm α)) (Q : Subgroup (Equiv.Perm β))

theorem wreath_isSolvable_of_nonempty [Nonempty α] [Finite β]
    [Group.IsSolvable P] [Group.IsSolvable Q] : Group.IsSolvable (wreath P Q) := by
  letI : Group.IsSolvable (β → P) := finite_function_isSolvable P β
  exact isSolvable_of_kernel_embedding (topProjection P Q) (kernelBaseHom P Q)
    (kernelBaseHom_injective P Q)

/-- Actual solvability from P and Q, with an explicit empty-local-domain case. -/
theorem wreath_isSolvable [Finite β]
    [Group.IsSolvable P] [Group.IsSolvable Q] : Group.IsSolvable (wreath P Q) := by
  classical
  by_cases hα : Nonempty α
  · letI : Nonempty α := hα
    exact wreath_isSolvable_of_nonempty P Q
  · let collapse : Q →* wreath P Q := {
      toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => by simp
    }
    have hsurj : Function.Surjective collapse := by
      intro g
      refine ⟨1, ?_⟩
      apply Subtype.ext
      apply Equiv.ext
      rintro ⟨x, b⟩
      exact False.elim (hα ⟨x⟩)
    exact Group.isSolvable_of_surjective hsurj

end Solvability

end ConcreteWreathAction












namespace FactorizationChainCount

/-- Positive partial sums, represented as a finite set. -/
def endpoints : List ℕ → Finset ℕ
  | [] => ∅
  | a :: l => insert a ((endpoints l).image (fun b => a + b))

theorem mem_endpoints_cons {a k : ℕ} {l : List ℕ} :
    k ∈ endpoints (a :: l) ↔ k = a ∨ ∃ t ∈ endpoints l, a + t = k := by
  simp only [endpoints, Finset.mem_insert, Finset.mem_image]

theorem head_mem_endpoints (a : ℕ) (l : List ℕ) : a ∈ endpoints (a :: l) := by
  exact mem_endpoints_cons.mpr (Or.inl rfl)

theorem head_le_of_mem_endpoints {a k : ℕ} {l : List ℕ}
    (hk : k ∈ endpoints (a :: l)) : a ≤ k := by
  rcases mem_endpoints_cons.mp hk with rfl | ⟨t, _ht, htk⟩
  · exact le_rfl
  · omega

theorem endpoint_pos (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) {k : ℕ}
    (hk : k ∈ endpoints l) : 0 < k := by
  cases l with
  | nil => simp [endpoints] at hk
  | cons a l =>
      exact lt_of_lt_of_le (hl a (by simp)) (head_le_of_mem_endpoints hk)

theorem endpoint_le_sum (l : List ℕ) :
    ∀ {k : ℕ}, k ∈ endpoints l → k ≤ l.sum := by
  induction l with
  | nil =>
      intro k hk
      simp [endpoints] at hk
  | cons a l ih =>
      intro k hk
      rcases mem_endpoints_cons.mp hk with rfl | ⟨t, ht, htk⟩
      · simp only [List.sum_cons]
        omega
      · have ht_le : t ≤ l.sum := ih ht
        simp only [List.sum_cons]
        omega

/-- Once the common positive head is removed, translation of endpoint sets
can be cancelled.  Positivity rules out confusing a tail endpoint with zero. -/
theorem tail_endpoint_mem_of_cons_eq (a : ℕ) (l m : List ℕ)
    (hl : ∀ b ∈ l, 0 < b) (heq : endpoints (a :: l) = endpoints (a :: m))
    {k : ℕ} (hk : k ∈ endpoints l) : k ∈ endpoints m := by
  have hkpos : 0 < k := endpoint_pos l hl hk
  have hlarge : a + k ∈ endpoints (a :: m) := by
    rw [← heq]
    exact mem_endpoints_cons.mpr (Or.inr ⟨k, hk, rfl⟩)
  rcases mem_endpoints_cons.mp hlarge with hzero | ⟨u, hu, huk⟩
  · omega
  · have hu_eq : u = k := by omega
    simpa only [hu_eq] using hu

/-- The endpoint set determines a positive list, including the empty list. -/
theorem endpoints_injective_on_positive (l : List ℕ) :
    ∀ m : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ m, 0 < a) →
      endpoints l = endpoints m → l = m := by
  induction l with
  | nil =>
      intro m _hl _hm heq
      cases m with
      | nil => rfl
      | cons b m =>
          have hb : b ∈ endpoints ([] : List ℕ) := by
            rw [heq]
            exact head_mem_endpoints b m
          simp [endpoints] at hb
  | cons a l ih =>
      intro m hl hm heq
      cases m with
      | nil =>
          have ha : a ∈ endpoints ([] : List ℕ) := by
            rw [← heq]
            exact head_mem_endpoints a l
          simp [endpoints] at ha
      | cons b m =>
          have hab : a ≤ b := head_le_of_mem_endpoints (a := a) (l := l) (by
            rw [heq]
            exact head_mem_endpoints b m)
          have hba : b ≤ a := head_le_of_mem_endpoints (a := b) (l := m) (by
            rw [← heq]
            exact head_mem_endpoints a l)
          have hab_eq : a = b := le_antisymm hab hba
          subst b
          have hl' : ∀ u ∈ l, 0 < u := by
            intro u hu
            exact hl u (by simp only [List.mem_cons]; exact Or.inr hu)
          have hm' : ∀ u ∈ m, 0 < u := by
            intro u hu
            exact hm u (by simp only [List.mem_cons]; exact Or.inr hu)
          have htail : endpoints l = endpoints m := by
            apply Finset.ext
            intro k
            constructor
            · exact tail_endpoint_mem_of_cons_eq a l m hl' heq
            · exact tail_endpoint_mem_of_cons_eq a m l hm' heq.symm
          exact congrArg (List.cons a) (ih m hl' hm' htail)

/-- The coordinate i records whether i+1 is an endpoint. -/
def endpointCode (n : ℕ) (l : List ℕ) : Fin n → Fin 2 :=
  fun i => if i.1 + 1 ∈ endpoints l then 1 else 0

theorem endpoint_mem_of_code_eq {n : ℕ} (l m : List ℕ)
    (hl : ∀ a ∈ l, 0 < a) (hsum : l.sum ≤ n)
    (heq : endpointCode n l = endpointCode n m) {k : ℕ}
    (hk : k ∈ endpoints l) : k ∈ endpoints m := by
  classical
  have hkpos : 0 < k := endpoint_pos l hl hk
  have hkle : k ≤ n := (endpoint_le_sum l hk).trans hsum
  let i : Fin n := ⟨k - 1, by omega⟩
  have hi : i.1 + 1 = k := by
    dsimp [i]
    omega
  have hvalue := congrFun heq i
  by_contra hnot
  have hbad : (1 : Fin 2) = 0 := by
    simpa [endpointCode, hi, hk, hnot] using hvalue
  have hbad_nat : (1 : ℕ) = 0 := congrArg Fin.val hbad
  omega

theorem endpointCode_injective_on_bounded_positive_lists (n : ℕ) :
    Function.Injective
      (fun l : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} =>
        endpointCode n l.1) := by
  intro l m heq
  apply Subtype.ext
  apply endpoints_injective_on_positive l.1 m.1 l.2.1 m.2.1
  apply Finset.ext
  intro k
  constructor
  · exact endpoint_mem_of_code_eq l.1 m.1 l.2.1 l.2.2 heq
  · exact endpoint_mem_of_code_eq m.1 l.1 m.2.1 m.2.2 heq.symm

theorem finite_bounded_positive_lists (n : ℕ) :
    Finite {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} :=
  Finite.of_injective _ (endpointCode_injective_on_bounded_positive_lists n)

/-- Positive lists of total sum at most n inject into n binary coordinates. -/
theorem card_bounded_positive_lists_le (n : ℕ) :
    Nat.card {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} ≤ 2 ^ n := by
  let code : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} → Fin n → Fin 2 :=
    fun l => endpointCode n l.1
  have hcode : Function.Injective code :=
    endpointCode_injective_on_bounded_positive_lists n
  let _ : Finite {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} :=
    finite_bounded_positive_lists n
  simpa only [Nat.card_fun, Nat.card_fin] using
    (Nat.card_le_card_of_injective code hcode)

/- The following two elementary inequalities follow the already written
   CoarseContainerArithmetic candidate, copied here to keep this file standalone. -/

private theorem add_le_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b := by
  let u := a - 2
  let v := b - 2
  have ha_eq : a = u + 2 := by
    dsimp [u]
    omega
  have hb_eq : b = v + 2 := by
    dsimp [v]
    omega
  rw [ha_eq, hb_eq]
  calc
    (u + 2) + (v + 2) ≤ (u + 2) + (v + 2) + (u * v + u + v) :=
      Nat.le_add_right _ _
    _ = (u + 2) * (v + 2) := by ring

theorem sum_le_prod_of_two_le (l : List ℕ) (hl : ∀ a ∈ l, 2 ≤ a) :
    l.sum ≤ l.prod := by
  revert hl
  induction l with
  | nil =>
      intro hl
      simp
  | cons a l ih =>
      intro hl
      have ha : 2 ≤ a := hl a (by simp)
      have htail : ∀ b ∈ l, 2 ≤ b := by
        intro b hb
        exact hl b (by simp only [List.mem_cons]; exact Or.inr hb)
      have ihl : l.sum ≤ l.prod := ih htail
      cases l with
      | nil => simp
      | cons b t =>
          have hb : 2 ≤ b := htail b (by simp)
          have hsum : 2 ≤ (b :: t).sum := by
            simp only [List.sum_cons]
            omega
          have hprod : 2 ≤ (b :: t).prod := hsum.trans ihl
          calc
            (a :: b :: t).sum = a + (b :: t).sum := by
              simp only [List.sum_cons]
            _ ≤ a + (b :: t).prod := Nat.add_le_add_left ihl a
            _ ≤ a * (b :: t).prod := add_le_mul_of_two_le a _ ha hprod
            _ = (a :: b :: t).prod := by simp only [List.prod_cons]

/-- The ordered degree chains required for the wreath-container count.
The empty list is allowed and has product one. The inequality also holds at n=0. -/
theorem card_factorization_chains_le (n : ℕ) :
    Nat.card {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} ≤ 2 ^ n := by
  let toPositive : {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} →
      {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} := fun l =>
    ⟨l.1, by
      constructor
      · intro a ha
        have htwo : 2 ≤ a := l.2.1 a ha
        omega
      · have hsum := sum_le_prod_of_two_le l.1 l.2.1
        simpa only [l.2.2] using hsum⟩
  have hinjective : Function.Injective toPositive := by
    intro l m heq
    apply Subtype.ext
    exact congrArg
      (fun z : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} => z.1) heq
  let _ : Finite {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} :=
    finite_bounded_positive_lists n
  let _ : Finite {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} :=
    Finite.of_injective toPositive hinjective
  exact (Nat.card_le_card_of_injective toPositive hinjective).trans
    (card_bounded_positive_lists_le n)

end FactorizationChainCount


namespace IteratedAffineContainers

open TranslationNormalizerAffine

/-- Ordered degree chains with all factors at least two; [] has degree one. -/
abbrev Chain (n : ℕ) :=
  {l : List ℕ // (∀ q ∈ l, 2 ≤ q) ∧ l.prod = n}

/-- One actual canonical affine index for every degree in the chain. -/
abbrev Choices (l : List ℕ) :=
  FiniteDependentFamilyCount.Choices CanonicalAffineFamily.Index l

/-- The Cartesian action domain is associated to the right. -/
def Space : List ℕ → Type
  | [] => PUnit
  | q :: l => Fin q × Space l

instance space_finite (l : List ℕ) : Finite (Space l) := by
  induction l with
  | nil =>
      change Finite PUnit
      infer_instance
  | cons q l ih =>
      letI : Finite (Space l) := ih
      change Finite (Fin q × Space l)
      infer_instance

theorem space_card (l : List ℕ) : Nat.card (Space l) = l.prod := by
  induction l with
  | nil => simp [Space]
  | cons q l ih =>
      simp only [Space, Nat.card_prod, Nat.card_fin, ih, List.prod_cons]

/-- A concrete iterated wreath subgroup, not an assumed containing family. -/
noncomputable def iterated : (l : List ℕ) → Choices l → Subgroup (Equiv.Perm (Space l))
  | [], _ => ⊤
  | q :: l, c => ConcreteWreathAction.wreath
      (CanonicalAffineFamily.container q c.1) (iterated l c.2)

theorem iterated_isSolvable (l : List ℕ) :
    ∀ c : Choices l, Group.IsSolvable (iterated l c) := by
  induction l with
  | nil =>
      intro c
      change Group.IsSolvable (⊤ : Subgroup (Equiv.Perm PUnit))
      apply Group.isSolvable_of_comm
      intro a b
      apply Subtype.ext
      apply Equiv.ext
      intro x
      exact Subsingleton.elim _ _
  | cons q l ih =>
      intro c
      letI : Group.IsSolvable (CanonicalAffineFamily.container q c.1) :=
        CanonicalAffineFamily.container_isSolvable q c.1
      letI : Group.IsSolvable (iterated l c.2) := ih c.2
      exact ConcreteWreathAction.wreath_isSolvable
        (CanonicalAffineFamily.container q c.1) (iterated l c.2)

theorem iterated_transitive (l : List ℕ) : ∀ c : Choices l,
    ∀ x y : Space l, ∃ g : iterated l c, (g : Equiv.Perm (Space l)) x = y := by
  induction l with
  | nil =>
      intro c x y
      refine ⟨1, ?_⟩
      exact Subsingleton.elim _ _
  | cons q l ih =>
      intro c
      exact ConcreteWreathAction.wreath_transitive
        (CanonicalAffineFamily.container q c.1) (iterated l c.2)
        (CanonicalAffineFamily.container_transitive q c.1) (ih c.2)

/-- Embed degree chains into the already counted bounded positive lists. -/
def chainToPositive (n : ℕ) (l : Chain n) :
    {l : List ℕ // (∀ q ∈ l, 0 < q) ∧ l.sum ≤ n} :=
  ⟨l.1, by
    constructor
    · intro q hq
      have htwo : 2 ≤ q := l.2.1 q hq
      omega
    · have hsum := FactorizationChainCount.sum_le_prod_of_two_le l.1 l.2.1
      simpa only [l.2.2] using hsum⟩

theorem chainToPositive_injective (n : ℕ) : Function.Injective (chainToPositive n) := by
  intro l m heq
  apply Subtype.ext
  exact congrArg Subtype.val heq

instance chain_finite (n : ℕ) : Finite (Chain n) := by
  letI : Finite {l : List ℕ // (∀ q ∈ l, 0 < q) ∧ l.sum ≤ n} :=
    FactorizationChainCount.finite_bounded_positive_lists n
  exact Finite.of_injective (chainToPositive n) (chainToPositive_injective n)

instance choices_finite (l : List ℕ) : Finite (Choices l) :=
  FiniteDependentFamilyCount.choices_finite CanonicalAffineFamily.Index l

/-- The complete canonical index contains only a degree chain and its factors. -/
abbrev Index (n : ℕ) := Σ l : Chain n, Choices l.1

instance index_finite (n : ℕ) : Finite (Index n) := inferInstance

theorem card_index_le (n : ℕ) : Nat.card (Index n) ≤ 2 ^ (65 * n) := by
  have hsum (l : Chain n) : l.1.sum ≤ n := by
    simpa only [l.2.2] using
      FactorizationChainCount.sum_le_prod_of_two_le l.1 l.2.1
  exact FiniteDependentFamilyCount.card_indexed_choices_le
    (Chain n) CanonicalAffineFamily.Index (fun l => l.1) 64 n
    (FactorizationChainCount.card_factorization_chains_le n)
    (fun q _ => CanonicalAffineFamily.card_index_le q)
    (fun l => l.2.1) hsum

/-- Fix the final labels once per degree chain, without adding an index choice. -/
noncomputable def label {n : ℕ} (l : Chain n) : Space l.1 ≃ Fin n := by
  letI : Fintype (Space l.1) := Fintype.ofFinite _
  have hcard : Fintype.card (Space l.1) = n := by
    simpa only [Nat.card_eq_fintype_card] using (space_card l.1).trans l.2.2
  exact Fintype.equivFinOfCardEq hcard

noncomputable def container (n : ℕ) (i : Index n) : Subgroup (Equiv.Perm (Fin n)) :=
  (iterated i.1.1 i.2).map (inCoordinatesHom (label i.1).symm)

theorem container_isSolvable (n : ℕ) (i : Index n) : Group.IsSolvable (container n i) := by
  letI : Group.IsSolvable (iterated i.1.1 i.2) := iterated_isSolvable i.1.1 i.2
  exact CanonicalAffineFamily.subgroup_map_isSolvable (iterated i.1.1 i.2)
    (inCoordinatesHom (label i.1).symm)

theorem container_transitive (n : ℕ) (i : Index n) :
    ∀ x y : Fin n, ∃ g : container n i, (g : Equiv.Perm (Fin n)) x = y := by
  intro x y
  obtain ⟨g, hg⟩ := iterated_transitive i.1.1 i.2
    ((label i.1).symm x) ((label i.1).symm y)
  refine ⟨⟨inCoordinatesHom (label i.1).symm g.1, ⟨g.1, g.2, rfl⟩⟩, ?_⟩
  change label i.1 (g.1 ((label i.1).symm x)) = y
  rw [hg, (label i.1).apply_symm_apply]

/-- The actual canonical family is the image of this concrete builder. -/
def family (n : ℕ) : Set (Subgroup (Equiv.Perm (Fin n))) := Set.range (container n)

instance family_finite (n : ℕ) : Finite (family n) := by
  let onto : Index n → family n := fun i => ⟨container n i, ⟨i, rfl⟩⟩
  have honto : Function.Surjective onto := by
    rintro ⟨H, i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  exact Finite.of_surjective onto honto

theorem card_family_le (n : ℕ) : Nat.card (family n) ≤ 2 ^ (65 * n) :=
  (FiniteDependentFamilyCount.card_range_le
    (Index n) (Subgroup (Equiv.Perm (Fin n))) (container n)).trans (card_index_le n)

theorem family_properties (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (hH : H ∈ family n) :
    Group.IsSolvable H ∧
      (∀ x y : Fin n, ∃ g : H, (g : Equiv.Perm (Fin n)) x = y) := by
  obtain ⟨i, rfl⟩ := hH
  exact ⟨container_isSolvable n i, container_transitive n i⟩

/-- The empty chain supplies the one-point transitive container. -/
def emptyIndex : Index 1 := by
  refine ⟨⟨[], ?_⟩, PUnit.unit⟩
  constructor
  · intro q hq
    simp at hq
  · rfl

/-- No factor chain of factors at least two has product zero. -/
theorem index_zero_empty : IsEmpty (Index 0) := by
  refine ⟨?_⟩
  rintro ⟨⟨l, hl, hprod⟩, c⟩
  cases l with
  | nil => simp at hprod
  | cons q l =>
      have hq : 2 ≤ q := hl q (by simp)
      have hsum : q + l.sum ≤ 0 := by
        simpa only [hprod, List.sum_cons] using
          FactorizationChainCount.sum_le_prod_of_two_le (q :: l) hl
      omega

end IteratedAffineContainers








namespace BlockSystemCoordinates

variable {α : Type*}
variable (D : Subgroup (Equiv.Perm α)) (s : Setoid α)
variable (hInv : ∀ (g : D) (x y : α),
  s.r x y → s.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y))

/-- The quotient block containing a point. -/
def block (x : α) : Quotient s := Quotient.mk s x

/-- A fiber of the quotient projection. -/
def Fiber (b : Quotient s) := {x : α // block s x = b}

/-- Invariance of the equivalence relation gives an actual quotient permutation. -/
def blockAction (g : D) : Equiv.Perm (Quotient s) := by
  letI : Setoid α := s
  exact {
    toFun := Quotient.map' (g : Equiv.Perm α) (hInv g)
    invFun := Quotient.map' ((g⁻¹ : D) : Equiv.Perm α) (hInv g⁻¹)
    left_inv := fun b => Quotient.inductionOn' b fun x => by
      change Quotient.mk s (((g⁻¹ : D) : Equiv.Perm α) ((g : Equiv.Perm α) x)) =
        Quotient.mk s x
      have hx : ((g⁻¹ : D) : Equiv.Perm α) ((g : Equiv.Perm α) x) = x := by
        change ((g⁻¹ * g : D) : Equiv.Perm α) x = x
        simp
      rw [hx]
    right_inv := fun b => Quotient.inductionOn' b fun x => by
      change Quotient.mk s ((g : Equiv.Perm α) (((g⁻¹ : D) : Equiv.Perm α) x)) =
        Quotient.mk s x
      have hx : (g : Equiv.Perm α) (((g⁻¹ : D) : Equiv.Perm α) x) = x := by
        change ((g * g⁻¹ : D) : Equiv.Perm α) x = x
        simp
      rw [hx]
  }

def blockHom : D →* Equiv.Perm (Quotient s) where
  toFun := blockAction D s hInv
  map_one' := by
    apply Equiv.ext
    intro b
    exact Quotient.inductionOn' b fun x => rfl
  map_mul' g h := by
    apply Equiv.ext
    intro b
    exact Quotient.inductionOn' b fun x => rfl

theorem blockHom_apply (g : D) (x : α) :
    blockHom D s hInv g (block s x) = block s ((g : Equiv.Perm α) x) := rfl

/-- The top permutation group is the actual quotient-action image. -/
def quotientImage : Subgroup (Equiv.Perm (Quotient s)) := (blockHom D s hInv).range

variable (x₀ : α)

/-- The setwise stabilizer of the base quotient fiber, as a subgroup of D. -/
def baseStabilizer : Subgroup D where
  carrier := {g | blockHom D s hInv g (block s x₀) = block s x₀}
  one_mem' := by
    rw [map_one]
    rfl
  mul_mem' := by
    intro g h hg hh
    rw [map_mul]
    change blockHom D s hInv g (blockHom D s hInv h (block s x₀)) = block s x₀
    rw [hh, hg]
  inv_mem' := by
    intro g hg
    rw [map_inv]
    change (blockHom D s hInv g).symm (block s x₀) = block s x₀
    have hi := congrArg (fun b => (blockHom D s hInv g).symm b) hg
    simpa only [Equiv.symm_apply_apply] using hi.symm

/-- Restrict a base-block stabilizer element to the actual base fiber. -/
def fiberAction (g : baseStabilizer D s hInv x₀) :
    Equiv.Perm (Fiber s (block s x₀)) where
  toFun x := ⟨((g : D) : Equiv.Perm α) x.1, by
    change blockHom D s hInv (g : D) (block s x.1) = block s x₀
    rw [x.2]
    exact g.2⟩
  invFun x := ⟨(((g⁻¹ : baseStabilizer D s hInv x₀) : D) : Equiv.Perm α) x.1, by
    change blockHom D s hInv ((g⁻¹ : baseStabilizer D s hInv x₀) : D)
      (block s x.1) = block s x₀
    rw [x.2]
    exact (g⁻¹).2⟩
  left_inv x := by
    apply Subtype.ext
    change (((g⁻¹ * g : baseStabilizer D s hInv x₀) : D) : Equiv.Perm α) x.1 = x.1
    simp
  right_inv x := by
    apply Subtype.ext
    change (((g * g⁻¹ : baseStabilizer D s hInv x₀) : D) : Equiv.Perm α) x.1 = x.1
    simp

def fiberHom : baseStabilizer D s hInv x₀ →*
    Equiv.Perm (Fiber s (block s x₀)) where
  toFun := fiberAction D s hInv x₀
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

/-- The same local factor is used for every quotient block. -/
def baseImage : Subgroup (Equiv.Perm (Fiber s (block s x₀))) :=
  (fiberHom D s hInv x₀).range

theorem baseFiber_nonempty : Nonempty (Fiber s (block s x₀)) := ⟨⟨x₀, rfl⟩⟩

variable (htrans : ∀ x y : α, ∃ g : D, (g : Equiv.Perm α) x = y)

theorem quotient_action_transitive : ∀ b c : Quotient s,
    ∃ g : D, blockHom D s hInv g b = c := by
  intro b c
  refine Quotient.inductionOn' b fun x => ?_
  refine Quotient.inductionOn' c fun y => ?_
  obtain ⟨g, hg⟩ := htrans x y
  refine ⟨g, ?_⟩
  change block s ((g : Equiv.Perm α) x) = block s y
  rw [hg]

theorem quotientImage_transitive : ∀ b c : Quotient s,
    ∃ q : quotientImage D s hInv, (q : Equiv.Perm (Quotient s)) b = c := by
  intro b c
  obtain ⟨g, hg⟩ := quotient_action_transitive D s hInv htrans b c
  exact ⟨⟨blockHom D s hInv g, ⟨g, rfl⟩⟩, hg⟩

theorem baseImage_transitive : ∀ x y : Fiber s (block s x₀),
    ∃ p : baseImage D s hInv x₀,
      (p : Equiv.Perm (Fiber s (block s x₀))) x = y := by
  intro x y
  obtain ⟨g, hg⟩ := htrans x.1 y.1
  have hstab : g ∈ baseStabilizer D s hInv x₀ := by
    change blockHom D s hInv g (block s x₀) = block s x₀
    calc
      blockHom D s hInv g (block s x₀) = blockHom D s hInv g (block s x.1) := by
        rw [x.2]
      _ = block s ((g : Equiv.Perm α) x.1) := rfl
      _ = block s y.1 := congrArg (block s) hg
      _ = block s x₀ := y.2
  let k : baseStabilizer D s hInv x₀ := ⟨g, hstab⟩
  refine ⟨⟨fiberHom D s hInv x₀ k, ⟨k, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  exact hg

/-- Choose an actual group element carrying the base block to each block. -/
noncomputable def transporter (b : Quotient s) : D :=
  Classical.choose (quotient_action_transitive D s hInv htrans (block s x₀) b)

theorem transporter_spec (b : Quotient s) :
    blockHom D s hInv (transporter D s hInv x₀ htrans b) (block s x₀) = b :=
  Classical.choose_spec (quotient_action_transitive D s hInv htrans (block s x₀) b)

theorem transporter_maps (b : Quotient s) (x : Fiber s (block s x₀)) :
    block s ((transporter D s hInv x₀ htrans b : Equiv.Perm α) x.1) = b := by
  change blockHom D s hInv (transporter D s hInv x₀ htrans b) (block s x.1) = b
  rw [x.2]
  exact transporter_spec D s hInv x₀ htrans b

theorem transporter_inverse_mem (b : Quotient s) (a : α) (ha : block s a = b) :
    block s ((transporter D s hInv x₀ htrans b : Equiv.Perm α).symm a) =
      block s x₀ := by
  apply (blockHom D s hInv (transporter D s hInv x₀ htrans b)).injective
  calc
    blockHom D s hInv (transporter D s hInv x₀ htrans b)
        (block s ((transporter D s hInv x₀ htrans b : Equiv.Perm α).symm a)) =
      block s ((transporter D s hInv x₀ htrans b : Equiv.Perm α)
        ((transporter D s hInv x₀ htrans b : Equiv.Perm α).symm a)) := rfl
    _ = block s a := by rw [Equiv.apply_symm_apply]
    _ = b := ha
    _ = blockHom D s hInv (transporter D s hInv x₀ htrans b) (block s x₀) :=
      (transporter_spec D s hInv x₀ htrans b).symm

/-- The coordinates are constructed from the actual block transporters. -/
noncomputable def coordinates : (Fiber s (block s x₀) × Quotient s) ≃ α where
  toFun z := (transporter D s hInv x₀ htrans z.2 : Equiv.Perm α) z.1.1
  invFun a :=
    (⟨(transporter D s hInv x₀ htrans (block s a) : Equiv.Perm α).symm a,
      transporter_inverse_mem D s hInv x₀ htrans (block s a) a rfl⟩,
      block s a)
  left_inv z := by
    rcases z with ⟨x, b⟩
    apply Prod.ext
    · apply Subtype.ext
      change (transporter D s hInv x₀ htrans
        (block s ((transporter D s hInv x₀ htrans b : Equiv.Perm α) x.1)) :
          Equiv.Perm α).symm
        ((transporter D s hInv x₀ htrans b : Equiv.Perm α) x.1) = x.1
      rw [transporter_maps D s hInv x₀ htrans b x]
      exact (transporter D s hInv x₀ htrans b : Equiv.Perm α).symm_apply_apply x.1
    · exact transporter_maps D s hInv x₀ htrans b x
  right_inv a := by
    change (transporter D s hInv x₀ htrans (block s a) : Equiv.Perm α)
      ((transporter D s hInv x₀ htrans (block s a) : Equiv.Perm α).symm a) = a
    exact (transporter D s hInv x₀ htrans (block s a) : Equiv.Perm α).apply_symm_apply a

theorem coordinates_apply (x : Fiber s (block s x₀)) (b : Quotient s) :
    coordinates D s hInv x₀ htrans (x, b) =
      (transporter D s hInv x₀ htrans b : Equiv.Perm α) x.1 := rfl

/-- The local component is an actual element of the same base-block stabilizer. -/
noncomputable def localStabilizer (g : D) (b : Quotient s) :
    baseStabilizer D s hInv x₀ := by
  let u : D := transporter D s hInv x₀ htrans (blockHom D s hInv g b)
  let t : D := transporter D s hInv x₀ htrans b
  refine ⟨u⁻¹ * g * t, ?_⟩
  change blockHom D s hInv (u⁻¹ * g * t) (block s x₀) = block s x₀
  rw [map_mul, map_mul, map_inv]
  change (blockHom D s hInv u).symm
    (blockHom D s hInv g (blockHom D s hInv t (block s x₀))) = block s x₀
  rw [show blockHom D s hInv t (block s x₀) = b from
    transporter_spec D s hInv x₀ htrans b]
  have hu : blockHom D s hInv u (block s x₀) = blockHom D s hInv g b :=
    transporter_spec D s hInv x₀ htrans (blockHom D s hInv g b)
  rw [← hu]
  exact (blockHom D s hInv u).symm_apply_apply (block s x₀)

theorem localStabilizer_val (g : D) (b : Quotient s) :
    (localStabilizer D s hInv x₀ htrans g b : D) =
      (transporter D s hInv x₀ htrans (blockHom D s hInv g b))⁻¹ * g *
        transporter D s hInv x₀ htrans b := rfl

theorem localStabilizer_cocycle (g : D) (b : Quotient s) :
    transporter D s hInv x₀ htrans (blockHom D s hInv g b) *
        (localStabilizer D s hInv x₀ htrans g b : D) =
      g * transporter D s hInv x₀ htrans b := by
  rw [localStabilizer_val]
  group

/-- The transporter equation is derived from the group identity, not assumed. -/
theorem transporter_equation (g : D) (b : Quotient s)
    (x : Fiber s (block s x₀)) :
    (g : Equiv.Perm α) (coordinates D s hInv x₀ htrans (x, b)) =
      coordinates D s hInv x₀ htrans
        (fiberHom D s hInv x₀ (localStabilizer D s hInv x₀ htrans g b) x,
          blockHom D s hInv g b) := by
  have h := congrArg (fun d : D => (d : Equiv.Perm α) x.1)
    (localStabilizer_cocycle D s hInv x₀ htrans g b)
  exact h.symm

/-- Every local component lies in the single base-fiber image P. -/
theorem uniform_transporter_equations (g : D) :
    ∃ q : quotientImage D s hInv, ∀ b : Quotient s,
      ∃ p : baseImage D s hInv x₀, ∀ x : Fiber s (block s x₀),
        (g : Equiv.Perm α) (coordinates D s hInv x₀ htrans (x, b)) =
          coordinates D s hInv x₀ htrans
            ((p : Equiv.Perm (Fiber s (block s x₀))) x,
              (q : Equiv.Perm (Quotient s)) b) := by
  let q : quotientImage D s hInv := ⟨blockHom D s hInv g, ⟨g, rfl⟩⟩
  refine ⟨q, ?_⟩
  intro b
  let k : baseStabilizer D s hInv x₀ := localStabilizer D s hInv x₀ htrans g b
  let p : baseImage D s hInv x₀ := ⟨fiberHom D s hInv x₀ k, ⟨k, rfl⟩⟩
  refine ⟨p, ?_⟩
  intro x
  exact transporter_equation D s hInv x₀ htrans g b x

/-- The quotient image is soluble as an actual image of D. -/
theorem quotientImage_isSolvable [Group.IsSolvable D] :
    Group.IsSolvable (quotientImage D s hInv) :=
  Group.isSolvable_of_surjective (blockHom D s hInv).rangeRestrict_surjective

/-- The base image is soluble as an image of a subgroup of D. -/
theorem baseImage_isSolvable [Group.IsSolvable D] :
    Group.IsSolvable (baseImage D s hInv x₀) := by
  have hinj : Function.Injective (baseStabilizer D s hInv x₀).subtype :=
    Subtype.val_injective
  letI : Group.IsSolvable (baseStabilizer D s hInv x₀) :=
    Group.isSolvable_of_isSolvable_injective hinj
  exact Group.isSolvable_of_surjective (fiberHom D s hInv x₀).rangeRestrict_surjective

/-- Finiteness of the quotient is obtained from the actual finite domain. -/
theorem quotient_finite [Finite α] : Finite (Quotient s) := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  letI : Fintype (Quotient s) := Quotient.fintype s
  infer_instance

theorem fiber_finite [Finite α] (b : Quotient s) : Finite (Fiber s b) := by
  change Finite {x : α // block s x = b}
  infer_instance

/-- The coordinate equivalence gives the exact degree product. -/
theorem degree_product [Finite α] :
    Nat.card (Fiber s (block s x₀)) * Nat.card (Quotient s) = Nat.card α := by
  letI : Finite (Quotient s) := quotient_finite s
  letI : Finite (Fiber s (block s x₀)) := fiber_finite s (block s x₀)
  have h := Nat.card_congr (coordinates D s hInv x₀ htrans)
  simpa only [Nat.card_prod] using h

end BlockSystemCoordinates







namespace MinimalInvariantRelation

variable {α : Type*}

/-- Invariance under an actual concrete permutation subgroup. -/
def Invariant (D : Subgroup (Equiv.Perm α)) (s : Setoid α) : Prop :=
  ∀ (g : D) (x y : α), s.r x y →
    s.r ((g : Equiv.Perm α) x) ((g : Equiv.Perm α) y)

/-- The equivalence relation contains a pair of distinct related points. -/
def NonDiagonal (s : Setoid α) : Prop :=
  ∃ x y : α, x ≠ y ∧ s.r x y

/-- Pointwise relation containment, independent of an order-instance interface. -/
def Refines (t s : Setoid α) : Prop :=
  ∀ x y : α, t.r x y → s.r x y

/-- Minimality among invariant relations that contain a distinct related pair. -/
def IsMinimal (D : Subgroup (Equiv.Perm α)) (s : Setoid α) : Prop :=
  Invariant D s ∧ NonDiagonal s ∧
    ∀ t : Setoid α, Invariant D t → NonDiagonal t → Refines t s → t = s

/-- Related ordered pairs provide a finite natural-number minimization measure. -/
noncomputable def relationPairs [Fintype α] (s : Setoid α) : Finset (α × α) := by
  classical
  exact Finset.univ.filter (fun z => s.r z.1 z.2)

theorem mem_relationPairs [Fintype α] (s : Setoid α) (x y : α) :
    (x, y) ∈ relationPairs s ↔ s.r x y := by
  classical
  simp [relationPairs]

theorem relationPairs_subset [Fintype α] (t s : Setoid α) (h : Refines t s) :
    relationPairs t ⊆ relationPairs s := by
  intro z hz
  exact (mem_relationPairs s z.1 z.2).2
    (h z.1 z.2 ((mem_relationPairs t z.1 z.2).1 hz))

/-- A refinement with no fewer related pairs must be the same relation. -/
theorem eq_of_refines_card_le [Fintype α] (t s : Setoid α)
    (h : Refines t s) (hcard : (relationPairs s).card ≤ (relationPairs t).card) :
    t = s := by
  classical
  have heq : relationPairs t = relationPairs s :=
    Finset.eq_of_subset_of_card_le (relationPairs_subset t s h) hcard
  apply Setoid.ext
  intro x y
  calc
    t.r x y ↔ (x, y) ∈ relationPairs t := (mem_relationPairs t x y).symm
    _ ↔ (x, y) ∈ relationPairs s := by rw [heq]
    _ ↔ s.r x y := mem_relationPairs s x y

/--
Existence is proved by minimizing the finite number of related ordered pairs.
No minimal relation or finite-order selection theorem is assumed.
-/
theorem exists_minimal [Finite α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) : ∃ s : Setoid α, IsMinimal D s := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  let full : Setoid α := {
    r := fun _ _ => True
    iseqv := {
      refl := fun _ => True.intro
      symm := fun {x y} _ => True.intro
      trans := fun {x y z} _ _ => True.intro
    }
  }
  have hfullInv : Invariant D full := by
    intro g x y h
    trivial
  have hfullNe : NonDiagonal full := by
    obtain ⟨x, y, hxy⟩ := (inferInstance : Nontrivial α)
    exact ⟨x, y, hxy, True.intro⟩
  have hex : ∃ n : ℕ, ∃ s : Setoid α,
      (Invariant D s ∧ NonDiagonal s) ∧ (relationPairs s).card = n :=
    ⟨(relationPairs full).card, full, ⟨hfullInv, hfullNe⟩, rfl⟩
  obtain ⟨s, hs, hsize⟩ := Nat.find_spec hex
  refine ⟨s, hs.1, hs.2, ?_⟩
  intro t htInv htNe htRef
  apply eq_of_refines_card_le t s htRef
  by_contra hlt
  have hsmaller : (relationPairs t).card < Nat.find hex := by omega
  exact Nat.find_min hex hsmaller ⟨t, ⟨htInv, htNe⟩, rfl⟩

section UniformCoordinates

variable {β ι : Type*}

/-- Lift the same local relation to each coordinate fiber, then through e. -/
def liftSetoid (e : (β × ι) ≃ α) (t : Setoid β) : Setoid α where
  r x y := (e.symm x).2 = (e.symm y).2 ∧ t.r (e.symm x).1 (e.symm y).1
  iseqv := {
    refl := fun x => ⟨rfl, t.iseqv.refl _⟩
    symm := fun {x y} h => ⟨h.1.symm, t.iseqv.symm h.2⟩
    trans := fun {x y z} h k => ⟨h.1.trans k.1, t.iseqv.trans h.2 k.2⟩
  }

theorem liftSetoid_apply (e : (β × ι) ≃ α) (t : Setoid β) (u v : β × ι) :
    (liftSetoid e t).r (e u) (e v) ↔ u.2 = v.2 ∧ t.r u.1 v.1 := by
  simp [liftSetoid]

/-- A non-diagonal local relation stays non-diagonal in any chosen fiber. -/
theorem liftSetoid_nonDiagonal (e : (β × ι) ≃ α) (t : Setoid β)
    (b₀ : ι) (ht : NonDiagonal t) : NonDiagonal (liftSetoid e t) := by
  obtain ⟨x, y, hxy, htxy⟩ := ht
  refine ⟨e (x, b₀), e (y, b₀), ?_, ?_⟩
  · intro h
    exact hxy (congrArg Prod.fst (e.injective h))
  · exact (liftSetoid_apply e t (x, b₀) (y, b₀)).2 ⟨rfl, htxy⟩

/-- The lift refines precisely the relation whose classes are coordinate fibers. -/
theorem liftSetoid_refines (s : Setoid α) (e : (β × ι) ≃ α)
    (hSame : ∀ u v : β × ι, s.r (e u) (e v) ↔ u.2 = v.2)
    (t : Setoid β) : Refines (liftSetoid e t) s := by
  intro a b hab
  obtain ⟨u, rfl⟩ := e.surjective a
  obtain ⟨v, rfl⟩ := e.surjective b
  exact (hSame u v).2 ((liftSetoid_apply e t u v).1 hab).1

/--
Uniform local components in P make the lifted relation D-invariant.
The transporter equation is the hypothesis; invariance of the lift is proved.
-/
theorem liftSetoid_invariant
    (D : Subgroup (Equiv.Perm α)) (P : Subgroup (Equiv.Perm β))
    (Q : Subgroup (Equiv.Perm ι)) (e : (β × ι) ≃ α)
    (hLocal : ∀ g : D, ∃ q : Q, ∀ b : ι, ∃ p : P, ∀ x : β,
      (g : Equiv.Perm α) (e (x, b)) =
        e ((p : Equiv.Perm β) x, (q : Equiv.Perm ι) b))
    (t : Setoid β) (ht : Invariant P t) : Invariant D (liftSetoid e t) := by
  intro g a b hab
  obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective b
  have hxy : i = j ∧ t.r x y := (liftSetoid_apply e t (x, i) (y, j)).1 hab
  rcases hxy with ⟨hij, hxy⟩
  subst j
  obtain ⟨q, hq⟩ := hLocal g
  obtain ⟨p, hp⟩ := hq i
  rw [hp x, hp y]
  exact (liftSetoid_apply e t
    ((p : Equiv.Perm β) x, (q : Equiv.Perm ι) i)
    ((p : Equiv.Perm β) y, (q : Equiv.Perm ι) i)).2 ⟨rfl, ht p x y hxy⟩

/--
Minimality of the original relation forces every non-diagonal invariant local
relation to be universal. Transitivity of P is supplied separately by the block
stabilizer construction when this result is used to prove primitivity.
-/
theorem base_relation_universal_of_minimal
    (D : Subgroup (Equiv.Perm α)) (P : Subgroup (Equiv.Perm β))
    (Q : Subgroup (Equiv.Perm ι)) (s : Setoid α) (hMin : IsMinimal D s)
    (e : (β × ι) ≃ α)
    (hSame : ∀ u v : β × ι, s.r (e u) (e v) ↔ u.2 = v.2)
    (hLocal : ∀ g : D, ∃ q : Q, ∀ b : ι, ∃ p : P, ∀ x : β,
      (g : Equiv.Perm α) (e (x, b)) =
        e ((p : Equiv.Perm β) x, (q : Equiv.Perm ι) b))
    (b₀ : ι) (t : Setoid β) (htInv : Invariant P t) (htNe : NonDiagonal t) :
    ∀ u v : β, t.r u v := by
  have hLiftInv : Invariant D (liftSetoid e t) :=
    liftSetoid_invariant D P Q e hLocal t htInv
  have hLiftNe : NonDiagonal (liftSetoid e t) :=
    liftSetoid_nonDiagonal e t b₀ htNe
  have hLiftRef : Refines (liftSetoid e t) s := liftSetoid_refines s e hSame t
  have hEq : liftSetoid e t = s := hMin.2.2 _ hLiftInv hLiftNe hLiftRef
  intro u v
  have hs : s.r (e (u, b₀)) (e (v, b₀)) := (hSame (u, b₀) (v, b₀)).2 rfl
  have ht : (liftSetoid e t).r (e (u, b₀)) (e (v, b₀)) := by
    rw [hEq]
    exact hs
  exact ((liftSetoid_apply e t (u, b₀) (v, b₀)).1 ht).2

end UniformCoordinates

end MinimalInvariantRelation


namespace MinimalBlockPrimitive

open BlockSystemCoordinates MinimalInvariantRelation

variable {α : Type*}

/-- The actual coordinates retain the quotient block as their second coordinate. -/
theorem coordinates_block
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (z : Fiber s (block s x₀) × Quotient s) :
    block s (coordinates D s hInv x₀ htrans z) = z.2 :=
  transporter_maps D s hInv x₀ htrans z.2 z.1

/-- Relatedness in s is exactly equality of the block coordinate. -/
theorem coordinates_same_block
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (u v : Fiber s (block s x₀) × Quotient s) :
    s.r (coordinates D s hInv x₀ htrans u) (coordinates D s hInv x₀ htrans v) ↔
      u.2 = v.2 := by
  constructor
  · intro h
    have hq : block s (coordinates D s hInv x₀ htrans u) =
        block s (coordinates D s hInv x₀ htrans v) := Quotient.sound h
    rw [coordinates_block D s hInv x₀ htrans u,
      coordinates_block D s hInv x₀ htrans v] at hq
    exact hq
  · intro h
    apply Quotient.exact
    change block s (coordinates D s hInv x₀ htrans u) =
      block s (coordinates D s hInv x₀ htrans v)
    rw [coordinates_block D s hInv x₀ htrans u,
      coordinates_block D s hInv x₀ htrans v, h]

/-- Every base fiber is nontrivial when the transitive relation is non-diagonal. -/
theorem baseFiber_nontrivial
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hNe : NonDiagonal s) : Nontrivial (Fiber s (block s x₀)) := by
  let e := coordinates D s hInv x₀ htrans
  obtain ⟨a, b, hab, hs⟩ := hNe
  have hs' : s.r (e (e.symm a)) (e (e.symm b)) := by
    simpa only [Equiv.apply_symm_apply] using hs
  have hblock : (e.symm a).2 = (e.symm b).2 :=
    (coordinates_same_block D s hInv x₀ htrans (e.symm a) (e.symm b)).1 hs'
  refine ⟨⟨(e.symm a).1, (e.symm b).1, ?_⟩⟩
  intro hfirst
  exact hab (e.symm.injective (Prod.ext hfirst hblock))

/--
The actual base-stabilizer image is primitive for a minimal non-diagonal
invariant relation. The local components are obtained from the group action.
-/
theorem baseImage_isPrimitive
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hMin : IsMinimal D s) :
    PrimitiveSolubleAction.IsPrimitive (baseImage D s hInv x₀) := by
  refine ⟨baseImage_transitive D s hInv x₀ htrans, ?_⟩
  intro t htInv htNe u v
  exact base_relation_universal_of_minimal D
    (baseImage D s hInv x₀) (quotientImage D s hInv) s hMin
    (coordinates D s hInv x₀ htrans)
    (coordinates_same_block D s hInv x₀ htrans)
    (uniform_transporter_equations D s hInv x₀ htrans)
    (block s x₀) t htInv htNe u v

/-- Non-diagonality supplies the bottom degree bound needed for factor chains. -/
theorem base_degree_two_le [Finite α]
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hNe : NonDiagonal s) : 2 ≤ Nat.card (Fiber s (block s x₀)) := by
  classical
  letI : Finite (Fiber s (block s x₀)) := fiber_finite s (block s x₀)
  letI : Nontrivial (Fiber s (block s x₀)) :=
    baseFiber_nontrivial D s hInv x₀ htrans hNe
  letI : Fintype (Fiber s (block s x₀)) := Fintype.ofFinite _
  have h : 1 < Fintype.card (Fiber s (block s x₀)) := Fintype.one_lt_card
  simpa only [Nat.card_eq_fintype_card] using h

/-- The quotient contains the block of the specified base point. -/
theorem quotient_degree_pos [Finite α] (s : Setoid α) (x₀ : α) :
    0 < Nat.card (Quotient s) := by
  classical
  letI : Finite (Quotient s) := quotient_finite s
  letI : Fintype (Quotient s) := Fintype.ofFinite _
  have h : 0 < Fintype.card (Quotient s) :=
    Fintype.card_pos_iff.mpr ⟨block s x₀⟩
  simpa only [Nat.card_eq_fintype_card] using h

/-- The quotient degree strictly decreases, including the one-block case. -/
theorem quotient_degree_lt [Finite α]
    (D : Subgroup (Equiv.Perm α)) (s : Setoid α) (hInv : Invariant D s)
    (x₀ : α) (htrans : PrimitiveSolubleAction.IsTransitive D)
    (hNe : NonDiagonal s) : Nat.card (Quotient s) < Nat.card α := by
  have hbase : 2 ≤ Nat.card (Fiber s (block s x₀)) :=
    base_degree_two_le D s hInv x₀ htrans hNe
  have hpos : 0 < Nat.card (Quotient s) := quotient_degree_pos s x₀
  have hprod := degree_product D s hInv x₀ htrans
  have hdouble : 2 * Nat.card (Quotient s) ≤ Nat.card α := by
    calc
      2 * Nat.card (Quotient s) ≤
          Nat.card (Fiber s (block s x₀)) * Nat.card (Quotient s) :=
        Nat.mul_le_mul_right (Nat.card (Quotient s)) hbase
      _ = Nat.card α := hprod
  omega

/--
A minimal relation and its actual nontrivial primitive bottom action are derived
from the finite transitive action. Minimality is not an input to this theorem.
-/
theorem exists_minimal_primitive_block [Finite α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α))
    (htrans : PrimitiveSolubleAction.IsTransitive D) (x₀ : α) :
    ∃ (s : Setoid α) (hInv : Invariant D s),
      IsMinimal D s ∧ Nontrivial (Fiber s (block s x₀)) ∧
      PrimitiveSolubleAction.IsPrimitive (baseImage D s hInv x₀) := by
  obtain ⟨s, hs⟩ := exists_minimal D
  exact ⟨s, hs.1, hs,
    baseFiber_nontrivial D s hs.1 x₀ htrans hs.2.1,
    baseImage_isPrimitive D s hs.1 x₀ htrans hs⟩

/--
The soluble case packages the actual primitive local group, soluble transitive
quotient, degree product, and strict quotient decrease for recursive use.
-/
theorem exists_minimal_soluble_primitive_decomposition [Finite α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (htrans : PrimitiveSolubleAction.IsTransitive D) (x₀ : α) :
    ∃ (s : Setoid α) (hInv : Invariant D s),
      IsMinimal D s ∧
      Nontrivial (Fiber s (block s x₀)) ∧
      PrimitiveSolubleAction.IsPrimitive (baseImage D s hInv x₀) ∧
      Group.IsSolvable (baseImage D s hInv x₀) ∧
      PrimitiveSolubleAction.IsTransitive (quotientImage D s hInv) ∧
      Group.IsSolvable (quotientImage D s hInv) ∧
      2 ≤ Nat.card (Fiber s (block s x₀)) ∧
      0 < Nat.card (Quotient s) ∧
      Nat.card (Quotient s) < Nat.card α ∧
      Nat.card (Fiber s (block s x₀)) * Nat.card (Quotient s) = Nat.card α := by
  obtain ⟨s, hs⟩ := exists_minimal D
  exact ⟨s, hs.1, hs,
    baseFiber_nontrivial D s hs.1 x₀ htrans hs.2.1,
    baseImage_isPrimitive D s hs.1 x₀ htrans hs,
    baseImage_isSolvable D s hs.1 x₀,
    quotientImage_transitive D s hs.1 htrans,
    quotientImage_isSolvable D s hs.1,
    base_degree_two_le D s hs.1 x₀ htrans hs.2.1,
    quotient_degree_pos s x₀,
    quotient_degree_lt D s hs.1 x₀ htrans hs.2.1,
    degree_product D s hs.1 x₀ htrans⟩

end MinimalBlockPrimitive


namespace IteratedAffineContainers

open TranslationNormalizerAffine

universe u

/-- Coordinate conjugation composes in the same order as the equivalences. -/
theorem inCoordinates_trans {X Y Z : Type*}
    (a : X ≃ Y) (b : Y ≃ Z) (g : Equiv.Perm Z) :
    inCoordinates a (inCoordinates b g) = inCoordinates (a.trans b) g := by
  apply Equiv.ext
  intro x
  rfl

/-- Conjugating back through the inverse labelling recovers the permutation. -/
theorem inCoordinates_symm_cancel {X Y : Type*}
    (a : X ≃ Y) (g : Equiv.Perm X) :
    inCoordinates a (inCoordinates a.symm g) = g := by
  apply Equiv.ext
  intro x
  change a.symm (a (g (a.symm (a x)))) = g x
  simp only [a.symm_apply_apply]

/-- Membership in a labelled subgroup is equivalent to membership before labelling. -/
theorem inCoordinates_trans_mem_iff {X Y Z : Type*}
    (H : Subgroup (Equiv.Perm X)) (a : X ≃ Y) (b : Y ≃ Z) (g : Equiv.Perm Z) :
    inCoordinates b g ∈ H.map (inCoordinatesHom a.symm) ↔
      inCoordinates (a.trans b) g ∈ H := by
  constructor
  · rintro ⟨h, hh, heq⟩
    have hc := congrArg (inCoordinates a) heq
    change inCoordinates a (inCoordinates a.symm h) =
      inCoordinates a (inCoordinates b g) at hc
    rw [inCoordinates_symm_cancel, inCoordinates_trans] at hc
    rw [← hc]
    exact hh
  · intro h
    refine ⟨inCoordinates (a.trans b) g, h, ?_⟩
    apply inCoordinates_injective a
    change inCoordinates a (inCoordinates a.symm (inCoordinates (a.trans b) g)) =
      inCoordinates a (inCoordinates b g)
    rw [inCoordinates_symm_cancel, inCoordinates_trans]

/-- Remove the one fixed final chain labelling from a coverage statement. -/
theorem unlabel_coverage {n : ℕ} {α : Type*}
    (i : Index n) (e : Fin n ≃ α) (g : Equiv.Perm α)
    (h : inCoordinates e g ∈ container n i) :
    inCoordinates ((label i.1).trans e) g ∈ iterated i.1.1 i.2 :=
  (inCoordinates_trans_mem_iff (iterated i.1.1 i.2) (label i.1) e g).1 h

/-- Apply the fixed final labelling after a raw iterated-wreath coverage proof. -/
theorem label_coverage {n : ℕ} {α : Type*}
    (i : Index n) (e : Space i.1.1 ≃ α) (g : Equiv.Perm α)
    (h : inCoordinates e g ∈ iterated i.1.1 i.2) :
    inCoordinates ((label i.1).symm.trans e) g ∈ container n i := by
  refine ⟨inCoordinates e g, h, ?_⟩
  exact inCoordinates_trans (label i.1).symm e g

/--
Transported local and top containments, together with the actual transporter
equation, give containment in the concrete wreath subgroup under one equivalence.
-/
theorem product_coordinates_mem
    {α β γ X Y : Type*}
    (D : Subgroup (Equiv.Perm α)) (P : Subgroup (Equiv.Perm β))
    (Q : Subgroup (Equiv.Perm γ))
    (A : Subgroup (Equiv.Perm X)) (B : Subgroup (Equiv.Perm Y))
    (eP : X ≃ β) (eQ : Y ≃ γ) (e : (β × γ) ≃ α)
    (hP : ∀ p : P, inCoordinates eP (p : Equiv.Perm β) ∈ A)
    (hQ : ∀ q : Q, inCoordinates eQ (q : Equiv.Perm γ) ∈ B)
    (hLocal : ∀ g : D, ∃ q : Q, ∀ b : γ, ∃ p : P, ∀ x : β,
      (g : Equiv.Perm α) (e (x, b)) =
        e ((p : Equiv.Perm β) x, (q : Equiv.Perm γ) b))
    (g : D) :
    inCoordinates ((eP.prodCongr eQ).trans e) (g : Equiv.Perm α) ∈
      ConcreteWreathAction.wreath A B := by
  let E : (X × Y) ≃ α := (eP.prodCongr eQ).trans e
  obtain ⟨q, hq⟩ := hLocal g
  apply ConcreteWreathAction.mem_of_local_components A B
  refine ⟨⟨inCoordinates eQ (q : Equiv.Perm γ), hQ q⟩, ?_⟩
  intro y
  obtain ⟨p, hp⟩ := hq (eQ y)
  refine ⟨⟨inCoordinates eP (p : Equiv.Perm β), hP p⟩, ?_⟩
  intro x
  apply E.injective
  change E (inCoordinates E (g : Equiv.Perm α) (x, y)) =
    E (inCoordinates eP (p : Equiv.Perm β) x, inCoordinates eQ (q : Equiv.Perm γ) y)
  rw [inCoordinates_intertwines]
  change (g : Equiv.Perm α) (e (eP x, eQ y)) =
    e (eP (eP.symm ((p : Equiv.Perm β) (eP x))),
      eQ (eQ.symm ((q : Equiv.Perm γ) (eQ y))))
  rw [eP.apply_symm_apply, eQ.apply_symm_apply]
  exact hp (eP x)

/--
Every finite nonempty transitive soluble action is covered by the constructed
canonical family. The proof is strong induction on the actual degree; the
smaller quotient and the primitive bottom action are derived, not assumed.
-/
theorem covers_transitive_of_card (n : ℕ) :
    ∀ (α : Type u) [Fintype α] [Nonempty α]
      (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D],
      PrimitiveSolubleAction.IsTransitive D → Fintype.card α = n →
      ∃ (i : Index n) (e : Fin n ≃ α),
        ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ container n i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro α hfin hne D hsolv htrans hn
      classical
      letI : Fintype α := hfin
      letI : Nonempty α := hne
      letI : Group.IsSolvable D := hsolv
      let x₀ : α := Classical.choice hne
      by_cases hnt : Nontrivial α
      · letI : Nontrivial α := hnt
        obtain ⟨s, hInv, hMin, hBase, hPrim, hPsolv, hQtrans, hQsolv,
          hTwo, hQpos, hSmall, hProd⟩ :=
          MinimalBlockPrimitive.exists_minimal_soluble_primitive_decomposition D htrans x₀
        let β := BlockSystemCoordinates.Fiber s (BlockSystemCoordinates.block s x₀)
        let γ := Quotient s
        let P := BlockSystemCoordinates.baseImage D s hInv x₀
        let Q := BlockSystemCoordinates.quotientImage D s hInv
        letI : Finite β := BlockSystemCoordinates.fiber_finite s (BlockSystemCoordinates.block s x₀)
        letI : Nontrivial β := hBase
        letI : Fintype β := Fintype.ofFinite β
        letI : Finite γ := BlockSystemCoordinates.quotient_finite s
        letI : Fintype γ := Fintype.ofFinite γ
        letI : Nonempty γ := ⟨BlockSystemCoordinates.block s x₀⟩
        letI : Group.IsSolvable P := hPsolv
        letI : Group.IsSolvable Q := hQsolv
        obtain ⟨a, eP, ha⟩ := CanonicalAffineFamily.covers_primitive
          P hPrim (show β from ⟨x₀, rfl⟩) (Fintype.card β) rfl
        have hlt : Fintype.card γ < n := by
          simpa only [Nat.card_eq_fintype_card, hn] using hSmall
        obtain ⟨j, eQ, hj⟩ := ih (Fintype.card γ) hlt γ Q hQtrans rfl
        have hhead : 2 ≤ Fintype.card β := by
          simpa only [Nat.card_eq_fintype_card] using hTwo
        have hprod : Fintype.card β * Fintype.card γ = n := by
          simpa only [Nat.card_eq_fintype_card, hn] using hProd
        let l : Chain n := ⟨Fintype.card β :: j.1.1, by
          constructor
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact hhead
            · exact j.1.2.1 q hq
          · simpa only [List.prod_cons, j.1.2.2] using hprod⟩
        let i : Index n := ⟨l, (a, j.2)⟩
        let eTail : Space j.1.1 ≃ γ := (label j.1).trans eQ
        have hTail : ∀ q : Q,
            inCoordinates eTail (q : Equiv.Perm γ) ∈ iterated j.1.1 j.2 := by
          intro q
          exact unlabel_coverage j eQ (q : Equiv.Perm γ) (hj q)
        let eRaw : Space l.1 ≃ α :=
          (eP.prodCongr eTail).trans (BlockSystemCoordinates.coordinates D s hInv x₀ htrans)
        have hRaw : ∀ g : D,
            inCoordinates eRaw (g : Equiv.Perm α) ∈ iterated i.1.1 i.2 := by
          intro g
          change inCoordinates eRaw (g : Equiv.Perm α) ∈
            ConcreteWreathAction.wreath (CanonicalAffineFamily.container (Fintype.card β) a)
              (iterated j.1.1 j.2)
          exact product_coordinates_mem D P Q
            (CanonicalAffineFamily.container (Fintype.card β) a) (iterated j.1.1 j.2)
            eP eTail (BlockSystemCoordinates.coordinates D s hInv x₀ htrans)
            ha hTail (BlockSystemCoordinates.uniform_transporter_equations D s hInv x₀ htrans) g
        refine ⟨i, (label i.1).symm.trans eRaw, ?_⟩
        intro g
        exact label_coverage i eRaw (g : Equiv.Perm α) (hRaw g)
      · letI : Subsingleton α := ⟨by
          intro x y
          by_contra hxy
          exact hnt ⟨⟨x, y, hxy⟩⟩⟩
        let e₀ : α ≃ PUnit := {
          toFun := fun _ => PUnit.unit
          invFun := fun _ => x₀
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
        }
        have hcard : Fintype.card α = 1 := by
          simpa using Fintype.card_congr e₀
        let l : Chain n := ⟨[], by
          constructor
          · intro q hq
            simp at hq
          · exact hcard.symm.trans hn⟩
        let i : Index n := ⟨l, PUnit.unit⟩
        let e : Fin n ≃ α := (Fintype.equivFinOfCardEq hn).symm
        refine ⟨i, e, ?_⟩
        intro g
        have hg : (g : Equiv.Perm α) = 1 := by
          apply Equiv.ext
          intro x
          exact Subsingleton.elim _ _
        change inCoordinatesHom e (g : Equiv.Perm α) ∈ container n i
        rw [hg, map_one]
        exact (container n i).one_mem

/-- Coverage at the action's own finite cardinality. -/
theorem covers_transitive {α : Type u} [Fintype α] [Nonempty α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (htrans : PrimitiveSolubleAction.IsTransitive D) :
    ∃ (i : Index (Fintype.card α)) (e : Fin (Fintype.card α) ≃ α),
      ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ container (Fintype.card α) i :=
  covers_transitive_of_card (Fintype.card α) α D htrans rfl

/-- The coverage interface also accepts `Finite` and uses `Nat.card`. -/
theorem covers_transitive_natCard {α : Type u} [Finite α] [Nonempty α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (htrans : PrimitiveSolubleAction.IsTransitive D) :
    ∃ (i : Index (Nat.card α)) (e : Fin (Nat.card α) ≃ α),
      ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ container (Nat.card α) i := by
  letI : Fintype α := Fintype.ofFinite α
  simpa only [Nat.card_eq_fintype_card] using covers_transitive D htrans

theorem family_covers_transitive {α : Type u} [Fintype α] [Nonempty α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (htrans : PrimitiveSolubleAction.IsTransitive D) (n : ℕ) (hn : Fintype.card α = n) :
    ∃ H ∈ family n, ∃ e : Fin n ≃ α,
      ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ H := by
  obtain ⟨i, e, hi⟩ := covers_transitive_of_card n α D htrans hn
  exact ⟨container n i, ⟨i, rfl⟩, e, hi⟩

/--
The actual finite canonical family has the exponential bound, soluble transitive
members, and coverage up to one equivalence for every nonempty degree-n action.
-/
theorem coarse_container_family (n : ℕ) :
    ∃ 𝓕 : Set (Subgroup (Equiv.Perm (Fin n))),
      Finite 𝓕 ∧ Nat.card 𝓕 ≤ 2 ^ (65 * n) ∧
      (∀ H ∈ 𝓕, Group.IsSolvable H ∧
        (∀ x y : Fin n, ∃ g : H, (g : Equiv.Perm (Fin n)) x = y)) ∧
      (∀ (α : Type u) [Fintype α] [Nonempty α]
        (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D],
        PrimitiveSolubleAction.IsTransitive D → Fintype.card α = n →
        ∃ H ∈ 𝓕, ∃ e : Fin n ≃ α,
          ∀ g : D, inCoordinates e (g : Equiv.Perm α) ∈ H) := by
  refine ⟨family n, inferInstance, card_family_le n, family_properties n, ?_⟩
  intro α hfin hne D hsolv htrans hn
  letI : Fintype α := hfin
  letI : Nonempty α := hne
  letI : Group.IsSolvable D := hsolv
  exact family_covers_transitive D htrans n hn

end IteratedAffineContainers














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


namespace LabelledOrbitFamilyCount

open scoped BigOperators

/-- The actual fiber of a quotient block of the labelled n-point set. -/
def Fiber {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s) :=
  {x : Fin n // Quotient.mk s x = q}

instance quotient_finite {n : ℕ} (s : Setoid (Fin n)) : Finite (Quotient s) := by
  classical
  letI : Fintype (Quotient s) := Quotient.fintype s
  infer_instance

instance fiber_finite {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s) :
    Finite (Fiber s q) := by
  change Finite {x : Fin n // Quotient.mk s x = q}
  infer_instance

instance fiber_nonempty {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s) :
    Nonempty (Fiber s q) := by
  obtain ⟨x, hx⟩ := LabelledPartitionCount.exists_quotient_representative s q
  exact ⟨⟨x, hx⟩⟩

/-- The dependent sum of the actual quotient fibers is the original labelled set. -/
def totalEquiv {n : ℕ} (s : Setoid (Fin n)) :
    (Σ q : Quotient s, Fiber s q) ≃ Fin n where
  toFun z := z.2.1
  invFun x := ⟨Quotient.mk s x, ⟨x, rfl⟩⟩
  left_inv := by
    rintro ⟨q, ⟨x, hx⟩⟩
    cases hx
    rfl
  right_inv := fun _ => rfl

theorem totalEquiv_apply {n : ℕ} (s : Setoid (Fin n))
    (z : Σ q : Quotient s, Fiber s q) : totalEquiv s z = z.2.1 := rfl

theorem totalEquiv_symm_apply {n : ℕ} (s : Setoid (Fin n)) (x : Fin n) :
    (totalEquiv s).symm x = ⟨Quotient.mk s x, ⟨x, rfl⟩⟩ := rfl

theorem total_card {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card (Σ q : Quotient s, Fiber s q) = n := by
  simpa only [Nat.card_fin] using Nat.card_congr (totalEquiv s)

/-- Fixed labels on each actual fiber are not additional index choices. -/
noncomputable def fiberLabel {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s) :
    Fin (Nat.card (Fiber s q)) ≃ Fiber s q := by
  letI : Fintype (Fiber s q) := Fintype.ofFinite _
  have hcard : Fintype.card (Fiber s q) = Nat.card (Fiber s q) := by
    simp only [Nat.card_eq_fintype_card]
  exact (Fintype.equivFinOfCardEq hcard).symm

theorem fiber_card_pos {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s) :
    0 < Nat.card (Fiber s q) := by
  letI : Fintype (Fiber s q) := Fintype.ofFinite _
  have h : 0 < Fintype.card (Fiber s q) := Fintype.card_pos
  simpa only [Nat.card_eq_fintype_card] using h

/-- The fiber degrees add to n, including the empty quotient at n=0. -/
theorem sum_fiber_cards {n : ℕ} (s : Setoid (Fin n)) [Fintype (Quotient s)] :
    (∑ q : Quotient s, Nat.card (Fiber s q)) = n := by
  classical
  letI : ∀ q : Quotient s, Fintype (Fiber s q) := fun q => Fintype.ofFinite _
  have h : Fintype.card (Σ q : Quotient s, Fiber s q) = n := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (totalEquiv s)
  simpa only [Fintype.card_sigma, Nat.card_eq_fintype_card] using h

/-- A product of factor bounds adds the actual degree weights. -/
theorem prod_le_two_pow_weighted_sum {ι : Type*}
    (s : Finset ι) (a m : ι → ℕ) (c : ℕ)
    (h : ∀ i : ι, a i ≤ 2 ^ (c * m i)) :
    (∏ i ∈ s, a i) ≤ 2 ^ (c * (∑ i ∈ s, m i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      calc
        a i * (∏ j ∈ s, a j) ≤
            2 ^ (c * m i) * 2 ^ (c * (∑ j ∈ s, m j)) := Nat.mul_le_mul (h i) ih
        _ = 2 ^ (c * (m i + ∑ j ∈ s, m j)) := by
          rw [← pow_add, Nat.mul_add]

/-- Each actual block chooses one of the proved transitive container indices. -/
abbrev ContainerChoices {n : ℕ} (s : Setoid (Fin n)) :=
  ∀ q : Quotient s, IteratedAffineContainers.Index (Nat.card (Fiber s q))

/-- Each block also records a permutation of its actual fiber. -/
abbrev PermutationChoices {n : ℕ} (s : Setoid (Fin n)) :=
  ∀ q : Quotient s, Equiv.Perm (Fiber s q)

abbrev LocalIndex {n : ℕ} (s : Setoid (Fin n)) :=
  ContainerChoices s × PermutationChoices s

instance container_choices_finite {n : ℕ} (s : Setoid (Fin n)) :
    Finite (ContainerChoices s) := inferInstance

instance permutation_choices_finite {n : ℕ} (s : Setoid (Fin n)) :
    Finite (PermutationChoices s) := inferInstance

instance local_index_finite {n : ℕ} (s : Setoid (Fin n)) :
    Finite (LocalIndex s) := inferInstance

/-- All fiber choices together contribute at most 2^(65*n); no fiber≥2 premise. -/
theorem card_container_choices_le {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card (ContainerChoices s) ≤ 2 ^ (65 * n) := by
  classical
  letI : Fintype (Quotient s) := Fintype.ofFinite _
  letI : ∀ q : Quotient s,
      Fintype (IteratedAffineContainers.Index (Nat.card (Fiber s q))) :=
    fun q => Fintype.ofFinite _
  have hcard : Nat.card (ContainerChoices s) =
      ∏ q : Quotient s, Nat.card (IteratedAffineContainers.Index (Nat.card (Fiber s q))) := by
    change Nat.card (∀ q : Quotient s,
      IteratedAffineContainers.Index (Nat.card (Fiber s q))) = _
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi]
  calc
    Nat.card (ContainerChoices s) =
        ∏ q : Quotient s, Nat.card (IteratedAffineContainers.Index (Nat.card (Fiber s q))) := hcard
    _ ≤ 2 ^ (65 * (∑ q : Quotient s, Nat.card (Fiber s q))) :=
      prod_le_two_pow_weighted_sum Finset.univ
        (fun q => Nat.card (IteratedAffineContainers.Index (Nat.card (Fiber s q))))
        (fun q => Nat.card (Fiber s q)) 65
        (fun q => IteratedAffineContainers.card_index_le (Nat.card (Fiber s q)))
    _ = 2 ^ (65 * n) := by rw [sum_fiber_cards s]

/-- Independent fiber permutations inject into all permutations of the n points. -/
theorem card_permutation_choices_le {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card (PermutationChoices s) ≤ Nat.factorial n := by
  calc
    Nat.card (PermutationChoices s) ≤ Nat.factorial (Nat.card (Σ q : Quotient s, Fiber s q)) :=
      LabelledPartitionCount.card_fiber_permutations_le_factorial (Quotient s) (Fiber s)
    _ = Nat.factorial n := by rw [total_card s]

theorem card_local_index_le {n : ℕ} (s : Setoid (Fin n)) :
    Nat.card (LocalIndex s) ≤ 2 ^ (65 * n) * Nat.factorial n := by
  calc
    Nat.card (LocalIndex s) = Nat.card (ContainerChoices s) * Nat.card (PermutationChoices s) := by
      simp only [LocalIndex, Nat.card_prod]
    _ ≤ 2 ^ (65 * n) * Nat.factorial n :=
      Nat.mul_le_mul (card_container_choices_le s) (card_permutation_choices_le s)

instance setoids_finite (n : ℕ) : Finite (Setoid (Fin n)) :=
  LabelledPartitionCount.finite_setoids (Fin n)

/-- The concrete labelled index consists of an actual partition and actual local choices. -/
abbrev Index (n : ℕ) := Σ s : Setoid (Fin n), LocalIndex s

instance index_finite (n : ℕ) : Finite (Index n) := inferInstance

theorem card_index_le (n : ℕ) :
    Nat.card (Index n) ≤ n ^ n * Nat.factorial n * 2 ^ (65 * n) := by
  calc
    Nat.card (Index n) ≤ Nat.card (Setoid (Fin n)) * (2 ^ (65 * n) * Nat.factorial n) :=
      FiniteDependentFamilyCount.card_sigma_le_const (Setoid (Fin n))
        (fun s => LocalIndex s) (2 ^ (65 * n) * Nat.factorial n) (fun s => card_local_index_le s)
    _ ≤ n ^ n * (2 ^ (65 * n) * Nat.factorial n) :=
      Nat.mul_le_mul_right _ (LabelledPartitionCount.card_partitions_fin_le n)
    _ = n ^ n * Nat.factorial n * 2 ^ (65 * n) := by ring

/-- A singleton fiber uses the empty transitive degree chain. -/
theorem singleton_fiber_choice {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s)
    (hq : Nat.card (Fiber s q) = 1) :
    Nonempty (IteratedAffineContainers.Index (Nat.card (Fiber s q))) := by
  rw [hq]
  exact ⟨IteratedAffineContainers.emptyIndex⟩

/-- At degree zero the quotient has no blocks, so the local choice product is empty. -/
noncomputable def emptyIndex : Index 0 := by
  let s : Setoid (Fin 0) := {
    r := fun _ _ => True
    iseqv := {
      refl := fun _ => True.intro
      symm := fun {x y} _ => True.intro
      trans := fun {x y z} _ _ => True.intro
    }
  }
  have hnone : ∀ q : Quotient s, False := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    exact Fin.elim0 x
  exact ⟨s, (fun q => False.elim (hnone q)), (fun _ => 1)⟩

theorem card_index_zero : Nat.card (Index 0) = 1 := by
  letI : Fintype (Index 0) := Fintype.ofFinite _
  have hpos : 0 < Nat.card (Index 0) := by
    have h : 0 < Fintype.card (Index 0) := Fintype.card_pos_iff.mpr ⟨emptyIndex⟩
    simpa only [Nat.card_eq_fintype_card] using h
  have hupper : Nat.card (Index 0) ≤ 1 := by simpa using card_index_le 0
  omega

/-- Any actual builder on this concrete finite index inherits the same image bound. -/
theorem card_constructed_family_le {T : Type*} (n : ℕ) (build : Index n → T) :
    Nat.card (Set.range build) ≤ n ^ n * Nat.factorial n * 2 ^ (65 * n) :=
  (FiniteDependentFamilyCount.card_range_le (Index n) T build).trans (card_index_le n)

end LabelledOrbitFamilyCount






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










namespace LabelledOrbitContainers

open scoped Classical
open TranslationNormalizerAffine
open LabelledOrbitFamilyCount

universe u v

abbrev LabelledIndex (n : ℕ) := LabelledOrbitFamilyCount.Index n

/-- Undoing one coordinate conjugation is exactly subgroup-map membership. -/
theorem mem_conjugate_iff {X : Type u} {Y : Type v}
    (H : Subgroup (Equiv.Perm X)) (e : X ≃ Y) (g : Equiv.Perm Y) :
    g ∈ H.map (inCoordinatesHom e.symm) ↔ inCoordinates e g ∈ H := by
  constructor
  · rintro ⟨h, hh, heq⟩
    have hc := congrArg (inCoordinates e) heq
    change inCoordinates e (inCoordinates e.symm h) = inCoordinates e g at hc
    rw [IteratedAffineContainers.inCoordinates_symm_cancel] at hc
    rw [← hc]
    exact hh
  · intro hg
    refine ⟨inCoordinates e g, hg, ?_⟩
    change inCoordinates e.symm (inCoordinates e g) = g
    exact IteratedAffineContainers.inCoordinates_symm_cancel e.symm g

/-- Conjugation carries the actual orbit relation through the coordinate map. -/
theorem conjugate_orbit_iff {X : Type u} {Y : Type v}
    (H : Subgroup (Equiv.Perm X)) (e : X ≃ Y) (x y : Y) :
    (∃ g : H.map (inCoordinatesHom e.symm), (g : Equiv.Perm Y) x = y) ↔
      ∃ h : H, (h : Equiv.Perm X) (e.symm x) = e.symm y := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨⟨inCoordinates e (g : Equiv.Perm Y),
      (mem_conjugate_iff H e (g : Equiv.Perm Y)).1 g.2⟩, ?_⟩
    change e.symm ((g : Equiv.Perm Y) (e (e.symm x))) = e.symm y
    rw [e.apply_symm_apply, hg]
  · rintro ⟨h, hh⟩
    refine ⟨⟨inCoordinatesHom e.symm (h : Equiv.Perm X),
      ⟨(h : Equiv.Perm X), h.2, rfl⟩⟩, ?_⟩
    change e ((h : Equiv.Perm X) (e.symm x)) = y
    rw [hh, e.apply_symm_apply]

/-- The fixed fiber label followed by the one counted fiber permutation. -/
noncomputable def localEquiv {n : ℕ} (i : LabelledIndex n) (q : Quotient i.1) :
    Fin (Nat.card (Fiber i.1 q)) ≃ Fiber i.1 q :=
  (fiberLabel i.1 q).trans (i.2.2 q)

/-- An actual transitive coarse container, now acting on its actual partition fiber. -/
noncomputable def localContainer {n : ℕ} (i : LabelledIndex n) (q : Quotient i.1) :
    Subgroup (Equiv.Perm (Fiber i.1 q)) :=
  (IteratedAffineContainers.container (Nat.card (Fiber i.1 q)) (i.2.1 q)).map
    (inCoordinatesHom (localEquiv i q).symm)

theorem localContainer_isSolvable {n : ℕ} (i : LabelledIndex n) (q : Quotient i.1) :
    Group.IsSolvable (localContainer i q) := by
  letI : Group.IsSolvable
      (IteratedAffineContainers.container (Nat.card (Fiber i.1 q)) (i.2.1 q)) :=
    IteratedAffineContainers.container_isSolvable _ _
  exact CanonicalAffineFamily.subgroup_map_isSolvable
    (IteratedAffineContainers.container (Nat.card (Fiber i.1 q)) (i.2.1 q))
    (inCoordinatesHom (localEquiv i q).symm)

theorem localContainer_transitive {n : ℕ} (i : LabelledIndex n) (q : Quotient i.1)
    (x y : Fiber i.1 q) :
    ∃ g : localContainer i q, (g : Equiv.Perm (Fiber i.1 q)) x = y := by
  exact (conjugate_orbit_iff
    (IteratedAffineContainers.container (Nat.card (Fiber i.1 q)) (i.2.1 q))
    (localEquiv i q) x y).2
      (IteratedAffineContainers.container_transitive _ _
        ((localEquiv i q).symm x) ((localEquiv i q).symm y))

/-- The actual direct product on quotient fibers, transported back to the n labels. -/
noncomputable def container (n : ℕ) (i : LabelledIndex n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  (OrbitContainerAssembly.productContainer (localContainer i)).map
    (inCoordinatesHom (totalEquiv i.1).symm)

theorem container_isSolvable (n : ℕ) (i : LabelledIndex n) :
    Group.IsSolvable (container n i) := by
  letI : ∀ q : Quotient i.1, Group.IsSolvable (localContainer i q) :=
    fun q => localContainer_isSolvable i q
  letI : Group.IsSolvable (OrbitContainerAssembly.productContainer (localContainer i)) :=
    OrbitContainerAssembly.productContainer_isSolvable (localContainer i)
  exact CanonicalAffineFamily.subgroup_map_isSolvable
    (OrbitContainerAssembly.productContainer (localContainer i))
    (inCoordinatesHom (totalEquiv i.1).symm)

/-- Each constructed group's actual orbits are exactly the specified partition.
This assertion does not extend to an arbitrary subgroup of that group. -/
theorem container_orbit_iff (n : ℕ) (i : LabelledIndex n) (x y : Fin n) :
    (∃ g : container n i, (g : Equiv.Perm (Fin n)) x = y) ↔ i.1.r x y := by
  have hprod := OrbitContainerAssembly.productContainer_orbit_iff (localContainer i)
    (localContainer_transitive i) ((totalEquiv i.1).symm x) ((totalEquiv i.1).symm y)
  have hconj := conjugate_orbit_iff
    (OrbitContainerAssembly.productContainer (localContainer i)) (totalEquiv i.1) x y
  change (∃ g : container n i, (g : Equiv.Perm (Fin n)) x = y) ↔
    (∃ g : OrbitContainerAssembly.productContainer (localContainer i),
      (g : Equiv.Perm (Σ q : Quotient i.1, Fiber i.1 q))
        ((totalEquiv i.1).symm x) = (totalEquiv i.1).symm y) at hconj
  refine hconj.trans (hprod.trans ?_)
  change Quotient.mk i.1 x = Quotient.mk i.1 y ↔ i.1.r x y
  exact ⟨Quotient.exact, Quotient.sound⟩

theorem container_orbitRelation_eq (n : ℕ) (i : LabelledIndex n) :
    OrbitContainerAssembly.orbitRelation (container n i) = i.1 := by
  apply Setoid.ext
  intro x y
  exact container_orbit_iff n i x y

/-- The finite family consists of the actual constructed subgroups. -/
def family (n : ℕ) : Set (Subgroup (Equiv.Perm (Fin n))) := Set.range (container n)

instance family_finite (n : ℕ) : Finite (family n) := by
  let onto : LabelledIndex n → family n := fun i => ⟨container n i, ⟨i, rfl⟩⟩
  have honto : Function.Surjective onto := by
    rintro ⟨H, i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  exact Finite.of_surjective onto honto

theorem card_family_le (n : ℕ) :
    Nat.card (family n) ≤ n ^ n * Nat.factorial n * 2 ^ (65 * n) :=
  LabelledOrbitFamilyCount.card_constructed_family_le n (container n)

theorem family_isSolvable (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : H ∈ family n) : Group.IsSolvable H := by
  obtain ⟨i, rfl⟩ := hH
  exact container_isSolvable n i

/-- Every possible fiber coordinate map is represented by exactly the allowed
form, a fixed label followed by one actual-fiber permutation. -/
theorem fixed_label_absorbs_equiv {n : ℕ} (s : Setoid (Fin n)) (q : Quotient s)
    (e : Fin (Nat.card (Fiber s q)) ≃ Fiber s q) :
    (fiberLabel s q).trans ((fiberLabel s q).symm.trans e) = e := by
  apply Equiv.ext
  intro x
  exact congrArg e ((fiberLabel s q).symm_apply_apply x)

/-- The generic quotient-fiber coordinates agree with the actual-orbit coordinates. -/
theorem totalEquiv_orbitRelation {n : ℕ} (D : Subgroup (Equiv.Perm (Fin n))) :
    totalEquiv (OrbitContainerAssembly.orbitRelation D) =
      OrbitContainerAssembly.orbitCoordinates D := by
  apply Equiv.ext
  intro z
  rfl

/-- Every soluble subgroup is contained in a counted container whose chosen
partition is the original subgroup's actual orbit relation. No transitivity of
arbitrary subgroups of a container is assumed. -/
theorem covers_soluble_exact_partition {n : ℕ}
    (D : Subgroup (Equiv.Perm (Fin n))) [Group.IsSolvable D] :
    ∃ i : LabelledIndex n,
      i.1 = OrbitContainerAssembly.orbitRelation D ∧ D ≤ container n i := by
  classical
  let s : Setoid (Fin n) := OrbitContainerAssembly.orbitRelation D
  have hcover : ∀ q : Quotient s,
      ∃ (c : IteratedAffineContainers.Index (Nat.card (Fiber s q)))
        (e : Fin (Nat.card (Fiber s q)) ≃ Fiber s q),
        ∀ g : OrbitContainerAssembly.orbitImage D q,
          inCoordinates e (g : Equiv.Perm (Fiber s q)) ∈
            IteratedAffineContainers.container (Nat.card (Fiber s q)) c := by
    intro q
    letI : Nonempty (OrbitContainerAssembly.OrbitFiber D q) :=
      OrbitContainerAssembly.orbitFiber_nonempty D q
    letI : Group.IsSolvable (OrbitContainerAssembly.orbitImage D q) :=
      OrbitContainerAssembly.orbitImage_isSolvable D q
    exact IteratedAffineContainers.covers_transitive_natCard
      (OrbitContainerAssembly.orbitImage D q)
      (OrbitContainerAssembly.orbitImage_transitive D q)
  choose c e he using hcover
  let p : PermutationChoices s := fun q => (fiberLabel s q).symm.trans (e q)
  let i : LabelledIndex n := ⟨s, c, p⟩
  have hlabel (q : Quotient s) : localEquiv i q = e q :=
    fixed_label_absorbs_equiv s q (e q)
  have hC : ∀ q : OrbitContainerAssembly.OrbitIndex D,
      OrbitContainerAssembly.orbitImage D q ≤ localContainer i q := by
    intro q f hf
    apply (mem_conjugate_iff
      (IteratedAffineContainers.container (Nat.card (Fiber s q)) (c q))
      (localEquiv i q) f).2
    rw [hlabel q]
    exact he q ⟨f, hf⟩
  refine ⟨i, rfl, ?_⟩
  intro g hg
  apply (mem_conjugate_iff (OrbitContainerAssembly.productContainer (localContainer i))
    (totalEquiv i.1) g).2
  change inCoordinates (totalEquiv (OrbitContainerAssembly.orbitRelation D)) g ∈
    OrbitContainerAssembly.productContainer (localContainer i)
  rw [totalEquiv_orbitRelation D]
  exact (OrbitContainerAssembly.covered_by_orbit_product D (localContainer i) hC)
    ⟨g, hg, rfl⟩

theorem covers_soluble_exact_orbit_relation {n : ℕ}
    (D : Subgroup (Equiv.Perm (Fin n))) [Group.IsSolvable D] :
    ∃ i : LabelledIndex n, D ≤ container n i ∧
      OrbitContainerAssembly.orbitRelation (container n i) =
        OrbitContainerAssembly.orbitRelation D := by
  obtain ⟨i, hi, hD⟩ := covers_soluble_exact_partition D
  exact ⟨i, hD, (container_orbitRelation_eq n i).trans hi⟩

theorem covers_soluble_same_orbits {n : ℕ}
    (D : Subgroup (Equiv.Perm (Fin n))) [Group.IsSolvable D] :
    ∃ i : LabelledIndex n, D ≤ container n i ∧
      ∀ x y : Fin n,
        (∃ g : D, (g : Equiv.Perm (Fin n)) x = y) ↔
          ∃ g : container n i, (g : Equiv.Perm (Fin n)) x = y := by
  obtain ⟨i, hi, hD⟩ := covers_soluble_exact_partition D
  refine ⟨i, hD, ?_⟩
  intro x y
  have h := container_orbit_iff n i x y
  rw [hi] at h
  exact h.symm

theorem family_covers_soluble {n : ℕ}
    (D : Subgroup (Equiv.Perm (Fin n))) [Group.IsSolvable D] :
    ∃ H ∈ family n, D ≤ H ∧
      OrbitContainerAssembly.orbitRelation H = OrbitContainerAssembly.orbitRelation D := by
  obtain ⟨i, hD, horbits⟩ := covers_soluble_exact_orbit_relation D
  exact ⟨container n i, ⟨i, rfl⟩, hD, horbits⟩

/-- An actual universal family, including n=0, with the proved cardinal bound
and exact preservation of each covered subgroup's orbit partition. -/
theorem labelled_orbit_container_family (n : ℕ) :
    ∃ 𝓕 : Set (Subgroup (Equiv.Perm (Fin n))),
      Finite 𝓕 ∧ Nat.card 𝓕 ≤ n ^ n * Nat.factorial n * 2 ^ (65 * n) ∧
      (∀ H ∈ 𝓕, Group.IsSolvable H) ∧
      (∀ (D : Subgroup (Equiv.Perm (Fin n))) [Group.IsSolvable D],
        ∃ H ∈ 𝓕, D ≤ H ∧
          OrbitContainerAssembly.orbitRelation H =
            OrbitContainerAssembly.orbitRelation D) := by
  refine ⟨family n, inferInstance, card_family_le n, family_isSolvable n, ?_⟩
  intro D _
  exact family_covers_soluble D

/-- On the empty labelled set every actual constructed group is the unique
permutation subgroup; the global family is not empty. -/
theorem container_zero_eq_top (i : LabelledIndex 0) : container 0 i = ⊤ := by
  apply le_antisymm le_top
  intro g _
  have hg : g = 1 := by
    apply Equiv.ext
    intro x
    exact Fin.elim0 x
  rw [hg]
  exact (container 0 i).one_mem

theorem card_family_zero : Nat.card (family 0) = 1 := by
  letI : Nonempty (family 0) :=
    ⟨⟨container 0 LabelledOrbitFamilyCount.emptyIndex,
      ⟨LabelledOrbitFamilyCount.emptyIndex, rfl⟩⟩⟩
  letI : Fintype (family 0) := Fintype.ofFinite _
  have hpos : 0 < Nat.card (family 0) := by
    have h : 0 < Fintype.card (family 0) := Fintype.card_pos
    simpa only [Nat.card_eq_fintype_card] using h
  have hupper : Nat.card (family 0) ≤ 1 := by simpa using card_family_le 0
  omega

end LabelledOrbitContainers














namespace BoundedOrbitCounting

section Reconstruction

variable {G B I : Type*} [Group G] [Group B]

/-- A subgroup is recovered from its kernel intersection and a sub-subgroup
whose image covers its image.  Neither group needs to be finite. -/
theorem eq_inf_ker_sup_of_lifts
    (π : G →* B) (K L : Subgroup G) (hLK : L ≤ K)
    (hlift : ∀ g ∈ K, ∃ l ∈ L, π l = π g) :
    K = (K ⊓ π.ker) ⊔ L := by
  apply le_antisymm
  · intro g hg
    obtain ⟨l, hl, hπ⟩ := hlift g hg
    have hker : g * l⁻¹ ∈ K ⊓ π.ker := by
      refine ⟨K.mul_mem hg (K.inv_mem (hLK hl)), ?_⟩
      change π (g * l⁻¹) = 1
      rw [map_mul, map_inv, hπ, mul_inv_cancel]
    have hproduct : (g * l⁻¹) * l ∈ (K ⊓ π.ker) ⊔ L :=
      ((K ⊓ π.ker) ⊔ L).mul_mem (Subgroup.mem_sup_left hker) (Subgroup.mem_sup_right hl)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hproduct
  · exact sup_le inf_le_left hLK

/-- A convenient image-equality version of the preceding elementary lemma. -/
theorem eq_inf_ker_sup_of_map_eq
    (π : G →* B) (K L : Subgroup G) (hLK : L ≤ K)
    (hmap : L.map π = K.map π) :
    K = (K ⊓ π.ker) ⊔ L := by
  apply eq_inf_ker_sup_of_lifts π K L hLK
  intro g hg
  have himage : π g ∈ K.map π := ⟨g, hg, rfl⟩
  rw [← hmap] at himage
  exact himage

/-- A tuple in `K` whose projected values generate `K.map π` reconstructs `K`.
The index type is arbitrary; finiteness enters only in the later count. -/
theorem eq_inf_ker_sup_closure_of_projected_generators
    (π : G →* B) (K : Subgroup G) (x : I → G)
    (hx : ∀ i, x i ∈ K)
    (hgen : Subgroup.closure (Set.range (fun i => π (x i))) = K.map π) :
    K = (K ⊓ π.ker) ⊔ Subgroup.closure (Set.range x) := by
  have hLK : Subgroup.closure (Set.range x) ≤ K := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact hx i
  have himage : K.map π ≤ (Subgroup.closure (Set.range x)).map π := by
    rw [← hgen]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨x i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
  apply eq_inf_ker_sup_of_lifts π K _ hLK
  intro g hg
  exact himage (show π g ∈ K.map π from ⟨g, hg, rfl⟩)

/-- Lift an indexed generating family of the actual image of `K`.
No preselected lifts, nonempty index type, or finite-generation instance
is needed.  In particular this includes the empty tuple. -/
theorem exists_lifted_generators
    (π : G →* B) (K : Subgroup G) (y : I → B)
    (hy : Subgroup.closure (Set.range y) = K.map π) :
    ∃ x : I → G, (∀ i, x i ∈ K) ∧ (∀ i, π (x i) = y i) ∧
      K = (K ⊓ π.ker) ⊔ Subgroup.closure (Set.range x) := by
  classical
  have hlift : ∀ i, ∃ g ∈ K, π g = y i := by
    intro i
    have hi : y i ∈ Subgroup.closure (Set.range y) :=
      Subgroup.subset_closure ⟨i, rfl⟩
    rw [hy] at hi
    exact hi
  choose x hx hxy using hlift
  refine ⟨x, hx, hxy, ?_⟩
  apply eq_inf_ker_sup_closure_of_projected_generators π K x hx
  have hxyfun : (fun i => π (x i)) = y := funext hxy
  rw [hxyfun, hy]

/-- Identity padding turns a tuple of length at most `k` into one of
length exactly `k`, without changing the subgroup it generates. -/
theorem exists_pad_generating_tuple {j k : ℕ} (hjk : j ≤ k) (x : Fin j → G) :
    ∃ y : Fin k → G,
      Subgroup.closure (Set.range y) = Subgroup.closure (Set.range x) := by
  classical
  let y : Fin k → G := fun i => if hi : i.1 < j then x ⟨i.1, hi⟩ else 1
  refine ⟨y, le_antisymm ?_ ?_⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    dsimp only [y]
    split_ifs with hi
    · exact Subgroup.subset_closure ⟨⟨i.1, hi⟩, rfl⟩
    · exact (Subgroup.closure (Set.range x)).one_mem
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 hjk⟩, ?_⟩
    dsimp only [y]
    rw [dif_pos i.2]

end Reconstruction

section FiniteCounting

variable {G B T : Type*} [Group G] [Group B] [Finite G]

/-- A family of subgroups described by a seed and a tuple has at most as
many members as parameter pairs.  The family need not contain every
subgroup produced by a parameter pair. -/
theorem card_family_le_seed_mul_pow [Finite T]
    (P : Subgroup G → Prop) (seed : T → Subgroup G) (k : ℕ)
    (hrep : ∀ K : {K : Subgroup G // P K},
      ∃ t : T, ∃ x : Fin k → G,
        seed t ⊔ Subgroup.closure (Set.range x) = K.1) :
    Nat.card {K : Subgroup G // P K} ≤ Nat.card T * (Nat.card G) ^ k := by
  classical
  choose t x hrep' using hrep
  let code : {K : Subgroup G // P K} → T × (Fin k → G) :=
    fun K => (t K, x K)
  let decode : T × (Fin k → G) → Subgroup G :=
    fun p => seed p.1 ⊔ Subgroup.closure (Set.range p.2)
  have hcode : Function.Injective code := by
    intro K L heq
    apply Subtype.ext
    calc
      K.1 = decode (code K) := (hrep' K).symm
      _ = decode (code L) := congrArg decode heq
      _ = L.1 := hrep' L
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using
    (Nat.card_le_card_of_injective code hcode)

/-- The general finite kernel-plus-lifts count.  `Q` describes admissible
kernel intersections inside `G`.  Only the actual images of members of
the family are assumed to have a generating tuple of length `k`. -/
theorem card_family_le_kernel_mul_pow
    (π : G →* B) (P Q : Subgroup G → Prop) (k : ℕ)
    (hker : ∀ K, P K → Q (K ⊓ π.ker))
    (hgen : ∀ K, P K → ∃ y : Fin k → B,
      Subgroup.closure (Set.range y) = K.map π) :
    Nat.card {K : Subgroup G // P K} ≤
      Nat.card {H : Subgroup G // Q H} * (Nat.card G) ^ k := by
  apply card_family_le_seed_mul_pow P
    (fun H : {H : Subgroup G // Q H} => H.1) k
  intro K
  obtain ⟨y, hy⟩ := hgen K.1 K.2
  obtain ⟨x, _hx, _hxy, hrec⟩ := exists_lifted_generators π K.1 y hy
  exact ⟨⟨K.1 ⊓ π.ker, hker K.1 K.2⟩, x, hrec.symm⟩

end FiniteCounting

section Product

variable (A B : Type*) [Group A] [Group B]

/-- Local definitions avoid depending on product-homomorphism naming. -/
def firstHom : A →* A × B where
  toFun a := (a, 1)
  map_one' := rfl
  map_mul' a b := by
    apply Prod.ext
    · rfl
    · exact (one_mul (1 : B)).symm

def secondHom : A × B →* B where
  toFun p := p.2
  map_one' := rfl
  map_mul' _ _ := rfl

variable {A B}

/-- The subgroup of the first factor represented by elements `(a,1)` in `K`. -/
def firstKernel (K : Subgroup (A × B)) : Subgroup A :=
  K.comap (firstHom A B)

theorem inf_secondKer_eq_firstKernel_map (K : Subgroup (A × B)) :
    K ⊓ (secondHom A B).ker = (firstKernel K).map (firstHom A B) := by
  ext p
  constructor
  · rintro ⟨hp, hpker⟩
    change p.2 = 1 at hpker
    have hp_eq : firstHom A B p.1 = p := Prod.ext rfl hpker.symm
    refine ⟨p.1, ?_, hp_eq⟩
    change firstHom A B p.1 ∈ K
    rw [hp_eq]
    exact hp
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩

/-- Product-specialized reconstruction in terms of a subgroup of `A`.
This is the code used by the bounded-orbit counting bridge. -/
theorem exists_product_kernel_lift_tuple
    {k : ℕ} (K : Subgroup (A × B)) (y : Fin k → B)
    (hy : Subgroup.closure (Set.range y) = K.map (secondHom A B)) :
    ∃ x : Fin k → A × B, (∀ i, x i ∈ K) ∧ (∀ i, (x i).2 = y i) ∧
      (firstKernel K).map (firstHom A B) ⊔
        Subgroup.closure (Set.range x) = K := by
  obtain ⟨x, hx, hxy, hrec⟩ := exists_lifted_generators (secondHom A B) K y hy
  refine ⟨x, hx, hxy, ?_⟩
  rw [inf_secondKer_eq_firstKernel_map] at hrec
  exact hrec.symm

/-- If the first-factor kernels belong to `Q` and every actual second
projection has a length-`k` generating tuple, this bounds the whole family.
There is no hypothesis that arbitrary subgroups of `B` are `k`-generated. -/
theorem card_product_subgroup_family [Finite A] [Finite B]
    (P : Subgroup (A × B) → Prop) (Q : Subgroup A → Prop) (k : ℕ)
    (hker : ∀ K, P K → Q (firstKernel K))
    (hgen : ∀ K, P K → ∃ y : Fin k → B,
      Subgroup.closure (Set.range y) = K.map (secondHom A B)) :
    Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card {H : Subgroup A // Q H} * (Nat.card A * Nat.card B) ^ k := by
  have hcount : Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card {H : Subgroup A // Q H} * (Nat.card (A × B)) ^ k := by
    apply card_family_le_seed_mul_pow P
      (fun H : {H : Subgroup A // Q H} => H.1.map (firstHom A B)) k
    intro K
    obtain ⟨y, hy⟩ := hgen K.1 K.2
    obtain ⟨x, _hx, _hxy, hrec⟩ := exists_product_kernel_lift_tuple K.1 y hy
    exact ⟨⟨firstKernel K.1, hker K.1 K.2⟩, x, hrec⟩
  simpa only [Nat.card_prod] using hcount

/-- The form directly used when every subgroup of the small-block
container is an admissible kernel. -/
theorem card_product_subgroup_family_all_kernels [Finite A] [Finite B]
    (P : Subgroup (A × B) → Prop) (k : ℕ)
    (hgen : ∀ K, P K → ∃ y : Fin k → B,
      Subgroup.closure (Set.range y) = K.map (secondHom A B)) :
    Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card (Subgroup A) * (Nat.card A * Nat.card B) ^ k := by
  have hcount : Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card (Subgroup A) * (Nat.card (A × B)) ^ k := by
    apply card_family_le_seed_mul_pow P
      (fun H : Subgroup A => H.map (firstHom A B)) k
    intro K
    obtain ⟨y, hy⟩ := hgen K.1 K.2
    obtain ⟨x, _hx, _hxy, hrec⟩ := exists_product_kernel_lift_tuple K.1 y hy
    exact ⟨firstKernel K.1, x, hrec⟩
  simpa only [Nat.card_prod] using hcount

/-- The same bound with an explicitly shorter generating tuple in the
hypothesis.  This is an API-free meaning of "generated by at most `k`
elements", suitable as the finite-generation input to the transfer. -/
theorem card_product_subgroup_family_of_short_generators [Finite A] [Finite B]
    (P : Subgroup (A × B) → Prop) (Q : Subgroup A → Prop) (k : ℕ)
    (hker : ∀ K, P K → Q (firstKernel K))
    (hgen : ∀ K, P K → ∃ j : ℕ, j ≤ k ∧ ∃ y : Fin j → B,
      Subgroup.closure (Set.range y) = K.map (secondHom A B)) :
    Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card {H : Subgroup A // Q H} * (Nat.card A * Nat.card B) ^ k := by
  apply card_product_subgroup_family P Q k hker
  intro K hK
  obtain ⟨j, hj, y, hy⟩ := hgen K hK
  obtain ⟨z, hz⟩ := exists_pad_generating_tuple hj y
  exact ⟨z, hz.trans hy⟩

end Product

end BoundedOrbitCounting









namespace BoundedOrbitExponent

/-- The small-support square and large-support linear cost fit inside the
ambient square. The discarded term is `d₁ * d₂`, which is nonnegative. -/
theorem degree_square_budget (d₁ d₂ n : ℕ) (hn : n = d₁ + d₂) :
    (d₁ : ℝ) ^ 2 + (n : ℝ) * d₂ ≤ (n : ℝ) ^ 2 := by
  have hn' : (n : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by exact_mod_cast hn
  rw [hn']
  nlinarith [mul_nonneg (Nat.cast_nonneg d₁ : (0 : ℝ) ≤ d₁)
    (Nat.cast_nonneg d₂ : (0 : ℝ) ≤ d₂)]

/-- A tuple of length at most `d₂ / 32`, together with the small-support
bound, preserves the exact quadratic coefficient `1 / 16`. -/
theorem small_large_exponent_budget (d₁ d₂ n k : ℕ)
    (hn : n = d₁ + d₂) (hk : 32 * k ≤ d₂)
    (g : ℕ → ℝ) (hg : Monotone g) :
    (d₁ : ℝ) ^ 2 / 16 + g d₁ + (2 * (n : ℝ)) * k ≤
      (n : ℝ) ^ 2 / 16 + g n := by
  have hd₁ : d₁ ≤ n := by omega
  have hg' : g d₁ ≤ g n := hg hd₁
  have hk' : (32 : ℝ) * k ≤ d₂ := by exact_mod_cast hk
  have hnk := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hquad := degree_square_budget d₁ d₂ n hn
  nlinarith

/-- Convert a finite kernel-plus-lifts counting bound to the exact real
exponential estimate. All structural and generator hypotheses are explicit. -/
theorem count_of_kernel_lifts (f a m d₁ d₂ n k : ℕ)
    (hn : n = d₁ + d₂) (hk : 32 * k ≤ d₂)
    (g : ℕ → ℝ) (hg : Monotone g)
    (hcount : f ≤ a * m ^ k)
    (ha : (a : ℝ) ≤ (2 : ℝ) ^ ((d₁ : ℝ) ^ 2 / 16 + g d₁))
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ))) :
    (f : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n) := by
  have hcount' : (f : ℝ) ≤ (a : ℝ) * (m : ℝ) ^ k := by
    exact_mod_cast hcount
  have hmpow : (m : ℝ) ^ k ≤ (2 : ℝ) ^ ((2 * (n : ℝ)) * (k : ℝ)) := by
    calc
      _ ≤ ((2 : ℝ) ^ (2 * (n : ℝ))) ^ k :=
        pow_le_pow_left₀ (by positivity) hm _
      _ = _ := by
        rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))
          (2 * (n : ℝ)) (k : ℝ),
          Real.rpow_natCast ((2 : ℝ) ^ (2 * (n : ℝ))) k]
  calc
    (f : ℝ) ≤ (a : ℝ) * (m : ℝ) ^ k := hcount'
    _ ≤ (2 : ℝ) ^ ((d₁ : ℝ) ^ 2 / 16 + g d₁) *
        (2 : ℝ) ^ ((2 * (n : ℝ)) * (k : ℝ)) :=
      mul_le_mul ha hmpow (by positivity) (by positivity)
    _ = (2 : ℝ) ^ ((d₁ : ℝ) ^ 2 / 16 + g d₁ +
        (2 * (n : ℝ)) * (k : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    _ ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact small_large_exponent_budget d₁ d₂ n k hn hk g hg

/-- The elementary container coefficient `65`, with the existing logarithm
estimate, contributes at most `73 * n * sqrt n` to the exponent. -/
theorem container_overhead_exponent (n : ℕ) (hn : 1 ≤ n)
    (l : ℝ) (hl : l ≤ 4 * Real.sqrt (n : ℝ)) :
    2 * (n : ℝ) * l + 65 * (n : ℝ) ≤
      73 * (n : ℝ) * Real.sqrt (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn'
  have hlog := mul_le_mul_of_nonneg_left hl
    (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)
  have hlinear := mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ 65 * (n : ℝ) by positivity)
  nlinarith

/-- Absorb the labelled-partition and container overhead without any
nonnegativity assumption on the error term. -/
theorem absorb_container_overhead (f n : ℕ) (hn : 1 ≤ n)
    (g l : ℝ) (hl : l ≤ 4 * Real.sqrt (n : ℝ))
    (hcount : (f : ℝ) ≤ (2 : ℝ) ^
      ((n : ℝ) ^ 2 / 16 + g + 2 * (n : ℝ) * l + 65 * (n : ℝ))) :
    (f : ℝ) ≤ (2 : ℝ) ^
      ((n : ℝ) ^ 2 / 16 + g + 73 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
  apply hcount.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hcost := container_overhead_exponent n hn l hl
  linarith

end BoundedOrbitExponent








namespace InvariantSupportSplit

open scoped Classical

universe u

variable {α : Type u} (H : Subgroup (Equiv.Perm α)) (P : α → Prop)
variable (hP : ∀ (g : H) (x : α), P x → P ((g : Equiv.Perm α) x))

theorem complement_invariant (g : H) (x : α) (hx : ¬ P x) :
    ¬ P ((g : Equiv.Perm α) x) := by
  intro h
  have hi := hP g⁻¹ ((g : Equiv.Perm α) x) h
  have hc : ((g⁻¹ : H) : Equiv.Perm α) ((g : Equiv.Perm α) x) = x :=
    (g : Equiv.Perm α).symm_apply_apply x
  rw [hc] at hi
  exact hx hi

/-- The two actual supports form a disjoint decomposition of the original points. -/
noncomputable def supportEquiv : α ≃ {x : α // P x} ⊕ {x : α // ¬ P x} := by
  classical
  exact {
    toFun := fun x => if hx : P x then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
    invFun := Sum.elim Subtype.val Subtype.val
    left_inv := fun x => by by_cases hx : P x <;> simp [hx]
    right_inv := fun z => by
      cases z with
      | inl x => simp [x.2]
      | inr x => simp [x.2]
  }

theorem card_supports [Finite α] :
    Nat.card {x : α // P x} + Nat.card {x : α // ¬ P x} = Nat.card α := by
  classical
  letI : Fintype α := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sum] using
    (Fintype.card_congr (supportEquiv P)).symm

/-- Restriction to a genuinely invariant support. -/
def restrictHom : H →* Equiv.Perm {x : α // P x} where
  toFun g := {
    toFun := fun x => ⟨(g : Equiv.Perm α) x.1, hP g x.1 x.2⟩
    invFun := fun x => ⟨((g⁻¹ : H) : Equiv.Perm α) x.1, hP g⁻¹ x.1 x.2⟩
    left_inv := fun x => Subtype.ext ((g : Equiv.Perm α).symm_apply_apply x.1)
    right_inv := fun x => Subtype.ext ((g : Equiv.Perm α).apply_symm_apply x.1)
  }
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

def restrictionImage : Subgroup (Equiv.Perm {x : α // P x}) :=
  (restrictHom H P hP).range

def restrictionOnto : H →* restrictionImage H P hP where
  toFun g := ⟨restrictHom H P hP g, ⟨g, rfl⟩⟩
  map_one' := Subtype.ext (restrictHom H P hP).map_one
  map_mul' g h := Subtype.ext ((restrictHom H P hP).map_mul g h)

theorem restrictionOnto_surjective : Function.Surjective (restrictionOnto H P hP) := by
  rintro ⟨f, g, hg⟩
  exact ⟨g, Subtype.ext hg⟩

theorem restrictionImage_isSolvable [Group.IsSolvable H] :
    Group.IsSolvable (restrictionImage H P hP) :=
  Group.isSolvable_of_surjective (restrictionOnto_surjective H P hP)

/-- Restricting a subgroup to an invariant support preserves its actual orbits
on that support, rather than enlarging them to the ambient group's orbits. -/
theorem restricted_orbit_mem_iff (D : Subgroup H) (x y : {x : α // P x}) :
    y ∈ MulAction.orbit (D.map (restrictHom H P hP)) x ↔
      y.1 ∈ MulAction.orbit (D.map H.subtype) x.1 := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg, heq⟩ := f.2
    refine ⟨⟨(g : Equiv.Perm α), ⟨g, hg, rfl⟩⟩, ?_⟩
    change (f : Equiv.Perm {x : α // P x}) x = y at hf
    rw [← heq] at hf
    exact congrArg Subtype.val hf
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg, heq⟩ := f.2
    refine ⟨⟨restrictHom H P hP g, ⟨g, hg, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change (f : Equiv.Perm α) x.1 = y.1 at hf
    rw [← heq] at hf
    exact hf

theorem support_of_mem_ambient_orbit (D : Subgroup H) (x : {x : α // P x})
    (y : α) (hy : y ∈ MulAction.orbit (D.map H.subtype) x.1) : P y := by
  obtain ⟨f, hf⟩ := hy
  obtain ⟨g, _hg, heq⟩ := f.2
  change (f : Equiv.Perm α) x.1 = y at hf
  rw [← heq] at hf
  rw [← hf]
  exact hP g x.1 x.2

def restrictedOrbitEquiv (D : Subgroup H) (x : {x : α // P x}) :
    MulAction.orbit (D.map (restrictHom H P hP)) x ≃
      MulAction.orbit (D.map H.subtype) x.1 where
  toFun y := ⟨y.1.1, (restricted_orbit_mem_iff H P hP D x y.1).1 y.2⟩
  invFun y := ⟨⟨y.1, support_of_mem_ambient_orbit H P hP D x y.1 y.2⟩,
    (restricted_orbit_mem_iff H P hP D x _).2 y.2⟩
  left_inv y := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext rfl

theorem top_restrict_eq_range :
    (⊤ : Subgroup H).map (restrictHom H P hP) = restrictionImage H P hP := by
  ext f
  constructor
  · rintro ⟨g, _hg, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, by trivial, rfl⟩

theorem top_ambient_eq : (⊤ : Subgroup H).map H.subtype = H := by
  ext f
  constructor
  · rintro ⟨g, _hg, rfl⟩
    exact g.2
  · intro hf
    exact ⟨⟨f, hf⟩, by trivial, rfl⟩

theorem card_restriction_orbit (x : {x : α // P x}) :
    Nat.card (MulAction.orbit (restrictionImage H P hP) x) =
      Nat.card (MulAction.orbit H x.1) := by
  have h := Nat.card_congr (restrictedOrbitEquiv H P hP (⊤ : Subgroup H) x)
  rw [top_restrict_eq_range, top_ambient_eq] at h
  exact h

/-- A faithful simultaneous restriction into the two genuine permutation images. -/
def splitHom : H →*
    restrictionImage H P hP ×
      restrictionImage H (fun x => ¬ P x) (complement_invariant H P hP) where
  toFun g := (restrictionOnto H P hP g,
    restrictionOnto H (fun x => ¬ P x) (complement_invariant H P hP) g)
  map_one' := Prod.ext (restrictionOnto H P hP).map_one
    (restrictionOnto H (fun x => ¬ P x) (complement_invariant H P hP)).map_one
  map_mul' g h := Prod.ext ((restrictionOnto H P hP).map_mul g h)
    ((restrictionOnto H (fun x => ¬ P x) (complement_invariant H P hP)).map_mul g h)

theorem splitHom_injective : Function.Injective (splitHom H P hP) := by
  intro g h heq
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases hx : P x
  · exact congrArg (fun z => ((z.1 : Equiv.Perm {x : α // P x}) ⟨x, hx⟩).1) heq
  · exact congrArg (fun z => ((z.2 : Equiv.Perm {x : α // ¬ P x}) ⟨x, hx⟩).1) heq

theorem split_map_injective :
    Function.Injective (fun D : Subgroup H => D.map (splitHom H P hP)) := by
  intro D E heq
  apply le_antisymm
  · intro g hg
    have hm : splitHom H P hP g ∈ E.map (splitHom H P hP) := by
      rw [← heq]
      exact ⟨g, hg, rfl⟩
    obtain ⟨h, hh, hhg⟩ := hm
    have hhg' : h = g := splitHom_injective H P hP hhg
    rwa [hhg'] at hh
  · intro g hg
    have hm : splitHom H P hP g ∈ D.map (splitHom H P hP) := by
      rw [heq]
      exact ⟨g, hg, rfl⟩
    obtain ⟨h, hh, hhg⟩ := hm
    have hhg' : h = g := splitHom_injective H P hP hhg
    rwa [hhg'] at hh

/-- The second projection, viewed as actual permutations, is precisely the
original subgroup restricted to the complementary support. -/
theorem second_projection_permutation_image (D : Subgroup H) :
    (((D.map (splitHom H P hP)).map
      (BoundedOrbitCounting.secondHom (restrictionImage H P hP)
        (restrictionImage H (fun x => ¬ P x) (complement_invariant H P hP)))).map
      (restrictionImage H (fun x => ¬ P x) (complement_invariant H P hP)).subtype) =
        D.map (restrictHom H (fun x => ¬ P x) (complement_invariant H P hP)) := by
  ext f
  constructor
  · rintro ⟨b, ⟨z, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩

end InvariantSupportSplit

namespace OrbitSupportSplit

open scoped Classical
open LabelledOrbitFamilyCount
open LabelledOrbitContainers

/-- The actual size of the partition fiber containing a labelled point. -/
def blockDegree {n : ℕ} (s : Setoid (Fin n)) (x : Fin n) : ℕ :=
  Nat.card (Fiber s (Quotient.mk s x))

theorem blockDegree_eq_of_related {n : ℕ} (s : Setoid (Fin n)) (x y : Fin n)
    (hxy : s.r x y) : blockDegree s x = blockDegree s y := by
  unfold blockDegree
  rw [Quotient.sound hxy]

/-- The library orbit type is equivalent to the actual indexed fiber whenever
the subgroup has the indexed orbit relation. -/
def orbitFiberEquiv {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (s : Setoid (Fin n)) (hrel : OrbitContainerAssembly.orbitRelation G = s)
    (x : Fin n) : MulAction.orbit G x ≃ Fiber s (Quotient.mk s x) where
  toFun y := ⟨y.1, by
    have hy : s.r x y.1 := by
      rw [← hrel]
      exact y.2
    exact (Quotient.sound hy).symm⟩
  invFun y := ⟨y.1, by
    change (OrbitContainerAssembly.orbitRelation G).r x y.1
    rw [hrel]
    exact Quotient.exact y.2.symm⟩
  left_inv y := Subtype.ext rfl
  right_inv y := Subtype.ext rfl

theorem card_orbit_eq_blockDegree {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (s : Setoid (Fin n)) (hrel : OrbitContainerAssembly.orbitRelation G = s)
    (x : Fin n) : Nat.card (MulAction.orbit G x) = blockDegree s x :=
  Nat.card_congr (orbitFiberEquiv G s hrel x)

variable {n : ℕ} (i : LabelledIndex n) (C : ℕ)

def Small : Fin n → Prop := fun x => blockDegree i.1 x < C
abbrev SmallSupport := {x : Fin n // Small i C x}
abbrev LargeSupport := {x : Fin n // ¬ Small i C x}

def smallDegree : ℕ := Nat.card (SmallSupport i C)
def largeDegree : ℕ := Nat.card (LargeSupport i C)

theorem largeSupport_condition (x : LargeSupport i C) : C ≤ blockDegree i.1 x.1 :=
  Nat.le_of_not_gt x.2

theorem small_invariant (g : container n i) (x : Fin n) (hx : Small i C x) :
    Small i C ((g : Equiv.Perm (Fin n)) x) := by
  have hrel : i.1.r x ((g : Equiv.Perm (Fin n)) x) :=
    (container_orbit_iff n i x _).1 ⟨g, rfl⟩
  have hd := blockDegree_eq_of_related i.1 x _ hrel
  change blockDegree i.1 ((g : Equiv.Perm (Fin n)) x) < C
  rw [← hd]
  exact hx

noncomputable def supportEquiv : Fin n ≃ SmallSupport i C ⊕ LargeSupport i C :=
  InvariantSupportSplit.supportEquiv (Small i C)

theorem degree_sum : smallDegree i C + largeDegree i C = n := by
  simpa only [Nat.card_fin] using InvariantSupportSplit.card_supports (Small i C)

def smallImage : Subgroup (Equiv.Perm (SmallSupport i C)) :=
  InvariantSupportSplit.restrictionImage (container n i) (Small i C) (small_invariant i C)

def largeImage : Subgroup (Equiv.Perm (LargeSupport i C)) :=
  InvariantSupportSplit.restrictionImage (container n i) (fun x => ¬ Small i C x)
    (InvariantSupportSplit.complement_invariant (container n i) (Small i C) (small_invariant i C))

theorem smallImage_isSolvable : Group.IsSolvable (smallImage i C) := by
  letI : Group.IsSolvable (container n i) := container_isSolvable n i
  exact InvariantSupportSplit.restrictionImage_isSolvable _ _ _

theorem largeImage_isSolvable : Group.IsSolvable (largeImage i C) := by
  letI : Group.IsSolvable (container n i) := container_isSolvable n i
  exact InvariantSupportSplit.restrictionImage_isSolvable _ _ _

theorem largeSubgroup_isSolvable (J : Subgroup (largeImage i C)) : Group.IsSolvable J := by
  letI : Group.IsSolvable (largeImage i C) := largeImage_isSolvable i C
  exact Group.isSolvable_of_isSolvable_injective
    (show Function.Injective J.subtype from Subtype.val_injective)

theorem smallImage_orbit_card (x : SmallSupport i C) :
    Nat.card (MulAction.orbit (smallImage i C) x) = blockDegree i.1 x.1 := by
  calc
    _ = Nat.card (MulAction.orbit (container n i) x.1) :=
      InvariantSupportSplit.card_restriction_orbit _ _ _ x
    _ = blockDegree i.1 x.1 :=
      card_orbit_eq_blockDegree (container n i) i.1 (container_orbitRelation_eq n i) x.1

theorem smallImage_orbits_lt (x : SmallSupport i C) :
    Nat.card (MulAction.orbit (smallImage i C) x) < C := by
  rw [smallImage_orbit_card]
  exact x.2

theorem largeImage_orbit_card (x : LargeSupport i C) :
    Nat.card (MulAction.orbit (largeImage i C) x) = blockDegree i.1 x.1 := by
  calc
    _ = Nat.card (MulAction.orbit (container n i) x.1) :=
      InvariantSupportSplit.card_restriction_orbit _ _ _ x
    _ = blockDegree i.1 x.1 :=
      card_orbit_eq_blockDegree (container n i) i.1 (container_orbitRelation_eq n i) x.1

def splitHom : container n i →* smallImage i C × largeImage i C :=
  InvariantSupportSplit.splitHom (container n i) (Small i C) (small_invariant i C)

theorem splitHom_injective : Function.Injective (splitHom i C) :=
  InvariantSupportSplit.splitHom_injective (container n i) (Small i C) (small_invariant i C)

def splitImage (D : Subgroup (container n i)) : Subgroup (smallImage i C × largeImage i C) :=
  D.map (splitHom i C)

/-- The required orbit condition is on the selected subgroup, not every
subgroup of either supporting container. -/
def Admissible (D : Subgroup (container n i)) : Prop :=
  OrbitContainerAssembly.orbitRelation (D.map (container n i).subtype) = i.1

def secondImage (D : Subgroup (container n i)) : Subgroup (largeImage i C) :=
  (splitImage i C D).map (BoundedOrbitCounting.secondHom (smallImage i C) (largeImage i C))

theorem secondImage_orbit_card (D : Subgroup (container n i)) (hD : Admissible i D)
    (x : LargeSupport i C) :
    Nat.card (MulAction.orbit ((secondImage i C D).map (largeImage i C).subtype) x) =
      blockDegree i.1 x.1 := by
  have hproj := InvariantSupportSplit.second_projection_permutation_image
    (container n i) (Small i C) (small_invariant i C) D
  change (secondImage i C D).map (largeImage i C).subtype =
    D.map (InvariantSupportSplit.restrictHom (container n i) (fun x => ¬ Small i C x)
      (InvariantSupportSplit.complement_invariant
        (container n i) (Small i C) (small_invariant i C))) at hproj
  rw [hproj]
  calc
    _ = Nat.card (MulAction.orbit (D.map (container n i).subtype) x.1) :=
      Nat.card_congr (InvariantSupportSplit.restrictedOrbitEquiv _ _ _ D x)
    _ = blockDegree i.1 x.1 := card_orbit_eq_blockDegree _ i.1 hD x.1

theorem secondImage_orbits_ge (D : Subgroup (container n i)) (hD : Admissible i D)
    (x : LargeSupport i C) :
    C ≤ Nat.card (MulAction.orbit ((secondImage i C D).map (largeImage i C).subtype) x) := by
  rw [secondImage_orbit_card i C D hD x]
  exact largeSupport_condition i C x

/-- Turn an actual contained ambient subgroup into a subgroup of the container. -/
def liftSubgroup (D : Subgroup (Equiv.Perm (Fin n))) : Subgroup (container n i) :=
  D.comap (container n i).subtype

theorem liftSubgroup_map_eq (D : Subgroup (Equiv.Perm (Fin n))) (hD : D ≤ container n i) :
    (liftSubgroup i D).map (container n i).subtype = D := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hf
    exact ⟨⟨f, hD hf⟩, hf, rfl⟩

theorem liftSubgroup_admissible (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : D ≤ container n i) (horbits : OrbitContainerAssembly.orbitRelation D = i.1) :
    Admissible i (liftSubgroup i D) := by
  unfold Admissible
  rw [liftSubgroup_map_eq i D hD]
  exact horbits

/-- The exact ambient family consumed by the separate global aggregation. -/
abbrev AmbientSameOrbit :=
  {D : Subgroup (Equiv.Perm (Fin n)) // D ≤ container n i ∧
    OrbitContainerAssembly.orbitRelation D =
      OrbitContainerAssembly.orbitRelation (container n i)}

def ambientSameOrbitEquiv :
    AmbientSameOrbit i ≃ {D : Subgroup (container n i) // Admissible i D} where
  toFun D := ⟨liftSubgroup i D.1, liftSubgroup_admissible i D.1 D.2.1
    (D.2.2.trans (container_orbitRelation_eq n i))⟩
  invFun D := ⟨D.1.map (container n i).subtype, by
    constructor
    · rintro f ⟨g, _hg, rfl⟩
      exact g.2
    · exact D.2.trans (container_orbitRelation_eq n i).symm⟩
  left_inv D := Subtype.ext (liftSubgroup_map_eq i D.1 D.2.1)
  right_inv D := by
    apply Subtype.ext
    apply le_antisymm
    · intro g hg
      have hm : (g : Equiv.Perm (Fin n)) ∈ D.1.map (container n i).subtype := hg
      obtain ⟨h, hh, heq⟩ := hm
      have heq' : h = g := Subtype.ext heq
      rwa [heq'] at hh
    · intro g hg
      change (g : Equiv.Perm (Fin n)) ∈ D.1.map (container n i).subtype
      exact ⟨g, hg, rfl⟩

theorem card_ambient_same_orbit_eq :
    Nat.card (AmbientSameOrbit i) =
      Nat.card {D : Subgroup (container n i) // Admissible i D} :=
  Nat.card_congr (ambientSameOrbitEquiv i)

/-- The actual split images of only the subgroups having the designated orbits. -/
def ProductAdmissible (K : Subgroup (smallImage i C × largeImage i C)) : Prop :=
  ∃ D : Subgroup (container n i), Admissible i D ∧ splitImage i C D = K

theorem productAdmissible_large_orbits
    (K : Subgroup (smallImage i C × largeImage i C)) (hK : ProductAdmissible i C K)
    (x : LargeSupport i C) :
    C ≤ Nat.card (MulAction.orbit
      ((K.map (BoundedOrbitCounting.secondHom (smallImage i C) (largeImage i C))).map
        (largeImage i C).subtype) x) := by
  obtain ⟨D, hD, rfl⟩ := hK
  exact secondImage_orbits_ge i C D hD x

theorem card_admissible_le_productAdmissible :
    Nat.card {D : Subgroup (container n i) // Admissible i D} ≤
      Nat.card {K : Subgroup (smallImage i C × largeImage i C) // ProductAdmissible i C K} := by
  let code : {D : Subgroup (container n i) // Admissible i D} →
      {K : Subgroup (smallImage i C × largeImage i C) // ProductAdmissible i C K} :=
    fun D => ⟨splitImage i C D.1, ⟨D.1, D.2, rfl⟩⟩
  have hinj : Function.Injective code := by
    intro D E h
    apply Subtype.ext
    exact InvariantSupportSplit.split_map_injective _ _ _ (congrArg Subtype.val h)
  exact Nat.card_le_card_of_injective code hinj

/-- A conditional reduction with the generation premise restricted to actual
large-orbit images. This theorem does not prove that premise. -/
theorem card_admissible_of_short_large_generators (k : ℕ)
    (hgen : ∀ J : Subgroup (largeImage i C),
      (∀ x : LargeSupport i C,
        C ≤ Nat.card (MulAction.orbit (J.map (largeImage i C).subtype) x)) →
      ∃ j : ℕ, j ≤ k ∧ ∃ y : Fin j → largeImage i C,
        Subgroup.closure (Set.range y) = J) :
    Nat.card {D : Subgroup (container n i) // Admissible i D} ≤
      Nat.card (Subgroup (smallImage i C)) *
        (Nat.card (smallImage i C) * Nat.card (largeImage i C)) ^ k := by
  apply (card_admissible_le_productAdmissible i C).trans
  apply BoundedOrbitCounting.card_product_subgroup_family_all_kernels
  intro K hK
  obtain ⟨j, hj, y, hy⟩ := hgen
    (K.map (BoundedOrbitCounting.secondHom (smallImage i C) (largeImage i C)))
    (productAdmissible_large_orbits i C K hK)
  obtain ⟨z, hz⟩ := BoundedOrbitCounting.exists_pad_generating_tuple hj y
  exact ⟨z, hz.trans hy⟩

/-- The exact square-coefficient budget after the concrete support split.
The small-support bound, soluble order bound, and generation premise remain
explicit inputs; the support/cardinality/reconstruction steps are proved. -/
theorem count_admissible_of_short_large_generators (k : ℕ)
    (hk : 32 * k ≤ largeDegree i C) (g : ℕ → ℝ) (hg : Monotone g)
    (hgen : ∀ J : Subgroup (largeImage i C),
      (∀ x : LargeSupport i C,
        C ≤ Nat.card (MulAction.orbit (J.map (largeImage i C).subtype) x)) →
      ∃ j : ℕ, j ≤ k ∧ ∃ y : Fin j → largeImage i C,
        Subgroup.closure (Set.range y) = J)
    (hsmall : (Nat.card (Subgroup (smallImage i C)) : ℝ) ≤
      (2 : ℝ) ^ ((smallDegree i C : ℝ) ^ 2 / 16 + g (smallDegree i C)))
    (horder : (Nat.card (smallImage i C) * Nat.card (largeImage i C) : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ))) :
    (Nat.card {D : Subgroup (container n i) // Admissible i D} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n) := by
  apply BoundedOrbitExponent.count_of_kernel_lifts
    (Nat.card {D : Subgroup (container n i) // Admissible i D})
    (Nat.card (Subgroup (smallImage i C)))
    (Nat.card (smallImage i C) * Nat.card (largeImage i C))
    (smallDegree i C) (largeDegree i C) n k (degree_sum i C).symm hk g hg
    (card_admissible_of_short_large_generators i C k hgen) hsmall
  simpa only [Nat.cast_mul] using horder

/-- The same conditional estimate in the exact ambient-subgroup family shape
used by the independent global union/count argument. -/
theorem count_ambient_same_orbit_of_short_large_generators (k : ℕ)
    (hk : 32 * k ≤ largeDegree i C) (g : ℕ → ℝ) (hg : Monotone g)
    (hgen : ∀ J : Subgroup (largeImage i C),
      (∀ x : LargeSupport i C,
        C ≤ Nat.card (MulAction.orbit (J.map (largeImage i C).subtype) x)) →
      ∃ j : ℕ, j ≤ k ∧ ∃ y : Fin j → largeImage i C,
        Subgroup.closure (Set.range y) = J)
    (hsmall : (Nat.card (Subgroup (smallImage i C)) : ℝ) ≤
      (2 : ℝ) ^ ((smallDegree i C : ℝ) ^ 2 / 16 + g (smallDegree i C)))
    (horder : (Nat.card (smallImage i C) * Nat.card (largeImage i C) : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ))) :
    (Nat.card {D : Subgroup (Equiv.Perm (Fin n)) // D ≤ container n i ∧
      OrbitContainerAssembly.orbitRelation D =
        OrbitContainerAssembly.orbitRelation (container n i)} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n) := by
  change (Nat.card (AmbientSameOrbit i) : ℝ) ≤ _
  rw [card_ambient_same_orbit_eq]
  exact count_admissible_of_short_large_generators i C k hk g hg hgen hsmall horder

end OrbitSupportSplit








namespace SupportRelabelling

open scoped Classical
open TranslationNormalizerAffine

universe u v

section GroupMaps

variable {G : Type u} {K : Type v} [Group G] [Group K]

/-- A bijective group homomorphism induces a bijection on actual subgroups. -/
theorem subgroup_map_bijective (f : G →* K) (hf : Function.Bijective f) :
    Function.Bijective (fun H : Subgroup G => H.map f) := by
  constructor
  · intro H J h
    apply le_antisymm
    · intro g hg
      have hm : f g ∈ J.map f := by rw [← h]; exact ⟨g, hg, rfl⟩
      obtain ⟨a, ha, hag⟩ := hm
      have hag' : a = g := hf.1 hag
      rwa [hag'] at ha
    · intro g hg
      have hm : f g ∈ H.map f := by rw [h]; exact ⟨g, hg, rfl⟩
      obtain ⟨a, ha, hag⟩ := hm
      have hag' : a = g := hf.1 hag
      rwa [hag'] at ha
  · intro H
    refine ⟨H.comap f, ?_⟩
    apply le_antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact hx
    · intro y hy
      obtain ⟨x, hx⟩ := hf.2 y
      refine ⟨x, ?_, hx⟩
      change f x ∈ H
      rw [hx]
      exact hy

theorem mapOnto_injective (H : Subgroup G) (f : G →* K) (hf : Function.Injective f) :
    Function.Injective (CanonicalAffineFamily.mapOnto H f) := by
  intro x y h
  apply Subtype.ext
  apply hf
  exact congrArg Subtype.val h

theorem card_group_map_of_injective (H : Subgroup G) (f : G →* K)
    (hf : Function.Injective f) : Nat.card H = Nat.card (H.map f) := by
  exact Nat.card_congr (Equiv.ofBijective (CanonicalAffineFamily.mapOnto H f)
    ⟨mapOnto_injective H f hf, CanonicalAffineFamily.mapOnto_surjective H f⟩)

theorem card_subgroups_map_of_injective (H : Subgroup G) (f : G →* K)
    (hf : Function.Injective f) : Nat.card (Subgroup H) = Nat.card (Subgroup (H.map f)) := by
  let onto : H →* H.map f := CanonicalAffineFamily.mapOnto H f
  have hb : Function.Bijective onto :=
    ⟨mapOnto_injective H f hf, CanonicalAffineFamily.mapOnto_surjective H f⟩
  exact Nat.card_congr (Equiv.ofBijective (fun J : Subgroup H => J.map onto)
    (subgroup_map_bijective onto hb))

end GroupMaps

/-- Actual library orbit types are carried through a coordinate equivalence. -/
def coordinateOrbitEquiv {X : Type u} {Y : Type v}
    (H : Subgroup (Equiv.Perm Y)) (e : X ≃ Y) (x : X) :
    MulAction.orbit (H.map (inCoordinatesHom e)) x ≃ MulAction.orbit H (e x) where
  toFun y := ⟨e y.1, by
    exact (LabelledOrbitContainers.conjugate_orbit_iff H e.symm x y.1).1 y.2⟩
  invFun y := ⟨e.symm y.1, by
    apply (LabelledOrbitContainers.conjugate_orbit_iff H e.symm x (e.symm y.1)).2
    change ∃ h : H, (h : Equiv.Perm Y) (e x) = e (e.symm y.1)
    rw [e.apply_symm_apply]
    exact y.2⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

theorem card_coordinate_orbit {X : Type u} {Y : Type v}
    (H : Subgroup (Equiv.Perm Y)) (e : X ≃ Y) (x : X) :
    Nat.card (MulAction.orbit (H.map (inCoordinatesHom e)) x) =
      Nat.card (MulAction.orbit H (e x)) :=
  Nat.card_congr (coordinateOrbitEquiv H e x)

/-- A fixed finite label requires no nonempty-domain hypothesis. -/
noncomputable def finiteLabel (α : Type u) [Finite α] : Fin (Nat.card α) ≃ α := by
  letI : Fintype α := Fintype.ofFinite _
  have hcard : Fintype.card α = Nat.card α := by simp only [Nat.card_eq_fintype_card]
  exact (Fintype.equivFinOfCardEq hcard).symm

/-- The exact H2 local premise on Fin applies to any actual finite support. -/
theorem small_orbit_bound_of_fin (C : ℕ) (g : ℕ → ℝ)
    (hbound : ∀ (m : ℕ) (D : Subgroup (Equiv.Perm (Fin m))), Group.IsSolvable D →
      (∀ x : Fin m, Nat.card (MulAction.orbit D x) < C) →
      (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + g m))
    {α : Type u} [Finite α] (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (horbits : ∀ x : α, Nat.card (MulAction.orbit D x) < C) :
    (Nat.card (Subgroup D) : ℝ) ≤
      (2 : ℝ) ^ ((Nat.card α : ℝ) ^ 2 / 16 + g (Nat.card α)) := by
  let e : Fin (Nat.card α) ≃ α := finiteLabel α
  let E : Subgroup (Equiv.Perm (Fin (Nat.card α))) := D.map (inCoordinatesHom e)
  have hsol : Group.IsSolvable E :=
    CanonicalAffineFamily.subgroup_map_isSolvable D (inCoordinatesHom e)
  have horb : ∀ x : Fin (Nat.card α), Nat.card (MulAction.orbit E x) < C := by
    intro x
    change Nat.card (MulAction.orbit (D.map (inCoordinatesHom e)) x) < C
    rw [card_coordinate_orbit]
    exact horbits (e x)
  have hcard : Nat.card (Subgroup D) = Nat.card (Subgroup E) :=
    card_subgroups_map_of_injective D (inCoordinatesHom e) (inCoordinates_injective e)
  rw [hcard]
  exact hbound (Nat.card α) E hsol horb

/-- Transport a separately proved soluble permutation-order theorem from Fin.
The numerical order theorem is an explicit input here, not newly assumed as an axiom. -/
theorem soluble_order_bound_of_fin
    (horder : ∀ (m : ℕ) (D : Subgroup (Equiv.Perm (Fin m))), Group.IsSolvable D →
      (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (m : ℝ)))
    {α : Type u} [Finite α] (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D] :
    (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (Nat.card α : ℝ)) := by
  let e : Fin (Nat.card α) ≃ α := finiteLabel α
  let E : Subgroup (Equiv.Perm (Fin (Nat.card α))) := D.map (inCoordinatesHom e)
  have hsol : Group.IsSolvable E :=
    CanonicalAffineFamily.subgroup_map_isSolvable D (inCoordinatesHom e)
  have hcard : Nat.card D = Nat.card E :=
    card_group_map_of_injective D (inCoordinatesHom e) (inCoordinates_injective e)
  rw [hcard]
  exact horder (Nat.card α) E hsol

section ActualSupports

open LabelledOrbitContainers OrbitSupportSplit

variable {n : ℕ} (i : LabelledIndex n) (C : ℕ)

theorem actual_small_support_bound (g : ℕ → ℝ)
    (hbound : ∀ (m : ℕ) (D : Subgroup (Equiv.Perm (Fin m))), Group.IsSolvable D →
      (∀ x : Fin m, Nat.card (MulAction.orbit D x) < C) →
      (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + g m)) :
    (Nat.card (Subgroup (smallImage i C)) : ℝ) ≤
      (2 : ℝ) ^ ((smallDegree i C : ℝ) ^ 2 / 16 + g (smallDegree i C)) := by
  letI : Group.IsSolvable (smallImage i C) := smallImage_isSolvable i C
  exact small_orbit_bound_of_fin C g hbound (smallImage i C) (smallImage_orbits_lt i C)

theorem actual_support_product_order
    (horder : ∀ (m : ℕ) (D : Subgroup (Equiv.Perm (Fin m))), Group.IsSolvable D →
      (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (m : ℝ))) :
    (Nat.card (smallImage i C) * Nat.card (largeImage i C) : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ)) := by
  letI : Group.IsSolvable (smallImage i C) := smallImage_isSolvable i C
  letI : Group.IsSolvable (largeImage i C) := largeImage_isSolvable i C
  have hsmall := soluble_order_bound_of_fin horder (smallImage i C)
  have hlarge := soluble_order_bound_of_fin horder (largeImage i C)
  have hn : (smallDegree i C : ℝ) + (largeDegree i C : ℝ) = n := by
    exact_mod_cast degree_sum i C
  calc
    _ ≤ (2 : ℝ) ^ (2 * (smallDegree i C : ℝ)) *
        (2 : ℝ) ^ (2 * (largeDegree i C : ℝ)) :=
      mul_le_mul hsmall hlarge (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (2 * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      nlinarith

/-- The per-container estimate now consumes the literal Fin-only local H2
hypothesis and a separate proved Fin-order theorem. Its only remaining
structural parameter is the short tuple bound for actual large-orbit images. -/
theorem count_same_orbit_from_fin_hypotheses (k : ℕ)
    (hk : 32 * k ≤ largeDegree i C) (g : ℕ → ℝ) (hg : Monotone g)
    (hsmall : ∀ (m : ℕ) (D : Subgroup (Equiv.Perm (Fin m))), Group.IsSolvable D →
      (∀ x : Fin m, Nat.card (MulAction.orbit D x) < C) →
      (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + g m))
    (horder : ∀ (m : ℕ) (D : Subgroup (Equiv.Perm (Fin m))), Group.IsSolvable D →
      (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (m : ℝ)))
    (hgen : ∀ J : Subgroup (largeImage i C),
      (∀ x : LargeSupport i C,
        C ≤ Nat.card (MulAction.orbit (J.map (largeImage i C).subtype) x)) →
      ∃ j : ℕ, j ≤ k ∧ ∃ y : Fin j → largeImage i C,
        Subgroup.closure (Set.range y) = J) :
    (Nat.card {D : Subgroup (Equiv.Perm (Fin n)) // D ≤ container n i ∧
      OrbitContainerAssembly.orbitRelation D =
        OrbitContainerAssembly.orbitRelation (container n i)} : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n) :=
  count_ambient_same_orbit_of_short_large_generators i C k hk g hg hgen
    (actual_small_support_bound i C g hsmall) (actual_support_product_order i C horder)

end ActualSupports

end SupportRelabelling






namespace ElementaryContainerOverhead

/-- The elementary factorial estimate includes n=0. -/
theorem factorial_le_self_pow (n : ℕ) : Nat.factorial n ≤ n ^ n :=
  Nat.factorial_le_pow n

/-- The fixed base-two logarithm estimate; no hypothesis on an error term. -/
theorem logb_two_le_four_sqrt (n : ℕ) :
    Real.logb 2 (n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by
  have hlogtwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogtwo_pos : (0 : ℝ) < Real.log 2 := lt_of_lt_of_le (by norm_num) hlogtwo
  have hs := Real.log_le_self (Real.sqrt_nonneg (n : ℝ))
  rw [Real.log_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at hs
  have hmul := mul_le_mul_of_nonneg_left hlogtwo
    (show (0 : ℝ) ≤ 4 * Real.sqrt (n : ℝ) by positivity)
  change Real.log (n : ℝ) / Real.log 2 ≤ 4 * Real.sqrt (n : ℝ)
  apply (div_le_iff₀ hlogtwo_pos).2
  nlinarith

/-- Re-express a natural power using the exact base-two logarithm. -/
theorem nat_power_eq_two_rpow_logb (n k : ℕ) (hn : 1 ≤ n) :
    ((n ^ k : ℕ) : ℝ) =
      (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbase : (2 : ℝ) ^ Real.logb 2 (n : ℝ) = n :=
    Real.rpow_logb (by norm_num) (by norm_num) hnpos
  calc
    ((n ^ k : ℕ) : ℝ) = (n : ℝ) ^ k := by norm_cast
    _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ k := by rw [hbase]
    _ = (2 : ℝ) ^ (Real.logb 2 (n : ℝ) * (k : ℝ)) := by
      rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))
        (Real.logb 2 (n : ℝ)) (k : ℝ),
        Real.rpow_natCast ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) k]
    _ = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (n : ℝ)) := by
      congr 1
      ring

/-- The two labelling factors cost at most n^(2*n). -/
theorem labelled_overhead_nat_le (n : ℕ) :
    n ^ n * Nat.factorial n * 2 ^ (65 * n) ≤ n ^ (2 * n) * 2 ^ (65 * n) := by
  apply Nat.mul_le_mul_right
  calc
    n ^ n * Nat.factorial n ≤ n ^ n * n ^ n :=
      Nat.mul_le_mul_left _ (factorial_le_self_pow n)
    _ = n ^ (2 * n) := by
      rw [← pow_add]
      congr 1
      omega

/-- The full actual labelled index bound in a real exponential form. -/
theorem labelled_overhead_le_two_rpow (n : ℕ) (hn : 1 ≤ n) :
    ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 65 * (n : ℝ)) := by
  have hpow : ((n ^ (2 * n) : ℕ) : ℝ) =
      (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using nat_power_eq_two_rpow_logb n (2 * n) hn
  have htwo : ((2 ^ (65 * n) : ℕ) : ℝ) = (2 : ℝ) ^ (65 * (n : ℝ)) := by
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using
      (Real.rpow_natCast (2 : ℝ) (65 * n)).symm
  calc
    ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) ≤
        ((n ^ (2 * n) * 2 ^ (65 * n) : ℕ) : ℝ) := by
      exact_mod_cast labelled_overhead_nat_le n
    _ = (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ)) *
        (2 : ℝ) ^ (65 * (n : ℝ)) := by rw [Nat.cast_mul, hpow, htwo]
    _ = (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 65 * (n : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]

end ElementaryContainerOverhead









namespace GlobalSolubleCountTransfer

open scoped Classical BigOperators
open OrbitContainerAssembly LabelledOrbitContainers

universe u v

/-- This is the exact local family required by the per-container count. -/
abbrev SameOrbitSubgroups {α : Type*} (C : Subgroup (Equiv.Perm α)) :=
  {D : Subgroup (Equiv.Perm α) // D ≤ C ∧ orbitRelation D = orbitRelation C}

abbrev SolubleSubgroups (n : ℕ) :=
  {D : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable D}

instance same_orbit_subgroups_finite {α : Type*} [Finite α]
    (C : Subgroup (Equiv.Perm α)) : Finite (SameOrbitSubgroups C) := inferInstance

instance soluble_subgroups_finite (n : ℕ) : Finite (SolubleSubgroups n) := inferInstance

/-- Choose one containing index with the same actual orbits. Remembering the
original ambient subgroup makes this dependent code injective. -/
theorem exists_injective_container_code (n : ℕ) :
    ∃ code : SolubleSubgroups n →
        Σ i : LabelledIndex n, SameOrbitSubgroups (container n i),
      Function.Injective code := by
  classical
  have hcover (D : SolubleSubgroups n) :
      ∃ i : LabelledIndex n,
        D.1 ≤ container n i ∧ orbitRelation D.1 = orbitRelation (container n i) := by
    letI : Group.IsSolvable D.1 := D.2
    obtain ⟨i, hi, horbit⟩ := covers_soluble_exact_orbit_relation D.1
    exact ⟨i, hi, horbit.symm⟩
  choose c hc using hcover
  let code : SolubleSubgroups n →
      Σ i : LabelledIndex n, SameOrbitSubgroups (container n i) :=
    fun D => ⟨c D, ⟨D.1, hc D⟩⟩
  refine ⟨code, ?_⟩
  intro D E h
  apply Subtype.ext
  exact congrArg
    (fun z : Σ i : LabelledIndex n, SameOrbitSubgroups (container n i) => z.2.1) h

theorem card_soluble_le_same_orbit_sigma (n : ℕ) :
    Nat.card (SolubleSubgroups n) ≤
      Nat.card (Σ i : LabelledIndex n, SameOrbitSubgroups (container n i)) := by
  obtain ⟨code, hcode⟩ := exists_injective_container_code n
  exact Nat.card_le_card_of_injective code hcode

/-- Real-valued uniform bounds can be summed over a finite dependent family.
No integrality or nonnegativity assumption on M is needed for this lemma. -/
theorem card_sigma_real_le_const (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] (M : ℝ)
    (hβ : ∀ i, (Nat.card (β i) : ℝ) ≤ M) :
    (Nat.card (Sigma β) : ℝ) ≤ (Nat.card ι : ℝ) * M := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite (β i)
  calc
    (Nat.card (Sigma β) : ℝ) = ∑ i : ι, (Nat.card (β i) : ℝ) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _i : ι, M := Finset.sum_le_sum (fun i _ => hβ i)
    _ = (Nat.card ι : ℝ) * M := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Nat.card_eq_fintype_card]

/-- The actual index bound multiplies a bound for the same-orbit fibers only. -/
theorem card_soluble_le_index_mul (n : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hlocal : ∀ i : LabelledIndex n,
      (Nat.card (SameOrbitSubgroups (container n i)) : ℝ) ≤ M) :
    (Nat.card (SolubleSubgroups n) : ℝ) ≤
      ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) * M := by
  have hcode : (Nat.card (SolubleSubgroups n) : ℝ) ≤
      (Nat.card (Σ i : LabelledIndex n, SameOrbitSubgroups (container n i)) : ℝ) := by
    exact_mod_cast card_soluble_le_same_orbit_sigma n
  have hindex : (Nat.card (LabelledIndex n) : ℝ) ≤
      ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) := by
    exact_mod_cast LabelledOrbitFamilyCount.card_index_le n
  calc
    (Nat.card (SolubleSubgroups n) : ℝ) ≤
        (Nat.card (Σ i : LabelledIndex n, SameOrbitSubgroups (container n i)) : ℝ) := hcode
    _ ≤ (Nat.card (LabelledIndex n) : ℝ) * M :=
      card_sigma_real_le_const (LabelledIndex n)
        (fun i => SameOrbitSubgroups (container n i)) M hlocal
    _ ≤ ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) * M :=
      mul_le_mul_of_nonneg_right hindex hM

/-- Absorb the actual counted-family overhead with the explicit coefficient 73.
The real offset a may be negative. -/
theorem count_of_per_container_positive (n : ℕ) (hn : 1 ≤ n) (a : ℝ)
    (hlocal : ∀ i : LabelledIndex n,
      (Nat.card (SameOrbitSubgroups (container n i)) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a)) :
    (Nat.card (SolubleSubgroups n) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a + 73 * (n : ℝ) * Real.sqrt (n : ℝ)) := by
  have hraw : (Nat.card (SolubleSubgroups n) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a +
        2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 65 * (n : ℝ)) := by
    calc
      (Nat.card (SolubleSubgroups n) : ℝ) ≤
          ((n ^ n * Nat.factorial n * 2 ^ (65 * n) : ℕ) : ℝ) *
            (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a) :=
        card_soluble_le_index_mul n _ (by positivity) hlocal
      _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 65 * (n : ℝ)) *
            (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a) :=
        mul_le_mul_of_nonneg_right
          (ElementaryContainerOverhead.labelled_overhead_le_two_rpow n hn) (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + a +
          2 * (n : ℝ) * Real.logb 2 (n : ℝ) + 65 * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        congr 1
        ring
  exact BoundedOrbitExponent.absorb_container_overhead
    (Nat.card (SolubleSubgroups n)) n hn a (Real.logb 2 (n : ℝ))
    (ElementaryContainerOverhead.logb_two_le_four_sqrt n) hraw

/-- The exact short-orbit premise in the catalog H2 target. -/
def SmallOrbitBound (C : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
    (∀ i : Fin n, Nat.card (MulAction.orbit D i) < C) →
    (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)

/-- This contains the remaining per-container input, restricted to the actual
same-orbit subgroup family. Only positive total degrees need this input. -/
def PerContainerTransfer (C : ℕ) : Prop :=
  ∀ g : ℕ → ℝ, Monotone g → SmallOrbitBound C g →
    ∀ n : ℕ, 1 ≤ n → ∀ i : LabelledIndex n,
      (Nat.card (SameOrbitSubgroups (container n i)) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)

/-- Every subgroup of the permutation group on the empty set is the same group. -/
theorem subgroup_fin_zero_eq_top (D : Subgroup (Equiv.Perm (Fin 0))) : D = ⊤ := by
  apply le_antisymm le_top
  intro g _
  have hg : g = 1 := by
    apply Equiv.ext
    intro x
    exact Fin.elim0 x
  rw [hg]
  exact D.one_mem

theorem card_soluble_zero_le_one : Nat.card (SolubleSubgroups 0) ≤ 1 := by
  let code : SolubleSubgroups 0 → PUnit := fun _ => PUnit.unit
  have hcode : Function.Injective code := by
    intro D E _
    apply Subtype.ext
    exact (subgroup_fin_zero_eq_top D.1).trans (subgroup_fin_zero_eq_top E.1).symm
  simpa using Nat.card_le_card_of_injective code hcode

/-- The local premise itself forces the required bound at zero. In particular
no unsupported condition 0 ≤ g 0 is introduced. -/
theorem one_le_two_rpow_zero_of_small (C : ℕ) (g : ℕ → ℝ)
    (hsmall : SmallOrbitBound C g) : (1 : ℝ) ≤ (2 : ℝ) ^ g 0 := by
  let D : Subgroup (Equiv.Perm (Fin 0)) := ⊥
  have hsol : Group.IsSolvable D := by
    apply Group.isSolvable_of_comm
    intro a b
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact Fin.elim0 x
  have hlocal : (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ g 0 := by
    simpa using hsmall 0 D hsol (fun x => Fin.elim0 x)
  have hpos : 0 < Nat.card (Subgroup D) := by
    letI : Fintype (Subgroup D) := Fintype.ofFinite _
    have h : 0 < Fintype.card (Subgroup D) := Fintype.card_pos_iff.mpr ⟨⊥⟩
    simpa only [Nat.card_eq_fintype_card] using h
  have hone : (1 : ℝ) ≤ (Nat.card (Subgroup D) : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.card (Subgroup D) by omega)
  exact hone.trans hlocal

theorem count_zero_of_small (C : ℕ) (g : ℕ → ℝ)
    (hsmall : SmallOrbitBound C g) :
    (Nat.card (SolubleSubgroups 0) : ℝ) ≤ (2 : ℝ) ^ g 0 := by
  have hcard : (Nat.card (SolubleSubgroups 0) : ℝ) ≤ 1 := by
    exact_mod_cast card_soluble_zero_le_one
  exact hcard.trans (one_le_two_rpow_zero_of_small C g hsmall)

/-- Global transfer conditional on the exact same-orbit per-container input. -/
theorem transfer_with_constant_73 (C : ℕ) (hper : PerContainerTransfer C) :
    ∀ g : ℕ → ℝ, Monotone g → SmallOrbitBound C g →
      ∀ n : ℕ, (Nat.card (SolubleSubgroups n) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + 73 * n * Real.sqrt n) := by
  intro g hg hsmall n
  by_cases hn : n = 0
  · subst n
    simpa using count_zero_of_small C g hsmall
  · have hnpos : 1 ≤ n := by omega
    exact count_of_per_container_positive n hnpos (g n) (hper g hg hsmall n hnpos)

/-- The full catalog H2-shaped conclusion, with the remaining input explicit.
This is not an unconditional proof or an OMA.solution declaration. -/
theorem conditional_target_H2 (C : ℕ) (hper : PerContainerTransfer C) :
    ∃ (C : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g : ℕ → ℝ, Monotone g →
      (∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
        (∀ i : Fin n, Nat.card (MulAction.orbit D i) < C) →
        (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
      ∀ n : ℕ,
        (Nat.card {A : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable A} : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + K * n * Real.sqrt n) := by
  refine ⟨C, 73, by norm_num, ?_⟩
  intro g hg hsmall
  exact transfer_with_constant_73 C hper g hg hsmall

end GlobalSolubleCountTransfer








namespace BoundedOrbitStructuralTransfer

open scoped Classical
open TranslationNormalizerAffine LabelledOrbitContainers OrbitSupportSplit

/-- The precise outstanding large-orbit input, stated on the original finite
labels and with an actual ordinary generating tuple. -/
def FinLargeOrbitTupleBound (C : ℕ) : Prop :=
  ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
    (∀ x : Fin n, C ≤ Nat.card (MulAction.orbit D x)) →
    ∃ j : ℕ, 32 * j ≤ n ∧ ∃ y : Fin j → Equiv.Perm (Fin n),
      Subgroup.closure (Set.range y) = D

/-- An injective group homomorphism has trivial kernel, by its actual values. -/
theorem ker_eq_bot_of_injective {G K : Type*} [Group G] [Group K]
    (f : G →* K) (hf : Function.Injective f) : f.ker = ⊥ := by
  ext g
  constructor
  · intro hg
    change f g = 1 at hg
    change g = 1
    exact hf (hg.trans f.map_one.symm)
  · intro hg
    change g = 1 at hg
    change f g = 1
    rw [hg, f.map_one]

/-- Transfer the finite-label tuple theorem to the actual second image group.
The image homomorphism is injective, so its lifted tuple ordinarily generates
the subgroup itself, without a kernel-generation assumption. -/
theorem actual_large_image_tuple (C : ℕ) (hlarge : FinLargeOrbitTupleBound C)
    {n : ℕ} (i : LabelledIndex n) (J : Subgroup (largeImage i C))
    (horbits : ∀ x : LargeSupport i C,
      C ≤ Nat.card (MulAction.orbit (J.map (largeImage i C).subtype) x)) :
    ∃ j : ℕ, 32 * j ≤ largeDegree i C ∧
      ∃ y : Fin j → largeImage i C, Subgroup.closure (Set.range y) = J := by
  let e : Fin (Nat.card (LargeSupport i C)) ≃ LargeSupport i C :=
    SupportRelabelling.finiteLabel (LargeSupport i C)
  let π : largeImage i C →* Equiv.Perm (Fin (Nat.card (LargeSupport i C))) :=
    (inCoordinatesHom e).comp (largeImage i C).subtype
  have hπ : Function.Injective π := by
    intro x y h
    apply Subtype.ext
    exact inCoordinates_injective e h
  have hmap : J.map π =
      (J.map (largeImage i C).subtype).map (inCoordinatesHom e) := by
    ext f
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x : Equiv.Perm (LargeSupport i C)), ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨f, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  letI : Group.IsSolvable J := largeSubgroup_isSolvable i C J
  have hsol : Group.IsSolvable (J.map π) :=
    CanonicalAffineFamily.subgroup_map_isSolvable J π
  have hcoord : ∀ x : Fin (Nat.card (LargeSupport i C)),
      C ≤ Nat.card (MulAction.orbit (J.map π) x) := by
    intro x
    rw [hmap, SupportRelabelling.card_coordinate_orbit]
    exact horbits (e x)
  obtain ⟨j, hj, y, hy⟩ :=
    hlarge (Nat.card (LargeSupport i C)) (J.map π) hsol hcoord
  obtain ⟨z, _hz, _hzy, hJ⟩ :=
    BoundedOrbitCounting.exists_lifted_generators π J y hy
  refine ⟨j, hj, z, ?_⟩
  have hker : π.ker = ⊥ := ker_eq_bot_of_injective π hπ
  have hclosure : J = Subgroup.closure (Set.range z) := by
    simpa only [hker, inf_bot_eq, bot_sup_eq] using hJ
  exact hclosure.symm

/-- One floor budget works uniformly for every admissible large image. -/
theorem actual_large_image_uniform_budget (C : ℕ) (hlarge : FinLargeOrbitTupleBound C)
    {n : ℕ} (i : LabelledIndex n) :
    ∀ J : Subgroup (largeImage i C),
      (∀ x : LargeSupport i C,
        C ≤ Nat.card (MulAction.orbit (J.map (largeImage i C).subtype) x)) →
      ∃ j : ℕ, j ≤ largeDegree i C / 32 ∧
        ∃ y : Fin j → largeImage i C, Subgroup.closure (Set.range y) = J := by
  intro J horbits
  obtain ⟨j, hj, y, hy⟩ := actual_large_image_tuple C hlarge i J horbits
  exact ⟨j, by omega, y, hy⟩

/-- All structural and counting steps reduce to precisely the two stated
group-theoretic inputs. The local counting premise is the literal H2 premise. -/
theorem per_container_transfer_of_order_and_large
    (C : ℕ) (hlarge : FinLargeOrbitTupleBound C)
    (horder : ∀ (m : ℕ) (D : Subgroup (Equiv.Perm (Fin m))), Group.IsSolvable D →
      (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (m : ℝ))) :
    GlobalSolubleCountTransfer.PerContainerTransfer C := by
  intro g hg hsmall n _hn i
  apply SupportRelabelling.count_same_orbit_from_fin_hypotheses
    i C (largeDegree i C / 32) (by omega) g hg hsmall horder
  exact actual_large_image_uniform_budget C hlarge i

/-- The exact target-shaped implication. Both remaining mathematical inputs
are visible theorem parameters; a compiled result would validate this
implication, not establish the large-orbit premise. -/
theorem target_H2_of_order_and_large
    (horder : ∀ (m : ℕ) (D : Subgroup (Equiv.Perm (Fin m))), Group.IsSolvable D →
      (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (m : ℝ)))
    (hlarge : ∃ C : ℕ, FinLargeOrbitTupleBound C) :
    ∃ (C : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g : ℕ → ℝ, Monotone g →
      (∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
        (∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) →
        (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
      ∀ n : ℕ, (Nat.card {A : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable A} : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + K * n * Real.sqrt n) := by
  obtain ⟨C, hC⟩ := hlarge
  exact GlobalSolubleCountTransfer.conditional_target_H2 C
    (per_container_transfer_of_order_and_large C hC horder)

end BoundedOrbitStructuralTransfer








namespace ContainerOrderArithmetic

open scoped BigOperators

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        n + 1 + 1 ≤ 2 * (n + 1) := by omega
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

theorem le_two_pow_pred (p : ℕ) (hp : 1 ≤ p) : p ≤ 2 ^ (p - 1) := by
  have h := succ_le_two_pow (p - 1)
  have heq : p - 1 + 1 = p := by omega
  rwa [heq] at h

theorem geometric_identity (p d : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ j ∈ Finset.range d, p ^ j) + 1 = p ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hp' : p - 1 + 1 = p := by omega
      calc
        (p - 1) * ((∑ j ∈ Finset.range d, p ^ j) + p ^ d) + 1 =
            ((p - 1) * (∑ j ∈ Finset.range d, p ^ j) + 1) + (p - 1) * p ^ d := by ring
        _ = p ^ d + (p - 1) * p ^ d := by rw [ih]
        _ = p ^ d * (p - 1 + 1) := by ring
        _ = p ^ d * p := by rw [hp']

theorem quadratic_le_two_geometric (p d : ℕ) (hp : 2 ≤ p) :
    d * (d + 1) ≤ 2 * (∑ j ∈ Finset.range d, p ^ j) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hd : d + 1 ≤ p ^ d :=
        (succ_le_two_pow d).trans (Nat.pow_le_pow_left hp d)
      rw [Finset.sum_range_succ]
      nlinarith

theorem affine_exponent_le (p d : ℕ) (hp : 2 ≤ p) :
    (p - 1) * (d * (d + 1)) ≤ 2 * (p ^ d - 1) := by
  have hquad := Nat.mul_le_mul_left (p - 1) (quadratic_le_two_geometric p d hp)
  have hgeom := geometric_identity p d (by omega)
  have hpos : 1 ≤ p ^ d := by omega
  have hpre : (p - 1) * (d * (d + 1)) + 2 ≤ 2 * p ^ d := by nlinarith
  omega

/-- Translation parameters and all endomorphism parameters already fit into
the exponential order budget needed by each primitive factor. -/
theorem affine_parameter_bound (p d : ℕ) (hp : 2 ≤ p) :
    (p ^ d) ^ (d + 1) ≤ 4 ^ (p ^ d - 1) := by
  calc
    (p ^ d) ^ (d + 1) = p ^ (d * (d + 1)) := by rw [pow_mul]
    _ ≤ (2 ^ (p - 1)) ^ (d * (d + 1)) :=
      Nat.pow_le_pow_left (le_two_pow_pred p (by omega)) _
    _ = 2 ^ ((p - 1) * (d * (d + 1))) := by rw [pow_mul]
    _ ≤ 2 ^ (2 * (p ^ d - 1)) :=
      Nat.pow_le_pow_right (by omega) (affine_exponent_le p d hp)
    _ = 4 ^ (p ^ d - 1) := by rw [pow_mul]; norm_num

end ContainerOrderArithmetic








namespace ContainerOrder

open scoped Classical BigOperators
open TranslationNormalizerAffine

universe u v

theorem card_map_le {G : Type u} {K : Type v} [Group G] [Group K] [Finite G]
    (H : Subgroup G) (f : G →* K) : Nat.card (H.map f) ≤ Nat.card H := by
  letI : Finite (H.map f) := Finite.of_surjective
    (CanonicalAffineFamily.mapOnto H f) (CanonicalAffineFamily.mapOnto_surjective H f)
  exact Nat.card_le_card_of_surjective
    (CanonicalAffineFamily.mapOnto H f) (CanonicalAffineFamily.mapOnto_surjective H f)

section Affine

variable {p : ℕ} [Fact p.Prime]
variable {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

/-- An affine element is determined by its translation vector and linear part.
The bound counts all linear automorphisms and needs no solubility hypothesis. -/
theorem card_affineSubgroup_le_parameters (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Nat.card (AffineContainer.affineSubgroup H) ≤
      Nat.card V * Nat.card (V ≃ₗ[ZMod p] V) := by
  letI : Finite (V ≃ₗ[ZMod p] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hnormal : Nat.card (normalizers (V := V)) ≤
      Nat.card (V × (V ≃ₗ[ZMod p] V)) :=
    Nat.card_le_card_of_injective
      (fun g : normalizers (V := V) => (g.1 0, linearPartHom (p := p) g))
      (affine_parameters_injective (p := p) (V := V))
  calc
    Nat.card (AffineContainer.affineSubgroup H) ≤ Nat.card (AffineContainer.linearPreimage H) :=
      Nat.card_le_card_of_surjective (AffineContainer.toAffine H)
        (AffineContainer.toAffine_surjective H)
    _ ≤ Nat.card (normalizers (V := V)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ Nat.card V * Nat.card (V ≃ₗ[ZMod p] V) := by
      simpa only [Nat.card_prod] using hnormal

theorem card_affineSubgroup_le_four_pow_pred [FiniteDimensional (ZMod p) V]
    (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Nat.card (AffineContainer.affineSubgroup H) ≤ 4 ^ (Nat.card V - 1) := by
  letI : Fintype V := Fintype.ofFinite _
  let d : ℕ := Module.finrank (ZMod p) V
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcard : Nat.card V = p ^ d := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card, d] using
      (Module.card_eq_pow_finrank (K := ZMod p) (V := V))
  have hlinear : Nat.card (V ≃ₗ[ZMod p] V) ≤ p ^ (d * d) := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card, d] using
      (LinearAutomorphismCardinality.card_linearEquiv_le_pow_finrank_sq
        (F := ZMod p) (V := V))
  calc
    Nat.card (AffineContainer.affineSubgroup H) ≤
        Nat.card V * Nat.card (V ≃ₗ[ZMod p] V) := card_affineSubgroup_le_parameters H
    _ ≤ p ^ d * p ^ (d * d) := Nat.mul_le_mul (le_of_eq hcard) hlinear
    _ = (p ^ d) ^ (d + 1) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      ring
    _ ≤ 4 ^ (p ^ d - 1) := ContainerOrderArithmetic.affine_parameter_bound p d hp
    _ = 4 ^ (Nat.card V - 1) := by rw [hcard]

end Affine

theorem canonical_container_order (n : ℕ) (i : CanonicalAffineFamily.Index n) :
    Nat.card (CanonicalAffineFamily.container n i) ≤ 4 ^ (n - 1) := by
  letI : Fact i.1.1.1.1.Prime := ⟨i.1.1.2.1⟩
  letI : FiniteDimensional (ZMod i.1.1.1.1) (CanonicalAffineFamily.Vector i.1.1) :=
    inferInstance
  have hv : Nat.card (CanonicalAffineFamily.Vector i.1.1) = n :=
    (CanonicalAffineFamily.vector_card i.1.1).trans i.1.2
  calc
    Nat.card (CanonicalAffineFamily.container n i) ≤
        Nat.card (AffineContainer.affineSubgroup i.2.1) :=
      card_map_le (AffineContainer.affineSubgroup i.2.1)
        (inCoordinatesHom (CanonicalAffineFamily.label i.1).symm)
    _ ≤ 4 ^ (Nat.card (CanonicalAffineFamily.Vector i.1.1) - 1) :=
      card_affineSubgroup_le_four_pow_pred i.2.1
    _ = 4 ^ (n - 1) := by rw [hv]

/-- The actual wreath parameter space maps onto the concrete wreath group,
including empty action domains. No abstract wreath-order theorem is needed. -/
theorem card_wreath_le {α : Type u} {β : Type v} [Finite α] [Finite β]
    (P : Subgroup (Equiv.Perm α)) (Q : Subgroup (Equiv.Perm β)) :
    Nat.card (ConcreteWreathAction.wreath P Q) ≤
      (Nat.card P) ^ (Nat.card β) * Nat.card Q := by
  let onto : (β → P) × Q → ConcreteWreathAction.wreath P Q :=
    fun z => ⟨ConcreteWreathAction.action P Q z.1 z.2,
      ConcreteWreathAction.action_mem P Q z.1 z.2⟩
  have honto : Function.Surjective onto := by
    rintro ⟨g, q, f, hg⟩
    exact ⟨(f, q), Subtype.ext hg.symm⟩
  simpa only [Nat.card_prod, Nat.card_fun] using
    (Nat.card_le_card_of_surjective onto honto)

private theorem product_pos (l : List ℕ) :
    (∀ q ∈ l, 2 ≤ q) → 0 < l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
      intro hl
      have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) (hl q (by simp))
      have htail : 0 < l.prod := ih (fun r hr => hl r (by simp [hr]))
      simpa only [List.prod_cons] using Nat.mul_pos hq htail

private theorem wreath_exponent (q s : ℕ) (hq : 1 ≤ q) (hs : 1 ≤ s) :
    (q - 1) * s + (s - 1) = q * s - 1 := by
  have hq' : q - 1 + 1 = q := by omega
  have hs' : s - 1 + 1 = s := by omega
  have hplus : (q - 1) * s + (s - 1) + 1 = q * s := by
    calc
      _ = (q - 1) * s + (s - 1 + 1) := by omega
      _ = (q - 1) * s + s := by rw [hs']
      _ = (q - 1 + 1) * s := by ring
      _ = q * s := by rw [hq']
  omega

theorem iterated_order (l : List ℕ) :
    (∀ q ∈ l, 2 ≤ q) → ∀ c : IteratedAffineContainers.Choices l,
      Nat.card (IteratedAffineContainers.iterated l c) ≤ 4 ^ (l.prod - 1) := by
  induction l with
  | nil =>
      intro _hl c
      let collapse : IteratedAffineContainers.iterated [] c → PUnit := fun _ => PUnit.unit
      have hinj : Function.Injective collapse := by
        intro g h _
        apply Subtype.ext
        apply Equiv.ext
        intro x
        exact Subsingleton.elim _ _
      simpa using (Nat.card_le_card_of_injective collapse hinj)
  | cons q l ih =>
      intro hl c
      have hq : 2 ≤ q := hl q (by simp)
      have htail : ∀ r ∈ l, 2 ≤ r := fun r hr => hl r (by simp [hr])
      have hs : 1 ≤ l.prod := product_pos l htail
      calc
        Nat.card (IteratedAffineContainers.iterated (q :: l) c) ≤
            (Nat.card (CanonicalAffineFamily.container q c.1)) ^
              Nat.card (IteratedAffineContainers.Space l) *
                Nat.card (IteratedAffineContainers.iterated l c.2) :=
          card_wreath_le (CanonicalAffineFamily.container q c.1)
            (IteratedAffineContainers.iterated l c.2)
        _ ≤ (4 ^ (q - 1)) ^ l.prod * 4 ^ (l.prod - 1) := by
          rw [IteratedAffineContainers.space_card]
          exact Nat.mul_le_mul
            (Nat.pow_le_pow_left (canonical_container_order q c.1) l.prod) (ih htail c.2)
        _ = 4 ^ ((q - 1) * l.prod + (l.prod - 1)) := by rw [← pow_mul, ← pow_add]
        _ = 4 ^ ((q :: l).prod - 1) := by
          rw [wreath_exponent q l.prod (by omega) hs, List.prod_cons]

theorem transitive_container_order (n : ℕ) (i : IteratedAffineContainers.Index n) :
    Nat.card (IteratedAffineContainers.container n i) ≤ 4 ^ (n - 1) := by
  calc
    Nat.card (IteratedAffineContainers.container n i) ≤
        Nat.card (IteratedAffineContainers.iterated i.1.1 i.2) :=
      card_map_le (IteratedAffineContainers.iterated i.1.1 i.2)
        (inCoordinatesHom (IteratedAffineContainers.label i.1).symm)
    _ ≤ 4 ^ (i.1.1.prod - 1) := iterated_order i.1.1 i.1.2.1 i.2
    _ = 4 ^ (n - 1) := by rw [i.1.2.2]

theorem labelled_local_order {n : ℕ} (i : LabelledOrbitContainers.LabelledIndex n)
    (q : Quotient i.1) :
    Nat.card (LabelledOrbitContainers.localContainer i q) ≤
      4 ^ Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q) := by
  calc
    Nat.card (LabelledOrbitContainers.localContainer i q) ≤
        Nat.card (IteratedAffineContainers.container
          (Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q)) (i.2.1 q)) :=
      card_map_le (IteratedAffineContainers.container
        (Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q)) (i.2.1 q))
        (inCoordinatesHom (LabelledOrbitContainers.localEquiv i q).symm)
    _ ≤ 4 ^ (Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q) - 1) :=
      transitive_container_order _ _
    _ ≤ 4 ^ Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.sub_le _ _)

theorem product_le_pow_sum {ι : Type*} (s : Finset ι) (a m : ι → ℕ) (b : ℕ)
    (h : ∀ i : ι, a i ≤ b ^ m i) :
    (∏ i ∈ s, a i) ≤ b ^ (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      calc
        a i * (∏ j ∈ s, a j) ≤ b ^ m i * b ^ (∑ j ∈ s, m j) :=
          Nat.mul_le_mul (h i) ih
        _ = b ^ (m i + ∑ j ∈ s, m j) := by rw [pow_add]

theorem labelled_container_order (n : ℕ) (i : LabelledOrbitContainers.LabelledIndex n) :
    Nat.card (LabelledOrbitContainers.container n i) ≤ 4 ^ n := by
  classical
  letI : Fintype (Quotient i.1) := Fintype.ofFinite _
  letI : ∀ q : Quotient i.1, Fintype (LabelledOrbitContainers.localContainer i q) :=
    fun q => Fintype.ofFinite _
  have hpi : Nat.card (∀ q : Quotient i.1, LabelledOrbitContainers.localContainer i q) =
      ∏ q : Quotient i.1, Nat.card (LabelledOrbitContainers.localContainer i q) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi]
  calc
    Nat.card (LabelledOrbitContainers.container n i) ≤
        Nat.card (OrbitContainerAssembly.productContainer (LabelledOrbitContainers.localContainer i)) :=
      card_map_le (OrbitContainerAssembly.productContainer (LabelledOrbitContainers.localContainer i))
        (inCoordinatesHom (LabelledOrbitFamilyCount.totalEquiv i.1).symm)
    _ ≤ Nat.card (∀ q : Quotient i.1, LabelledOrbitContainers.localContainer i q) :=
      Nat.card_le_card_of_surjective
        (OrbitContainerAssembly.productOnto (LabelledOrbitContainers.localContainer i))
        (OrbitContainerAssembly.productOnto_surjective (LabelledOrbitContainers.localContainer i))
    _ = ∏ q : Quotient i.1, Nat.card (LabelledOrbitContainers.localContainer i q) := hpi
    _ ≤ 4 ^ (∑ q : Quotient i.1, Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q)) :=
      product_le_pow_sum Finset.univ
        (fun q => Nat.card (LabelledOrbitContainers.localContainer i q))
        (fun q => Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q)) 4 (labelled_local_order i)
    _ = 4 ^ n := by rw [LabelledOrbitFamilyCount.sum_fiber_cards i.1]

/-- Every soluble subgroup is covered by an actual container of order at most
4^n. This includes degree zero and uses no separate Dixon theorem. -/
theorem soluble_perm_order_nat (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    [Group.IsSolvable D] : Nat.card D ≤ 4 ^ n := by
  obtain ⟨i, _hpart, hD⟩ := LabelledOrbitContainers.covers_soluble_exact_partition D
  let inclusion : D → LabelledOrbitContainers.container n i := fun g => ⟨g.1, hD g.2⟩
  have hinj : Function.Injective inclusion := by
    intro g h heq
    exact Subtype.ext (congrArg Subtype.val heq)
  exact (Nat.card_le_card_of_injective inclusion hinj).trans (labelled_container_order n i)

/-- The exact Fin-labelled real order estimate consumed by support relabelling. -/
theorem soluble_perm_order_bound (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : Group.IsSolvable D) :
    (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ)) := by
  letI : Group.IsSolvable D := hD
  have hnat := soluble_perm_order_nat n D
  have hreal : (Nat.card D : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
  calc
    (Nat.card D : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := hreal
    _ = ((2 : ℝ) ^ (2 : ℝ)) ^ n := by norm_num
    _ = (2 : ℝ) ^ (2 * (n : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 : ℝ)) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

end ContainerOrder







namespace BoundedOrbitStructuralTransfer

theorem target_H2_of_large
    (hlarge : ∃ C : ℕ, FinLargeOrbitTupleBound C) :
    ∃ (C : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g : ℕ → ℝ, Monotone g →
      (∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
        (∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) →
        (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
      ∀ n : ℕ, (Nat.card {A : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable A} : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + K * n * Real.sqrt n) := by
  exact target_H2_of_order_and_large
    _root_.ContainerOrder.soluble_perm_order_bound hlarge

end BoundedOrbitStructuralTransfer


/- Full-type guards for the twelve actual order theorems and the final conditional reduction. -/

namespace OMA.Research.ContainerOrder.Guards

open scoped BigOperators

universe u v

theorem card_map_le {G : Type u} {K : Type v} [Group G] [Group K] [Finite G]
    (H : Subgroup G) (f : G →* K) : Nat.card (H.map f) ≤ Nat.card H :=
  _root_.ContainerOrder.card_map_le H f

theorem card_affineSubgroup_le_parameters {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Nat.card (_root_.AffineContainer.affineSubgroup H) ≤
      Nat.card V * Nat.card (V ≃ₗ[ZMod p] V) :=
  _root_.ContainerOrder.card_affineSubgroup_le_parameters (p := p) (V := V) H

theorem card_affineSubgroup_le_four_pow_pred {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [FiniteDimensional (ZMod p) V] (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Nat.card (_root_.AffineContainer.affineSubgroup H) ≤ 4 ^ (Nat.card V - 1) :=
  _root_.ContainerOrder.card_affineSubgroup_le_four_pow_pred (p := p) (V := V) H

theorem canonical_container_order (n : ℕ) (i : _root_.CanonicalAffineFamily.Index n) :
    Nat.card (_root_.CanonicalAffineFamily.container n i) ≤ 4 ^ (n - 1) :=
  _root_.ContainerOrder.canonical_container_order n i

theorem card_wreath_le {α : Type u} {β : Type v} [Finite α] [Finite β]
    (P : Subgroup (Equiv.Perm α)) (Q : Subgroup (Equiv.Perm β)) :
    Nat.card (_root_.ConcreteWreathAction.wreath P Q) ≤
      (Nat.card P) ^ (Nat.card β) * Nat.card Q :=
  _root_.ContainerOrder.card_wreath_le P Q

theorem iterated_order (l : List ℕ) :
    (∀ q ∈ l, 2 ≤ q) → ∀ c : _root_.IteratedAffineContainers.Choices l,
      Nat.card (_root_.IteratedAffineContainers.iterated l c) ≤ 4 ^ (l.prod - 1) :=
  _root_.ContainerOrder.iterated_order l

theorem transitive_container_order (n : ℕ) (i : _root_.IteratedAffineContainers.Index n) :
    Nat.card (_root_.IteratedAffineContainers.container n i) ≤ 4 ^ (n - 1) :=
  _root_.ContainerOrder.transitive_container_order n i

theorem labelled_local_order {n : ℕ} (i : _root_.LabelledOrbitContainers.LabelledIndex n)
    (q : Quotient i.1) :
    Nat.card (_root_.LabelledOrbitContainers.localContainer i q) ≤
      4 ^ Nat.card (_root_.LabelledOrbitFamilyCount.Fiber i.1 q) :=
  _root_.ContainerOrder.labelled_local_order i q

theorem product_le_pow_sum {ι : Type*} (s : Finset ι) (a m : ι → ℕ) (b : ℕ)
    (h : ∀ i : ι, a i ≤ b ^ m i) :
    (∏ i ∈ s, a i) ≤ b ^ (∑ i ∈ s, m i) :=
  _root_.ContainerOrder.product_le_pow_sum s a m b h

theorem labelled_container_order (n : ℕ) (i : _root_.LabelledOrbitContainers.LabelledIndex n) :
    Nat.card (_root_.LabelledOrbitContainers.container n i) ≤ 4 ^ n :=
  _root_.ContainerOrder.labelled_container_order n i

theorem soluble_perm_order_nat (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    [Group.IsSolvable D] : Nat.card D ≤ 4 ^ n :=
  _root_.ContainerOrder.soluble_perm_order_nat n D

theorem soluble_perm_order_bound (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : Group.IsSolvable D) :
    (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ)) :=
  _root_.ContainerOrder.soluble_perm_order_bound n D hD

end OMA.Research.ContainerOrder.Guards

namespace OMA.Research.BoundedOrbitStructuralTransfer.Guards

/-- The hypothesis and conclusion are written literally, including the ordinary
large-orbit generating-tuple requirement. The guard adds no order premise. -/
theorem target_H2_of_large
    (hlarge : ∃ C : ℕ,
      ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
        (∀ x : Fin n, C ≤ Nat.card (MulAction.orbit D x)) →
        ∃ j : ℕ, 32 * j ≤ n ∧ ∃ y : Fin j → Equiv.Perm (Fin n),
          Subgroup.closure (Set.range y) = D) :
    ∃ (C : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g : ℕ → ℝ, Monotone g →
      (∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
        (∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) →
        (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
      ∀ n : ℕ, (Nat.card {A : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable A} : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + K * n * Real.sqrt n) :=
  _root_.BoundedOrbitStructuralTransfer.target_H2_of_large hlarge

end OMA.Research.BoundedOrbitStructuralTransfer.Guards


#print axioms _root_.ContainerOrder.card_map_le
#print axioms _root_.OMA.Research.ContainerOrder.Guards.card_map_le
#print axioms _root_.ContainerOrder.card_affineSubgroup_le_parameters
#print axioms _root_.OMA.Research.ContainerOrder.Guards.card_affineSubgroup_le_parameters
#print axioms _root_.ContainerOrder.card_affineSubgroup_le_four_pow_pred
#print axioms _root_.OMA.Research.ContainerOrder.Guards.card_affineSubgroup_le_four_pow_pred
#print axioms _root_.ContainerOrder.canonical_container_order
#print axioms _root_.OMA.Research.ContainerOrder.Guards.canonical_container_order
#print axioms _root_.ContainerOrder.card_wreath_le
#print axioms _root_.OMA.Research.ContainerOrder.Guards.card_wreath_le
#print axioms _root_.ContainerOrder.iterated_order
#print axioms _root_.OMA.Research.ContainerOrder.Guards.iterated_order
#print axioms _root_.ContainerOrder.transitive_container_order
#print axioms _root_.OMA.Research.ContainerOrder.Guards.transitive_container_order
#print axioms _root_.ContainerOrder.labelled_local_order
#print axioms _root_.OMA.Research.ContainerOrder.Guards.labelled_local_order
#print axioms _root_.ContainerOrder.product_le_pow_sum
#print axioms _root_.OMA.Research.ContainerOrder.Guards.product_le_pow_sum
#print axioms _root_.ContainerOrder.labelled_container_order
#print axioms _root_.OMA.Research.ContainerOrder.Guards.labelled_container_order
#print axioms _root_.ContainerOrder.soluble_perm_order_nat
#print axioms _root_.OMA.Research.ContainerOrder.Guards.soluble_perm_order_nat
#print axioms _root_.ContainerOrder.soluble_perm_order_bound
#print axioms _root_.OMA.Research.ContainerOrder.Guards.soluble_perm_order_bound
#print axioms _root_.BoundedOrbitStructuralTransfer.target_H2_of_large
#print axioms _root_.OMA.Research.BoundedOrbitStructuralTransfer.Guards.target_H2_of_large
