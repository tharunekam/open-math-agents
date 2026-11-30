
/-!
The actual ambient conjugation representation on a stored elementary normal
factor. All normality and linearity facts are proved from the layer data.
This extension is an uncompiled source candidate, not a generator estimate.
-/

namespace ElementaryLayerAction

open ElementaryNormalSeries

universe u
variable {G : Type u} [Group G] {L K : Subgroup G}

/-- Ambient conjugation restricts to K using its stored G-normality. -/
def upperConjugation (layer : ElementaryLayer L K) (g : G) : K →* K where
  toFun x := ⟨g * (x : G) * g⁻¹, layer.upper_normal.conj_mem x x.property g⟩
  map_one' := by
    apply Subtype.ext
    change g * 1 * g⁻¹ = 1
    group
  map_mul' x y := by
    apply Subtype.ext
    change g * ((x : G) * (y : G)) * g⁻¹ =
      (g * (x : G) * g⁻¹) * (g * (y : G) * g⁻¹)
    group

theorem upperConjugation_one (layer : ElementaryLayer L K) (x : K) :
    upperConjugation layer 1 x = x := by
  apply Subtype.ext
  change (1 : G) * (x : G) * 1⁻¹ = (x : G)
  group

theorem upperConjugation_mul (layer : ElementaryLayer L K) (g h : G) (x : K) :
    upperConjugation layer (g * h) x =
      upperConjugation layer g (upperConjugation layer h x) := by
  apply Subtype.ext
  change (g * h) * (x : G) * (g * h)⁻¹ =
    g * (h * (x : G) * h⁻¹) * g⁻¹
  group

/-- The same ambient conjugation preserves the lower subgroup inside K. -/
theorem upperConjugation_preserves_lower (layer : ElementaryLayer L K) (g : G) :
    L.comap K.subtype ≤ (L.comap K.subtype).comap (upperConjugation layer g) := by
  intro x hx
  change g * (x : G) * g⁻¹ ∈ L
  exact layer.lower_normal.conj_mem (x : G) hx g

/-- The actual quotient homomorphism descends because lower preservation was proved. -/
def quotientConjugation (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    (K ⧸ L.comap K.subtype) →* (K ⧸ L.comap K.subtype) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  exact QuotientGroup.map (L.comap K.subtype) (L.comap K.subtype)
    (upperConjugation layer g) (upperConjugation_preserves_lower layer g)

theorem quotientConjugation_mk (layer : ElementaryLayer L K) (g : G) (x : K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    quotientConjugation layer g ((QuotientGroup.mk' (L.comap K.subtype)) x) =
      (QuotientGroup.mk' (L.comap K.subtype)) (upperConjugation layer g x) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  exact QuotientGroup.map_mk' (L.comap K.subtype) (L.comap K.subtype)
    (upperConjugation layer g) (upperConjugation_preserves_lower layer g) x

theorem quotientConjugation_one (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ z : K ⧸ L.comap K.subtype, quotientConjugation layer 1 z = z := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (L.comap K.subtype) z
  rw [quotientConjugation_mk layer 1 x, upperConjugation_one layer x]

theorem quotientConjugation_mul (layer : ElementaryLayer L K) (g h : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ z : K ⧸ L.comap K.subtype,
      quotientConjugation layer (g * h) z =
        quotientConjugation layer g (quotientConjugation layer h z) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (L.comap K.subtype) z
  rw [quotientConjugation_mk layer (g * h) x,
    quotientConjugation_mk layer h x,
    quotientConjugation_mk layer g (upperConjugation layer h x),
    upperConjugation_mul layer g h x]

theorem quotientConjugation_inv_left (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ z : K ⧸ L.comap K.subtype,
      quotientConjugation layer g⁻¹ (quotientConjugation layer g z) = z := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro z
  rw [← quotientConjugation_mul layer g⁻¹ g z, inv_mul_cancel,
    quotientConjugation_one layer z]

theorem quotientConjugation_inv_right (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ z : K ⧸ L.comap K.subtype,
      quotientConjugation layer g (quotientConjugation layer g⁻¹ z) = z := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro z
  rw [← quotientConjugation_mul layer g g⁻¹ z, mul_inv_cancel,
    quotientConjugation_one layer z]

/-- Inverse ambient conjugation supplies the inverse on the actual quotient. -/
def quotientConjugationEquiv (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    (K ⧸ L.comap K.subtype) ≃* (K ⧸ L.comap K.subtype) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  exact {
    toFun := quotientConjugation layer g
    invFun := quotientConjugation layer g⁻¹
    left_inv := quotientConjugation_inv_left layer g
    right_inv := quotientConjugation_inv_right layer g
    map_mul' := (quotientConjugation layer g).map_mul
  }

def quotientConjugationHom (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    G →* ((K ⧸ L.comap K.subtype) ≃* (K ⧸ L.comap K.subtype)) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  exact {
    toFun := quotientConjugationEquiv layer
    map_one' := by
      ext z
      exact quotientConjugation_one layer z
    map_mul' := by
      intro g h
      ext z
      exact quotientConjugation_mul layer g h z
  }

/-- Inner conjugation by K is trivial on the abelian factor K/L. -/
theorem quotientConjugation_of_mem_upper (layer : ElementaryLayer L K)
    (g : G) (hg : g ∈ K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    ∀ z : K ⧸ L.comap K.subtype, quotientConjugation layer g z = z := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (L.comap K.subtype) z
  let k : K := ⟨g, hg⟩
  let π := QuotientGroup.mk' (L.comap K.subtype)
  have hupper : upperConjugation layer g x = k * x * k⁻¹ := by
    apply Subtype.ext
    rfl
  calc
    quotientConjugation layer g (π x) = π (upperConjugation layer g x) :=
      quotientConjugation_mk layer g x
    _ = π (k * x * k⁻¹) := congrArg π hupper
    _ = π k * π x * (π k)⁻¹ := by rw [map_mul, map_mul, map_inv]
    _ = π x := by
      rw [layer.factor_commutative (π k) (π x), mul_assoc, mul_inv_cancel, mul_one]

/-- The canonical commutative structure used in the frozen dimension theorem. -/
def factorCommGroup (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    CommGroup (K ⧸ L.comap K.subtype) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  exact commGroupOfCommuting layer.factor_commutative

/-- Exactly the canonical prime-field scalar structure from the series package. -/
def factorModule (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  exact primeTorsionModule layer.prime
    (fun a : Additive (K ⧸ L.comap K.subtype) =>
      layer.factor_power (Additive.toMul a))

/-- The quotient conjugation equivalence written on the additive factor. -/
def additiveConjugation (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    Additive (K ⧸ L.comap K.subtype) ≃+ Additive (K ⧸ L.comap K.subtype) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  exact {
    toFun := fun x => Additive.toMul.symm
      (quotientConjugation layer g (Additive.toMul x))
    invFun := fun x => Additive.toMul.symm
      (quotientConjugation layer g⁻¹ (Additive.toMul x))
    left_inv := by
      intro x
      apply Additive.toMul.injective
      change quotientConjugation layer g⁻¹
        (quotientConjugation layer g (Additive.toMul x)) = Additive.toMul x
      exact quotientConjugation_inv_left layer g (Additive.toMul x)
    right_inv := by
      intro x
      apply Additive.toMul.injective
      change quotientConjugation layer g
        (quotientConjugation layer g⁻¹ (Additive.toMul x)) = Additive.toMul x
      exact quotientConjugation_inv_right layer g (Additive.toMul x)
    map_add' := by
      intro x y
      apply Additive.toMul.injective
      change quotientConjugation layer g (Additive.toMul x * Additive.toMul y) =
        quotientConjugation layer g (Additive.toMul x) *
          quotientConjugation layer g (Additive.toMul y)
      exact (quotientConjugation layer g).map_mul _ _
  }

/-- Canonical scalars are repeated addition, so actual conjugation is linear. -/
def linearConjugation (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    Additive (K ⧸ L.comap K.subtype) ≃ₗ[ZMod layer.prime]
      Additive (K ⧸ L.comap K.subtype) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  let f := additiveConjugation layer g
  exact {
    toFun := f
    invFun := f.symm
    left_inv := f.symm_apply_apply
    right_inv := f.apply_symm_apply
    map_add' := f.map_add
    map_smul' := by
      intro c x
      change f (c.val • x) = c.val • f x
      exact f.map_nsmul c.val x
  }

/-- The requested ambient representation; product order follows actual conjugation. -/
def linearConjugationHom (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    G →* (Additive (K ⧸ L.comap K.subtype) ≃ₗ[ZMod layer.prime]
      Additive (K ⧸ L.comap K.subtype)) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  exact {
    toFun := linearConjugation layer
    map_one' := by
      ext x
      apply Additive.toMul.injective
      change quotientConjugation layer 1 (Additive.toMul x) = Additive.toMul x
      exact quotientConjugation_one layer (Additive.toMul x)
    map_mul' := by
      intro g h
      ext x
      apply Additive.toMul.injective
      change quotientConjugation layer (g * h) (Additive.toMul x) =
        quotientConjugation layer g (quotientConjugation layer h (Additive.toMul x))
      exact quotientConjugation_mul layer g h (Additive.toMul x)
  }

theorem linearConjugationHom_toMul (layer : ElementaryLayer L K) (g : G) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    ∀ x : Additive (K ⧸ L.comap K.subtype),
      Additive.toMul (linearConjugationHom layer g x) =
        quotientConjugation layer g (Additive.toMul x) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  intro x
  rfl

/-- On an actual quotient representative, the representation is ambient conjugation. -/
theorem linearConjugationHom_mk (layer : ElementaryLayer L K) (g : G) (x : K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    Additive.toMul (linearConjugationHom layer g
      (Additive.toMul.symm ((QuotientGroup.mk' (L.comap K.subtype)) x))) =
      (QuotientGroup.mk' (L.comap K.subtype)) (upperConjugation layer g x) := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  change quotientConjugation layer g ((QuotientGroup.mk' (L.comap K.subtype)) x) = _
  exact quotientConjugation_mk layer g x

theorem upper_le_linearConjugation_ker (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    K ≤ (linearConjugationHom layer).ker := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  intro g hg
  change linearConjugationHom layer g = 1
  ext x
  apply Additive.toMul.injective
  change quotientConjugation layer g (Additive.toMul x) = Additive.toMul x
  exact quotientConjugation_of_mem_upper layer g hg (Additive.toMul x)

/-- The canonical representation retains precisely the stored factor dimension. -/
theorem finrank_eq_dimension [Finite G] (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    Module.finrank (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) =
      layer.dimension := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  change layer.factorDimension = layer.dimension
  exact layer.factorDimension_eq

theorem linearConjugation_range_soluble [Group.IsSolvable G]
    (layer : ElementaryLayer L K) :
    letI : (L.comap K.subtype).Normal := layer.factor_normal
    letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
    letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
    letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
      factorModule layer
    Group.IsSolvable (linearConjugationHom layer).range := by
  letI : (L.comap K.subtype).Normal := layer.factor_normal
  letI : CommGroup (K ⧸ L.comap K.subtype) := factorCommGroup layer
  letI : Fact layer.prime.Prime := ⟨layer.prime_is_prime⟩
  letI : Module (ZMod layer.prime) (Additive (K ⧸ L.comap K.subtype)) :=
    factorModule layer
  exact Group.isSolvable_of_surjective (linearConjugationHom layer).rangeRestrict_surjective

end ElementaryLayerAction
