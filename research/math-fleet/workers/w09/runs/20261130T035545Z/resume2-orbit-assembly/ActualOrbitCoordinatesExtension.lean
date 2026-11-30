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
