import Mathlib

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
