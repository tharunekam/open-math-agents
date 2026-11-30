/-!
Canonical per-degree affine families. This section is assembled with the exact
reviewed standard-coordinate, affine-container, linear-subgroup-counting, and
dependent-family sources. It is not a standalone compilation unit by itself.
No compiler or kernel acceptance is claimed.
-/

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
