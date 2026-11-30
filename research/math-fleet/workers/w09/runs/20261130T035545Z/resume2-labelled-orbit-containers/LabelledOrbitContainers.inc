/-!
Actual labelled soluble containers with the original subgroup's exact orbit partition.

This extension consumes the concrete counted index, the proved transitive coarse
containers, and actual orbit-coordinate/product actions. The fixed fiber labels
are construction data, not additional choices in the family index.
Candidate source only: no compiler or kernel acceptance is asserted.
-/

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
