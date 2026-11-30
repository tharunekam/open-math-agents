/-!
Actual small/large support splitting and a conditional kernel-lift reduction.
All support sets are unions of actual partition fibers. The generator input is
an explicit theorem parameter about actual large-orbit images, never an axiom.
Candidate source only; no Lean compilation or kernel result is asserted.
-/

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
