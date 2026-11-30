/-!
Transport of the exact finite-label hypotheses to actual small/large supports.
This extension proves orbit and subgroup-cardinality invariance under a fixed
coordinate equivalence. It supplies no large-orbit generator or order theorem.
Candidate source only; no compiler or kernel result is asserted.
-/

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
