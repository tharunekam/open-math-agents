/-!
Connect the actual small/large orbit split to the exact global transfer.
The large-orbit ordinary tuple theorem and soluble order theorem are explicit
parameters. This file proves the remaining transport and counting implication;
it does not assert either input as an axiom or claim an unconditional H2 proof.
-/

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
