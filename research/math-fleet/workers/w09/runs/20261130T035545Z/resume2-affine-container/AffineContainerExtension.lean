/-!
Actual affine overgroups attached to linear subgroups. This section is appended
to the frozen TranslationNormalizerAffine source in the standalone bundle.
The public Mathlib Solvable documentation supplies the extension and injective
solvability API names; actual pinned-runtime compilation remains outstanding.
-/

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
