/-!
Explicit selected theorem types for PrimitiveSolubleAffine.
All source-defined types and source theorem references are root-qualified.
This fragment has not been compiled; immutable guard binding is pending.
-/

namespace OMA.Research.Structural.PrimitiveSolubleAffine.Guards

universe u v w

theorem exists_normal_elem_abelian {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : Nontrivial G) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup G),
      N.Normal ∧ N ≠ ⊥ ∧ (∀ x y : N, x * y = y * x) ∧ (∀ x : N, x ^ p = 1) :=
  _root_.PrimitiveSolubleAction.exists_normal_elem_abelian (G := G) hG

theorem nontrivial_of_transitive {α : Type u} [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) (htrans : _root_.PrimitiveSolubleAction.IsTransitive D) : Nontrivial D :=
  _root_.PrimitiveSolubleAction.nontrivial_of_transitive (α := α) D htrans

theorem normal_subgroup_transitive {α : Type u}
    (D : Subgroup (Equiv.Perm α)) (hprim : _root_.PrimitiveSolubleAction.IsPrimitive D)
    (N : Subgroup D) (hN : N.Normal) (hN_ne : N ≠ ⊥) :
    ∀ x y : α, ∃ g : N, ((g : D) : Equiv.Perm α) x = y :=
  _root_.PrimitiveSolubleAction.normal_subgroup_transitive (α := α) D hprim N hN hN_ne

theorem exists_normal_elem_abelian_transitive {α : Type u} [Fintype α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D] (hprim : _root_.PrimitiveSolubleAction.IsPrimitive D) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup D),
      N.Normal ∧ N ≠ ⊥ ∧ (∀ a b : N, a * b = b * a) ∧
      (∀ a : N, a ^ p = 1) ∧
      (∀ x y : α, ∃ a : N, ((a : D) : Equiv.Perm α) x = y) :=
  _root_.PrimitiveSolubleAction.exists_normal_elem_abelian_transitive (α := α) D hprim

theorem exists_primitive_soluble_affine_coordinates
    {α : Type u} [Fintype α] [Nontrivial α]
    (D : Subgroup (Equiv.Perm α)) [Group.IsSolvable D]
    (hprim : _root_.PrimitiveSolubleAction.IsPrimitive D) (x₀ : α) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (N : Subgroup D)
      (hcomm : ∀ a b : N, a * b = b * a) (hpow : ∀ a : N, a ^ p = 1),
      letI : Fact p.Prime := hp
      letI : CommGroup N := _root_.TranslationNormalizerAffine.commGroupOfCommuting D N hcomm
      letI : Module (ZMod p) (Additive N) :=
        _root_.TranslationNormalizerAffine.primeTorsionModule p
          (fun a : Additive N => hpow (Additive.toMul a))
      ∃ (e : Additive N ≃ α) (L : D →* (Additive N ≃ₗ[ZMod p] Additive N)),
        N.Normal ∧ N ≠ ⊥ ∧ e 0 = x₀ ∧
        1 ≤ Module.finrank (ZMod p) (Additive N) ∧
        Fintype.card α = p ^ Module.finrank (ZMod p) (Additive N) ∧
        Function.Injective (fun g : D => (e.symm ((g : Equiv.Perm α) x₀), L g)) ∧
        Group.IsSolvable L.range ∧
        ∀ (g : D) (x : Additive N),
          e.symm ((g : Equiv.Perm α) (e x)) =
            e.symm ((g : Equiv.Perm α) x₀) + L g x :=
  _root_.PrimitiveSolubleAction.exists_primitive_soluble_affine_coordinates (α := α) D hprim x₀

end OMA.Research.Structural.PrimitiveSolubleAffine.Guards
