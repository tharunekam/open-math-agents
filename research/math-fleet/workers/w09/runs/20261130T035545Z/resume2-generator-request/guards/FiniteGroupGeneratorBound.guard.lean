/-!
Explicit expected types for all ten public finite-group generator theorems.
The adapter appends this fragment to the exact reviewed source.  Each
declaration spells out its group and finiteness assumptions.  All source
references, including the public definition `prepend`, are root-qualified.
This fragment has not been compiled or kernel-checked in this session.
-/

namespace OMA.Research.FiniteGroupGeneratorBound.Guards

theorem mem_closure_prepend {G : Type*} [Group G] {t : ℕ}
    (g : G) (x : Fin t → G) :
    g ∈ Subgroup.closure
      (Set.range (_root_.FiniteGroupGeneratorBound.prepend g x)) :=
  _root_.FiniteGroupGeneratorBound.mem_closure_prepend (G := G) g x

theorem closure_le_closure_prepend {G : Type*} [Group G] {t : ℕ}
    (g : G) (x : Fin t → G) :
    Subgroup.closure (Set.range x) ≤
      Subgroup.closure
        (Set.range (_root_.FiniteGroupGeneratorBound.prepend g x)) :=
  _root_.FiniteGroupGeneratorBound.closure_le_closure_prepend (G := G) g x

theorem closure_prepend_le {G : Type*} [Group G] {t : ℕ}
    (H : Subgroup G) (g : G) (x : Fin t → G)
    (hg : g ∈ H) (hx : Subgroup.closure (Set.range x) ≤ H) :
    Subgroup.closure
      (Set.range (_root_.FiniteGroupGeneratorBound.prepend g x)) ≤ H :=
  _root_.FiniteGroupGeneratorBound.closure_prepend_le (G := G) H g x hg hx

theorem closure_prepend_one_eq {G : Type*} [Group G] {t : ℕ}
    (x : Fin t → G) :
    Subgroup.closure
      (Set.range (_root_.FiniteGroupGeneratorBound.prepend 1 x)) =
      Subgroup.closure (Set.range x) :=
  _root_.FiniteGroupGeneratorBound.closure_prepend_one_eq (G := G) x

theorem exists_padding {G : Type*} [Group G] {j t : ℕ}
    (hjt : j ≤ t) (x : Fin j → G) :
    ∃ y : Fin t → G,
      Subgroup.closure (Set.range y) = Subgroup.closure (Set.range x) :=
  _root_.FiniteGroupGeneratorBound.exists_padding (G := G) hjt x

theorem two_mul_card_le_of_mem_not_mem {G : Type*} [Group G] [Finite G]
    (K L : Subgroup G) (hKL : K ≤ L)
    (g : G) (hgL : g ∈ L) (hgK : g ∉ K) :
    2 * Nat.card K ≤ Nat.card L :=
  _root_.FiniteGroupGeneratorBound.two_mul_card_le_of_mem_not_mem
    (G := G) K L hKL g hgL hgK

theorem exists_tuple_with_order_growth {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (t : ℕ) :
    ∃ x : Fin t → G, Subgroup.closure (Set.range x) ≤ H ∧
      (Subgroup.closure (Set.range x) = H ∨
        2 ^ t ≤ Nat.card (Subgroup.closure (Set.range x))) :=
  _root_.FiniteGroupGeneratorBound.exists_tuple_with_order_growth (G := G) H t

theorem subgroup_exists_generating_tuple_of_card_le
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (t : ℕ)
    (hcard : Nat.card H ≤ 2 ^ t) :
    ∃ x : Fin t → G, Subgroup.closure (Set.range x) = H :=
  _root_.FiniteGroupGeneratorBound.subgroup_exists_generating_tuple_of_card_le
    (G := G) H t hcard

theorem every_subgroup_generated_by_tuple
    {G : Type*} [Group G] [Finite G] (t : ℕ) (hG : Nat.card G ≤ 2 ^ t) :
    ∀ H : Subgroup G, ∃ x : Fin t → G,
      Subgroup.closure (Set.range x) = H :=
  _root_.FiniteGroupGeneratorBound.every_subgroup_generated_by_tuple (G := G) t hG

theorem card_subgroup_le_pow_of_card_le
    {G : Type*} [Group G] [Finite G] (t : ℕ) (hG : Nat.card G ≤ 2 ^ t) :
    Nat.card (Subgroup G) ≤ (Nat.card G) ^ t :=
  _root_.FiniteGroupGeneratorBound.card_subgroup_le_pow_of_card_le (G := G) t hG

end OMA.Research.FiniteGroupGeneratorBound.Guards
