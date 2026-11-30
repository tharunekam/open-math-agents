/-!
Explicit expected types for all twenty-six public declarations in the exact
linear-automorphism subgroup bundle: ten group-generator, six arithmetic,
seven linear-cardinality, and three composition declarations. Every theorem
spells out its complete section hypotheses. All custom definition and theorem
references are root-qualified. No compilation or axiom report is claimed.
-/

namespace OMA.Research.LinearAutomorphismSubgroupBound.Guards

universe u v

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

theorem fourth_succ_le_twice (m : ℕ) (hm : 6 ≤ m) :
    (m + 1) ^ 4 ≤ 2 * m ^ 4 :=
  _root_.CoarseContainerArithmetic.fourth_succ_le_twice m hm

theorem fourth_le_64_mul_two_pow_pred (m : ℕ) (hm : 1 ≤ m) :
    m ^ 4 ≤ 64 * 2 ^ (m - 1) :=
  _root_.CoarseContainerArithmetic.fourth_le_64_mul_two_pow_pred m hm

theorem add_le_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b :=
  _root_.CoarseContainerArithmetic.add_le_mul_of_two_le a b ha hb

theorem list_sum_le_prod_of_two_le (l : List ℕ)
    (hl : ∀ a ∈ l, 2 ≤ a) : l.sum ≤ l.prod :=
  _root_.CoarseContainerArithmetic.list_sum_le_prod_of_two_le l hl

theorem pow_sq_le_two_pow_of_fourth_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hfourth : m ^ 4 ≤ 64 * q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) :=
  _root_.CoarseContainerArithmetic.pow_sq_le_two_pow_of_fourth_bound
    M m q hM hfourth

theorem pow_sq_le_two_pow_of_dyadic_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hm : 1 ≤ m)
    (hq : 2 ^ (m - 1) ≤ q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) :=
  _root_.CoarseContainerArithmetic.pow_sq_le_two_pow_of_dyadic_bound M m q hM hm hq


theorem card_linearEquiv_le_card_fun
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V] [Finite V] :
    Nat.card (V ≃ₗ[F] V) ≤ (Nat.card V) ^ (Nat.card V) :=
  _root_.LinearAutomorphismCardinality.card_linearEquiv_le_card_fun
    (F := F) (V := V)

theorem two_le_card_field {F : Type u} [Field F] [Finite F] :
    2 ≤ Nat.card F :=
  _root_.LinearAutomorphismCardinality.two_le_card_field (F := F)

theorem card_linearMap_eq_pow_finrank_sq
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V] :
    Nat.card (V →ₗ[F] V) =
      (Nat.card F) ^ (Module.finrank F V * Module.finrank F V) :=
  _root_.LinearAutomorphismCardinality.card_linearMap_eq_pow_finrank_sq
    (F := F) (V := V)

theorem card_linearEquiv_le_pow_finrank_sq
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V] :
    Nat.card (V ≃ₗ[F] V) ≤
      (Nat.card F) ^ (Module.finrank F V * Module.finrank F V) :=
  _root_.LinearAutomorphismCardinality.card_linearEquiv_le_pow_finrank_sq
    (F := F) (V := V)

theorem exponent_le_of_pow_le_two_pow (p d m : ℕ)
    (hp : 2 ≤ p) (hupper : p ^ d ≤ 2 ^ m) : d ≤ m :=
  _root_.LinearAutomorphismCardinality.exponent_le_of_pow_le_two_pow
    p d m hp hupper

theorem exists_dyadic_bracket (q : ℕ) (hq : 1 ≤ q) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 ^ (m - 1) ≤ q ∧ q ≤ 2 ^ m :=
  _root_.LinearAutomorphismCardinality.exists_dyadic_bracket q hq

theorem card_linearEquiv_le_two_pow_sq
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V]
    (p d m : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d)
    (hp : 2 ≤ p) (hupper : p ^ d ≤ 2 ^ m) :
    Nat.card (V ≃ₗ[F] V) ≤ 2 ^ (m ^ 2) :=
  _root_.LinearAutomorphismCardinality.card_linearEquiv_le_two_pow_sq
    (F := F) (V := V) p d m hF hd hp hupper

theorem card_subgroup_linearEquiv_le_of_dyadic
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V]
    (p d m : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d)
    (hm : 1 ≤ m) (hlower : 2 ^ (m - 1) ≤ p ^ d)
    (hupper : p ^ d ≤ 2 ^ m) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2 ^ (64 * p ^ d) :=
  _root_.LinearAutomorphismSubgroupBound.card_subgroup_linearEquiv_le_of_dyadic
    (F := F) (V := V) p d m hF hd hm hlower hupper

theorem card_subgroup_linearEquiv_le_of_card_eq
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V]
    (p d : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2 ^ (64 * p ^ d) :=
  _root_.LinearAutomorphismSubgroupBound.card_subgroup_linearEquiv_le_of_card_eq
    (F := F) (V := V) p d hF hd

theorem card_subgroup_linearEquiv_le
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V] :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤
      2 ^ (64 * (Nat.card F) ^ (Module.finrank F V)) :=
  _root_.LinearAutomorphismSubgroupBound.card_subgroup_linearEquiv_le
    (F := F) (V := V)

end OMA.Research.LinearAutomorphismSubgroupBound.Guards
