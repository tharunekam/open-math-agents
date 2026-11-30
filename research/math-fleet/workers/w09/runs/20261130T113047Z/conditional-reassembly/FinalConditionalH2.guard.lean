/- Explicit expected types for the six elementary affine-order estimates. -/

namespace OMA.Research.ContainerOrderArithmetic.Guards

open scoped BigOperators

theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n :=
  _root_.ContainerOrderArithmetic.succ_le_two_pow n

theorem le_two_pow_pred (p : ℕ) (hp : 1 ≤ p) : p ≤ 2 ^ (p - 1) :=
  _root_.ContainerOrderArithmetic.le_two_pow_pred p hp

theorem geometric_identity (p d : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ j ∈ Finset.range d, p ^ j) + 1 = p ^ d :=
  _root_.ContainerOrderArithmetic.geometric_identity p d hp

theorem quadratic_le_two_geometric (p d : ℕ) (hp : 2 ≤ p) :
    d * (d + 1) ≤ 2 * (∑ j ∈ Finset.range d, p ^ j) :=
  _root_.ContainerOrderArithmetic.quadratic_le_two_geometric p d hp

theorem affine_exponent_le (p d : ℕ) (hp : 2 ≤ p) :
    (p - 1) * (d * (d + 1)) ≤ 2 * (p ^ d - 1) :=
  _root_.ContainerOrderArithmetic.affine_exponent_le p d hp

theorem affine_parameter_bound (p d : ℕ) (hp : 2 ≤ p) :
    (p ^ d) ^ (d + 1) ≤ 4 ^ (p ^ d - 1) :=
  _root_.ContainerOrderArithmetic.affine_parameter_bound p d hp

end OMA.Research.ContainerOrderArithmetic.Guards

/- Full-type guards for the twelve actual order theorems and the final conditional reduction. -/

namespace OMA.Research.ContainerOrder.Guards

open scoped BigOperators

universe u v

theorem card_map_le {G : Type u} {K : Type v} [Group G] [Group K] [Finite G]
    (H : Subgroup G) (f : G →* K) : Nat.card (H.map f) ≤ Nat.card H :=
  _root_.ContainerOrder.card_map_le H f

theorem card_affineSubgroup_le_parameters {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Nat.card (_root_.AffineContainer.affineSubgroup H) ≤
      Nat.card V * Nat.card (V ≃ₗ[ZMod p] V) :=
  _root_.ContainerOrder.card_affineSubgroup_le_parameters (p := p) (V := V) H

theorem card_affineSubgroup_le_four_pow_pred {p : ℕ} [Fact p.Prime]
    {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [FiniteDimensional (ZMod p) V] (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Nat.card (_root_.AffineContainer.affineSubgroup H) ≤ 4 ^ (Nat.card V - 1) :=
  _root_.ContainerOrder.card_affineSubgroup_le_four_pow_pred (p := p) (V := V) H

theorem canonical_container_order (n : ℕ) (i : _root_.CanonicalAffineFamily.Index n) :
    Nat.card (_root_.CanonicalAffineFamily.container n i) ≤ 4 ^ (n - 1) :=
  _root_.ContainerOrder.canonical_container_order n i

theorem card_wreath_le {α : Type u} {β : Type v} [Finite α] [Finite β]
    (P : Subgroup (Equiv.Perm α)) (Q : Subgroup (Equiv.Perm β)) :
    Nat.card (_root_.ConcreteWreathAction.wreath P Q) ≤
      (Nat.card P) ^ (Nat.card β) * Nat.card Q :=
  _root_.ContainerOrder.card_wreath_le P Q

theorem iterated_order (l : List ℕ) :
    (∀ q ∈ l, 2 ≤ q) → ∀ c : _root_.IteratedAffineContainers.Choices l,
      Nat.card (_root_.IteratedAffineContainers.iterated l c) ≤ 4 ^ (l.prod - 1) :=
  _root_.ContainerOrder.iterated_order l

theorem transitive_container_order (n : ℕ) (i : _root_.IteratedAffineContainers.Index n) :
    Nat.card (_root_.IteratedAffineContainers.container n i) ≤ 4 ^ (n - 1) :=
  _root_.ContainerOrder.transitive_container_order n i

theorem labelled_local_order {n : ℕ} (i : _root_.LabelledOrbitContainers.LabelledIndex n)
    (q : Quotient i.1) :
    Nat.card (_root_.LabelledOrbitContainers.localContainer i q) ≤
      4 ^ Nat.card (_root_.LabelledOrbitFamilyCount.Fiber i.1 q) :=
  _root_.ContainerOrder.labelled_local_order i q

theorem product_le_pow_sum {ι : Type*} (s : Finset ι) (a m : ι → ℕ) (b : ℕ)
    (h : ∀ i : ι, a i ≤ b ^ m i) :
    (∏ i ∈ s, a i) ≤ b ^ (∑ i ∈ s, m i) :=
  _root_.ContainerOrder.product_le_pow_sum s a m b h

theorem labelled_container_order (n : ℕ) (i : _root_.LabelledOrbitContainers.LabelledIndex n) :
    Nat.card (_root_.LabelledOrbitContainers.container n i) ≤ 4 ^ n :=
  _root_.ContainerOrder.labelled_container_order n i

theorem soluble_perm_order_nat (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    [Group.IsSolvable D] : Nat.card D ≤ 4 ^ n :=
  _root_.ContainerOrder.soluble_perm_order_nat n D

theorem soluble_perm_order_bound (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : Group.IsSolvable D) :
    (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ)) :=
  _root_.ContainerOrder.soluble_perm_order_bound n D hD

end OMA.Research.ContainerOrder.Guards

namespace OMA.Research.BoundedOrbitStructuralTransfer.Guards

/-- The hypothesis and conclusion are written literally, including the ordinary
large-orbit generating-tuple requirement. The guard adds no order premise. -/
theorem target_H2_of_large
    (hlarge : ∃ C : ℕ,
      ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
        (∀ x : Fin n, C ≤ Nat.card (MulAction.orbit D x)) →
        ∃ j : ℕ, 32 * j ≤ n ∧ ∃ y : Fin j → Equiv.Perm (Fin n),
          Subgroup.closure (Set.range y) = D) :
    ∃ (C : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ g : ℕ → ℝ, Monotone g →
      (∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))), Group.IsSolvable D →
        (∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) →
        (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n)) →
      ∀ n : ℕ, (Nat.card {A : Subgroup (Equiv.Perm (Fin n)) // Group.IsSolvable A} : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + g n + K * n * Real.sqrt n) :=
  _root_.BoundedOrbitStructuralTransfer.target_H2_of_large hlarge

end OMA.Research.BoundedOrbitStructuralTransfer.Guards
