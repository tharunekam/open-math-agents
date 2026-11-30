/-!
Explicit selected theorem types for LabelledPartitionCount.
All source-defined types and source theorem references are root-qualified.
This fragment has not been compiled; immutable guard binding is pending.
-/

namespace OMA.Research.Structural.LabelledPartitionCount.Guards

universe u v w

theorem exists_quotient_representative {α : Type u} (r : Setoid α)
    (q : Quotient r) : ∃ x : α, Quotient.mk r x = q :=
  _root_.LabelledPartitionCount.exists_quotient_representative (α := α) r q

theorem representative_spec {α : Type u} (r : Setoid α) (q : Quotient r) :
    Quotient.mk r (_root_.LabelledPartitionCount.representative r q) = q :=
  _root_.LabelledPartitionCount.representative_spec (α := α) r q

theorem partitionCode_eq_iff {α : Type u} (r : Setoid α) (x y : α) :
    _root_.LabelledPartitionCount.partitionCode r x = _root_.LabelledPartitionCount.partitionCode r y ↔ r.r x y :=
  _root_.LabelledPartitionCount.partitionCode_eq_iff (α := α) r x y

theorem partitionCode_injective {α : Type u} :
    Function.Injective (@_root_.LabelledPartitionCount.partitionCode α) :=
  _root_.LabelledPartitionCount.partitionCode_injective (α := α)

theorem finite_setoids (α : Type u) [Finite α] : Finite (Setoid α) :=
  _root_.LabelledPartitionCount.finite_setoids α

theorem card_setoids_le (α : Type u) [Finite α] :
    Nat.card (Setoid α) ≤ (Nat.card α) ^ (Nat.card α) :=
  _root_.LabelledPartitionCount.card_setoids_le α

theorem card_partitions_fin_le (n : ℕ) :
    Nat.card (Setoid (Fin n)) ≤ n ^ n :=
  _root_.LabelledPartitionCount.card_partitions_fin_le n

theorem fiberPermutation_injective {ι : Type u} {β : ι → Type v} :
    Function.Injective (@_root_.LabelledPartitionCount.fiberPermutation ι β) :=
  _root_.LabelledPartitionCount.fiberPermutation_injective (ι := ι) (β := β)

theorem card_fiber_permutations_le (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] :
    Nat.card (∀ i, Equiv.Perm (β i)) ≤ Nat.card (Equiv.Perm (Sigma β)) :=
  _root_.LabelledPartitionCount.card_fiber_permutations_le ι β

theorem card_fiber_permutations_le_factorial (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] :
    Nat.card (∀ i, Equiv.Perm (β i)) ≤ Nat.factorial (Nat.card (Sigma β)) :=
  _root_.LabelledPartitionCount.card_fiber_permutations_le_factorial ι β

end OMA.Research.Structural.LabelledPartitionCount.Guards
