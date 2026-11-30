import Mathlib

/-!
Two finite counting steps for the labelled orbit-family assembly.

An equivalence relation is recovered from its canonical representative map,
so the number of partitions of an n-point labelled set is at most n^n.
Independent permutations of the fibers of a dependent sum inject into all
permutations of that sum. These statements include empty types.

Status: source candidate, awaiting independent review and Lean compilation.
No orbit-container coverage theorem or catalog target is claimed here.
-/

namespace LabelledPartitionCount

universe u v

theorem exists_quotient_representative {α : Type u} (r : Setoid α)
    (q : Quotient r) : ∃ x : α, Quotient.mk r x = q := by
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x, rfl⟩

noncomputable def representative {α : Type u} (r : Setoid α)
    (q : Quotient r) : α :=
  Classical.choose (exists_quotient_representative r q)

theorem representative_spec {α : Type u} (r : Setoid α) (q : Quotient r) :
    Quotient.mk r (representative r q) = q :=
  Classical.choose_spec (exists_quotient_representative r q)

noncomputable def partitionCode {α : Type u} (r : Setoid α) : α → α :=
  fun x => representative r (Quotient.mk r x)

theorem partitionCode_eq_iff {α : Type u} (r : Setoid α) (x y : α) :
    partitionCode r x = partitionCode r y ↔ r.r x y := by
  constructor
  · intro h
    apply Quotient.exact
    calc
      Quotient.mk r x = Quotient.mk r (partitionCode r x) :=
        (representative_spec r (Quotient.mk r x)).symm
      _ = Quotient.mk r (partitionCode r y) := congrArg (Quotient.mk r) h
      _ = Quotient.mk r y := representative_spec r (Quotient.mk r y)
  · intro h
    have hq : Quotient.mk r x = Quotient.mk r y := Quotient.sound h
    exact congrArg (representative r) hq

theorem partitionCode_injective {α : Type u} :
    Function.Injective (@partitionCode α) := by
  intro r s heq
  apply Setoid.ext
  intro x y
  rw [← partitionCode_eq_iff r x y, ← partitionCode_eq_iff s x y, heq]

theorem finite_setoids (α : Type u) [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (@partitionCode α) partitionCode_injective

theorem card_setoids_le (α : Type u) [Finite α] :
    Nat.card (Setoid α) ≤ (Nat.card α) ^ (Nat.card α) := by
  let _ : Finite (Setoid α) := finite_setoids α
  simpa only [Nat.card_fun] using
    (Nat.card_le_card_of_injective (@partitionCode α) partitionCode_injective)

/-- The labelled partition bound, also valid at n=0 because 0^0=1. -/
theorem card_partitions_fin_le (n : ℕ) :
    Nat.card (Setoid (Fin n)) ≤ n ^ n := by
  simpa only [Nat.card_fin] using card_setoids_le (Fin n)

/-- Independently permuting each fiber gives a permutation of the whole sum. -/
def fiberPermutation {ι : Type u} {β : ι → Type v}
    (p : ∀ i : ι, Equiv.Perm (β i)) : Equiv.Perm (Sigma β) where
  toFun x := ⟨x.1, p x.1 x.2⟩
  invFun x := ⟨x.1, (p x.1).symm x.2⟩
  left_inv := by
    rintro ⟨i, x⟩
    simp
  right_inv := by
    rintro ⟨i, x⟩
    simp

theorem fiberPermutation_injective {ι : Type u} {β : ι → Type v} :
    Function.Injective (@fiberPermutation ι β) := by
  intro p q heq
  funext i
  apply Equiv.ext
  intro x
  have h := congrArg (fun e : Equiv.Perm (Sigma β) => e ⟨i, x⟩) heq
  change (Sigma.mk i (p i x) : Sigma β) = Sigma.mk i (q i x) at h
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, eq_self_iff_true, true_and] using h

theorem card_fiber_permutations_le (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] :
    Nat.card (∀ i, Equiv.Perm (β i)) ≤ Nat.card (Equiv.Perm (Sigma β)) :=
  Nat.card_le_card_of_injective (@fiberPermutation ι β) fiberPermutation_injective

/-- This gives the product-of-block-factorials bound without introducing
additional labels or a choice of an ordering of the blocks. -/
theorem card_fiber_permutations_le_factorial (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] :
    Nat.card (∀ i, Equiv.Perm (β i)) ≤ Nat.factorial (Nat.card (Sigma β)) := by
  classical
  let _ : Fintype (Sigma β) := Fintype.ofFinite (Sigma β)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_perm] using
    card_fiber_permutations_le ι β

end LabelledPartitionCount
