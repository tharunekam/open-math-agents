/-!
Explicit expected types for the twelve public counting theorems.
This fragment is appended to the exact independently reviewed source.
It has not been compiled in this session and makes no target-level claim.
-/

namespace OMA.Research.BoundedOrbitCounting.Guards

section Reconstruction

variable {G B I : Type*} [Group G] [Group B]

theorem eq_inf_ker_sup_of_lifts
    (π : G →* B) (K L : Subgroup G) (hLK : L ≤ K)
    (hlift : ∀ g ∈ K, ∃ l ∈ L, π l = π g) :
    K = (K ⊓ π.ker) ⊔ L :=
  _root_.BoundedOrbitCounting.eq_inf_ker_sup_of_lifts π K L hLK hlift

theorem eq_inf_ker_sup_of_map_eq
    (π : G →* B) (K L : Subgroup G) (hLK : L ≤ K)
    (hmap : L.map π = K.map π) :
    K = (K ⊓ π.ker) ⊔ L :=
  _root_.BoundedOrbitCounting.eq_inf_ker_sup_of_map_eq π K L hLK hmap

theorem eq_inf_ker_sup_closure_of_projected_generators
    (π : G →* B) (K : Subgroup G) (x : I → G)
    (hx : ∀ i, x i ∈ K)
    (hgen : Subgroup.closure (Set.range (fun i => π (x i))) = K.map π) :
    K = (K ⊓ π.ker) ⊔ Subgroup.closure (Set.range x) :=
  _root_.BoundedOrbitCounting.eq_inf_ker_sup_closure_of_projected_generators
    π K x hx hgen

theorem exists_lifted_generators
    (π : G →* B) (K : Subgroup G) (y : I → B)
    (hy : Subgroup.closure (Set.range y) = K.map π) :
    ∃ x : I → G, (∀ i, x i ∈ K) ∧ (∀ i, π (x i) = y i) ∧
      K = (K ⊓ π.ker) ⊔ Subgroup.closure (Set.range x) :=
  _root_.BoundedOrbitCounting.exists_lifted_generators π K y hy

theorem exists_pad_generating_tuple {j k : ℕ} (hjk : j ≤ k) (x : Fin j → G) :
    ∃ y : Fin k → G,
      Subgroup.closure (Set.range y) = Subgroup.closure (Set.range x) :=
  _root_.BoundedOrbitCounting.exists_pad_generating_tuple hjk x

end Reconstruction

section FiniteCounting

variable {G B T : Type*} [Group G] [Group B] [Finite G]

theorem card_family_le_seed_mul_pow [Finite T]
    (P : Subgroup G → Prop) (seed : T → Subgroup G) (k : ℕ)
    (hrep : ∀ K : {K : Subgroup G // P K},
      ∃ t : T, ∃ x : Fin k → G,
        seed t ⊔ Subgroup.closure (Set.range x) = K.1) :
    Nat.card {K : Subgroup G // P K} ≤ Nat.card T * (Nat.card G) ^ k :=
  _root_.BoundedOrbitCounting.card_family_le_seed_mul_pow P seed k hrep

theorem card_family_le_kernel_mul_pow
    (π : G →* B) (P Q : Subgroup G → Prop) (k : ℕ)
    (hker : ∀ K, P K → Q (K ⊓ π.ker))
    (hgen : ∀ K, P K → ∃ y : Fin k → B,
      Subgroup.closure (Set.range y) = K.map π) :
    Nat.card {K : Subgroup G // P K} ≤
      Nat.card {H : Subgroup G // Q H} * (Nat.card G) ^ k :=
  _root_.BoundedOrbitCounting.card_family_le_kernel_mul_pow π P Q k hker hgen

end FiniteCounting

section Product

variable {A B : Type*} [Group A] [Group B]

theorem inf_secondKer_eq_firstKernel_map (K : Subgroup (A × B)) :
    K ⊓ (_root_.BoundedOrbitCounting.secondHom A B).ker =
      (_root_.BoundedOrbitCounting.firstKernel K).map
        (_root_.BoundedOrbitCounting.firstHom A B) :=
  _root_.BoundedOrbitCounting.inf_secondKer_eq_firstKernel_map K

theorem exists_product_kernel_lift_tuple
    {k : ℕ} (K : Subgroup (A × B)) (y : Fin k → B)
    (hy : Subgroup.closure (Set.range y) =
      K.map (_root_.BoundedOrbitCounting.secondHom A B)) :
    ∃ x : Fin k → A × B, (∀ i, x i ∈ K) ∧ (∀ i, (x i).2 = y i) ∧
      (_root_.BoundedOrbitCounting.firstKernel K).map
          (_root_.BoundedOrbitCounting.firstHom A B) ⊔
        Subgroup.closure (Set.range x) = K :=
  _root_.BoundedOrbitCounting.exists_product_kernel_lift_tuple K y hy

theorem card_product_subgroup_family [Finite A] [Finite B]
    (P : Subgroup (A × B) → Prop) (Q : Subgroup A → Prop) (k : ℕ)
    (hker : ∀ K, P K → Q (_root_.BoundedOrbitCounting.firstKernel K))
    (hgen : ∀ K, P K → ∃ y : Fin k → B,
      Subgroup.closure (Set.range y) =
        K.map (_root_.BoundedOrbitCounting.secondHom A B)) :
    Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card {H : Subgroup A // Q H} * (Nat.card A * Nat.card B) ^ k :=
  _root_.BoundedOrbitCounting.card_product_subgroup_family P Q k hker hgen

theorem card_product_subgroup_family_all_kernels [Finite A] [Finite B]
    (P : Subgroup (A × B) → Prop) (k : ℕ)
    (hgen : ∀ K, P K → ∃ y : Fin k → B,
      Subgroup.closure (Set.range y) =
        K.map (_root_.BoundedOrbitCounting.secondHom A B)) :
    Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card (Subgroup A) * (Nat.card A * Nat.card B) ^ k :=
  _root_.BoundedOrbitCounting.card_product_subgroup_family_all_kernels P k hgen

theorem card_product_subgroup_family_of_short_generators [Finite A] [Finite B]
    (P : Subgroup (A × B) → Prop) (Q : Subgroup A → Prop) (k : ℕ)
    (hker : ∀ K, P K → Q (_root_.BoundedOrbitCounting.firstKernel K))
    (hgen : ∀ K, P K → ∃ j : ℕ, j ≤ k ∧ ∃ y : Fin j → B,
      Subgroup.closure (Set.range y) =
        K.map (_root_.BoundedOrbitCounting.secondHom A B)) :
    Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card {H : Subgroup A // Q H} * (Nat.card A * Nat.card B) ^ k :=
  _root_.BoundedOrbitCounting.card_product_subgroup_family_of_short_generators
    P Q k hker hgen

end Product

end OMA.Research.BoundedOrbitCounting.Guards
