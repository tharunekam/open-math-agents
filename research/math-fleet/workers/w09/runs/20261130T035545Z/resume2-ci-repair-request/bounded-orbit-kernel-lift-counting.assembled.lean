import Mathlib

/-!
Candidate elementary counting helpers for the bounded-orbit transfer.

Status: written and manually reviewed, but NOT checked by a Lean kernel in
this session.  This file is not a proof of the target H2 and makes no claim
about either of its two remaining structural inputs.  It has no `sorry`,
new axiom, target declaration, or external theorem assumption.

The proofs deliberately use tuples and explicit image witnesses.  In
particular they do not use a generator-rank API, `Subgroup.map_closure`,
Goursat theory, normalizers, or quotient-group classification.
-/

namespace BoundedOrbitCounting

section Reconstruction

variable {G B I : Type*} [Group G] [Group B]

/-- A subgroup is recovered from its kernel intersection and a sub-subgroup
whose image covers its image.  Neither group needs to be finite. -/
theorem eq_inf_ker_sup_of_lifts
    (π : G →* B) (K L : Subgroup G) (hLK : L ≤ K)
    (hlift : ∀ g ∈ K, ∃ l ∈ L, π l = π g) :
    K = (K ⊓ π.ker) ⊔ L := by
  apply le_antisymm
  · intro g hg
    obtain ⟨l, hl, hπ⟩ := hlift g hg
    have hker : g * l⁻¹ ∈ K ⊓ π.ker := by
      refine ⟨K.mul_mem hg (K.inv_mem (hLK hl)), ?_⟩
      change π (g * l⁻¹) = 1
      rw [map_mul, map_inv, hπ, mul_inv_cancel]
    have hproduct : (g * l⁻¹) * l ∈ (K ⊓ π.ker) ⊔ L :=
      ((K ⊓ π.ker) ⊔ L).mul_mem (Subgroup.mem_sup_left hker) (Subgroup.mem_sup_right hl)
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hproduct
  · exact sup_le inf_le_left hLK

/-- A convenient image-equality version of the preceding elementary lemma. -/
theorem eq_inf_ker_sup_of_map_eq
    (π : G →* B) (K L : Subgroup G) (hLK : L ≤ K)
    (hmap : L.map π = K.map π) :
    K = (K ⊓ π.ker) ⊔ L := by
  apply eq_inf_ker_sup_of_lifts π K L hLK
  intro g hg
  have himage : π g ∈ K.map π := ⟨g, hg, rfl⟩
  rw [← hmap] at himage
  exact himage

/-- A tuple in `K` whose projected values generate `K.map π` reconstructs `K`.
The index type is arbitrary; finiteness enters only in the later count. -/
theorem eq_inf_ker_sup_closure_of_projected_generators
    (π : G →* B) (K : Subgroup G) (x : I → G)
    (hx : ∀ i, x i ∈ K)
    (hgen : Subgroup.closure (Set.range (fun i => π (x i))) = K.map π) :
    K = (K ⊓ π.ker) ⊔ Subgroup.closure (Set.range x) := by
  have hLK : Subgroup.closure (Set.range x) ≤ K := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact hx i
  have himage : K.map π ≤ (Subgroup.closure (Set.range x)).map π := by
    rw [← hgen]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨x i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
  apply eq_inf_ker_sup_of_lifts π K _ hLK
  intro g hg
  exact himage (show π g ∈ K.map π from ⟨g, hg, rfl⟩)

/-- Lift an indexed generating family of the actual image of `K`.
No preselected lifts, nonempty index type, or finite-generation instance
is needed.  In particular this includes the empty tuple. -/
theorem exists_lifted_generators
    (π : G →* B) (K : Subgroup G) (y : I → B)
    (hy : Subgroup.closure (Set.range y) = K.map π) :
    ∃ x : I → G, (∀ i, x i ∈ K) ∧ (∀ i, π (x i) = y i) ∧
      K = (K ⊓ π.ker) ⊔ Subgroup.closure (Set.range x) := by
  classical
  have hlift : ∀ i, ∃ g ∈ K, π g = y i := by
    intro i
    have hi : y i ∈ Subgroup.closure (Set.range y) :=
      Subgroup.subset_closure ⟨i, rfl⟩
    rw [hy] at hi
    exact hi
  choose x hx hxy using hlift
  refine ⟨x, hx, hxy, ?_⟩
  apply eq_inf_ker_sup_closure_of_projected_generators π K x hx
  have hxyfun : (fun i => π (x i)) = y := funext hxy
  rw [hxyfun, hy]

/-- Identity padding turns a tuple of length at most `k` into one of
length exactly `k`, without changing the subgroup it generates. -/
theorem exists_pad_generating_tuple {j k : ℕ} (hjk : j ≤ k) (x : Fin j → G) :
    ∃ y : Fin k → G,
      Subgroup.closure (Set.range y) = Subgroup.closure (Set.range x) := by
  classical
  let y : Fin k → G := fun i => if hi : i.1 < j then x ⟨i.1, hi⟩ else 1
  refine ⟨y, le_antisymm ?_ ?_⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    dsimp only [y]
    split_ifs with hi
    · exact Subgroup.subset_closure ⟨⟨i.1, hi⟩, rfl⟩
    · exact (Subgroup.closure (Set.range x)).one_mem
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 hjk⟩, ?_⟩
    dsimp only [y]
    rw [dif_pos i.2]

end Reconstruction

section FiniteCounting

variable {G B T : Type*} [Group G] [Group B] [Finite G]

/-- A family of subgroups described by a seed and a tuple has at most as
many members as parameter pairs.  The family need not contain every
subgroup produced by a parameter pair. -/
theorem card_family_le_seed_mul_pow [Finite T]
    (P : Subgroup G → Prop) (seed : T → Subgroup G) (k : ℕ)
    (hrep : ∀ K : {K : Subgroup G // P K},
      ∃ t : T, ∃ x : Fin k → G,
        seed t ⊔ Subgroup.closure (Set.range x) = K.1) :
    Nat.card {K : Subgroup G // P K} ≤ Nat.card T * (Nat.card G) ^ k := by
  classical
  choose t x hrep' using hrep
  let code : {K : Subgroup G // P K} → T × (Fin k → G) :=
    fun K => (t K, x K)
  let decode : T × (Fin k → G) → Subgroup G :=
    fun p => seed p.1 ⊔ Subgroup.closure (Set.range p.2)
  have hcode : Function.Injective code := by
    intro K L heq
    apply Subtype.ext
    calc
      K.1 = decode (code K) := (hrep' K).symm
      _ = decode (code L) := congrArg decode heq
      _ = L.1 := hrep' L
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using
    (Nat.card_le_card_of_injective code hcode)

/-- The general finite kernel-plus-lifts count.  `Q` describes admissible
kernel intersections inside `G`.  Only the actual images of members of
the family are assumed to have a generating tuple of length `k`. -/
theorem card_family_le_kernel_mul_pow
    (π : G →* B) (P Q : Subgroup G → Prop) (k : ℕ)
    (hker : ∀ K, P K → Q (K ⊓ π.ker))
    (hgen : ∀ K, P K → ∃ y : Fin k → B,
      Subgroup.closure (Set.range y) = K.map π) :
    Nat.card {K : Subgroup G // P K} ≤
      Nat.card {H : Subgroup G // Q H} * (Nat.card G) ^ k := by
  apply card_family_le_seed_mul_pow P
    (fun H : {H : Subgroup G // Q H} => H.1) k
  intro K
  obtain ⟨y, hy⟩ := hgen K.1 K.2
  obtain ⟨x, _hx, _hxy, hrec⟩ := exists_lifted_generators π K.1 y hy
  exact ⟨⟨K.1 ⊓ π.ker, hker K.1 K.2⟩, x, hrec.symm⟩

end FiniteCounting

section Product

variable (A B : Type*) [Group A] [Group B]

/-- Local definitions avoid depending on product-homomorphism naming. -/
def firstHom : A →* A × B where
  toFun a := (a, 1)
  map_one' := rfl
  map_mul' a b := by
    apply Prod.ext
    · rfl
    · exact (one_mul (1 : B)).symm

def secondHom : A × B →* B where
  toFun p := p.2
  map_one' := rfl
  map_mul' _ _ := rfl

variable {A B}

/-- The subgroup of the first factor represented by elements `(a,1)` in `K`. -/
def firstKernel (K : Subgroup (A × B)) : Subgroup A :=
  K.comap (firstHom A B)

theorem inf_secondKer_eq_firstKernel_map (K : Subgroup (A × B)) :
    K ⊓ (secondHom A B).ker = (firstKernel K).map (firstHom A B) := by
  ext p
  constructor
  · rintro ⟨hp, hpker⟩
    change p.2 = 1 at hpker
    have hp_eq : firstHom A B p.1 = p := Prod.ext rfl hpker.symm
    refine ⟨p.1, ?_, hp_eq⟩
    change firstHom A B p.1 ∈ K
    rw [hp_eq]
    exact hp
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩

/-- Product-specialized reconstruction in terms of a subgroup of `A`.
This is the code used by the bounded-orbit counting bridge. -/
theorem exists_product_kernel_lift_tuple
    {k : ℕ} (K : Subgroup (A × B)) (y : Fin k → B)
    (hy : Subgroup.closure (Set.range y) = K.map (secondHom A B)) :
    ∃ x : Fin k → A × B, (∀ i, x i ∈ K) ∧ (∀ i, (x i).2 = y i) ∧
      (firstKernel K).map (firstHom A B) ⊔
        Subgroup.closure (Set.range x) = K := by
  obtain ⟨x, hx, hxy, hrec⟩ := exists_lifted_generators (secondHom A B) K y hy
  refine ⟨x, hx, hxy, ?_⟩
  rw [inf_secondKer_eq_firstKernel_map] at hrec
  exact hrec.symm

/-- If the first-factor kernels belong to `Q` and every actual second
projection has a length-`k` generating tuple, this bounds the whole family.
There is no hypothesis that arbitrary subgroups of `B` are `k`-generated. -/
theorem card_product_subgroup_family [Finite A] [Finite B]
    (P : Subgroup (A × B) → Prop) (Q : Subgroup A → Prop) (k : ℕ)
    (hker : ∀ K, P K → Q (firstKernel K))
    (hgen : ∀ K, P K → ∃ y : Fin k → B,
      Subgroup.closure (Set.range y) = K.map (secondHom A B)) :
    Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card {H : Subgroup A // Q H} * (Nat.card A * Nat.card B) ^ k := by
  have hcount : Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card {H : Subgroup A // Q H} * (Nat.card (A × B)) ^ k := by
    apply card_family_le_seed_mul_pow P
      (fun H : {H : Subgroup A // Q H} => H.1.map (firstHom A B)) k
    intro K
    obtain ⟨y, hy⟩ := hgen K.1 K.2
    obtain ⟨x, _hx, _hxy, hrec⟩ := exists_product_kernel_lift_tuple K.1 y hy
    exact ⟨⟨firstKernel K.1, hker K.1 K.2⟩, x, hrec⟩
  simpa only [Nat.card_prod] using hcount

/-- The form directly used when every subgroup of the small-block
container is an admissible kernel. -/
theorem card_product_subgroup_family_all_kernels [Finite A] [Finite B]
    (P : Subgroup (A × B) → Prop) (k : ℕ)
    (hgen : ∀ K, P K → ∃ y : Fin k → B,
      Subgroup.closure (Set.range y) = K.map (secondHom A B)) :
    Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card (Subgroup A) * (Nat.card A * Nat.card B) ^ k := by
  have hcount : Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card (Subgroup A) * (Nat.card (A × B)) ^ k := by
    apply card_family_le_seed_mul_pow P
      (fun H : Subgroup A => H.map (firstHom A B)) k
    intro K
    obtain ⟨y, hy⟩ := hgen K.1 K.2
    obtain ⟨x, _hx, _hxy, hrec⟩ := exists_product_kernel_lift_tuple K.1 y hy
    exact ⟨firstKernel K.1, x, hrec⟩
  simpa only [Nat.card_prod] using hcount

/-- The same bound with an explicitly shorter generating tuple in the
hypothesis.  This is an API-free meaning of "generated by at most `k`
elements", suitable as the finite-generation input to the transfer. -/
theorem card_product_subgroup_family_of_short_generators [Finite A] [Finite B]
    (P : Subgroup (A × B) → Prop) (Q : Subgroup A → Prop) (k : ℕ)
    (hker : ∀ K, P K → Q (firstKernel K))
    (hgen : ∀ K, P K → ∃ j : ℕ, j ≤ k ∧ ∃ y : Fin j → B,
      Subgroup.closure (Set.range y) = K.map (secondHom A B)) :
    Nat.card {K : Subgroup (A × B) // P K} ≤
      Nat.card {H : Subgroup A // Q H} * (Nat.card A * Nat.card B) ^ k := by
  apply card_product_subgroup_family P Q k hker
  intro K hK
  obtain ⟨j, hj, y, hy⟩ := hgen K hK
  obtain ⟨z, hz⟩ := exists_pad_generating_tuple hj y
  exact ⟨z, hz.trans hy⟩

end Product

end BoundedOrbitCounting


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


#print axioms _root_.BoundedOrbitCounting.eq_inf_ker_sup_of_lifts
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.eq_inf_ker_sup_of_lifts
#print axioms _root_.BoundedOrbitCounting.eq_inf_ker_sup_of_map_eq
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.eq_inf_ker_sup_of_map_eq
#print axioms _root_.BoundedOrbitCounting.eq_inf_ker_sup_closure_of_projected_generators
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.eq_inf_ker_sup_closure_of_projected_generators
#print axioms _root_.BoundedOrbitCounting.exists_lifted_generators
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.exists_lifted_generators
#print axioms _root_.BoundedOrbitCounting.exists_pad_generating_tuple
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.exists_pad_generating_tuple
#print axioms _root_.BoundedOrbitCounting.card_family_le_seed_mul_pow
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.card_family_le_seed_mul_pow
#print axioms _root_.BoundedOrbitCounting.card_family_le_kernel_mul_pow
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.card_family_le_kernel_mul_pow
#print axioms _root_.BoundedOrbitCounting.inf_secondKer_eq_firstKernel_map
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.inf_secondKer_eq_firstKernel_map
#print axioms _root_.BoundedOrbitCounting.exists_product_kernel_lift_tuple
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.exists_product_kernel_lift_tuple
#print axioms _root_.BoundedOrbitCounting.card_product_subgroup_family
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.card_product_subgroup_family
#print axioms _root_.BoundedOrbitCounting.card_product_subgroup_family_all_kernels
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.card_product_subgroup_family_all_kernels
#print axioms _root_.BoundedOrbitCounting.card_product_subgroup_family_of_short_generators
#print axioms _root_.OMA.Research.BoundedOrbitCounting.Guards.card_product_subgroup_family_of_short_generators
