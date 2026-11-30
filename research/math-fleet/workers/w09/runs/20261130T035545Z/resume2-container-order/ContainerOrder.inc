/-!
Order estimates for the actual affine, wreath, and labelled orbit containers.
The final soluble permutation-order estimate is derived from their proved
coverage, without a separate soluble linear-group or Dixon order assumption.
Candidate source only; no compiler or kernel result is asserted.
-/

namespace ContainerOrder

open scoped Classical BigOperators
open TranslationNormalizerAffine

universe u v

theorem card_map_le {G : Type u} {K : Type v} [Group G] [Group K] [Finite G]
    (H : Subgroup G) (f : G →* K) : Nat.card (H.map f) ≤ Nat.card H := by
  letI : Finite (H.map f) := Finite.of_surjective
    (CanonicalAffineFamily.mapOnto H f) (CanonicalAffineFamily.mapOnto_surjective H f)
  exact Nat.card_le_card_of_surjective
    (CanonicalAffineFamily.mapOnto H f) (CanonicalAffineFamily.mapOnto_surjective H f)

section Affine

variable {p : ℕ} [Fact p.Prime]
variable {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

/-- An affine element is determined by its translation vector and linear part.
The bound counts all linear automorphisms and needs no solubility hypothesis. -/
theorem card_affineSubgroup_le_parameters (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Nat.card (AffineContainer.affineSubgroup H) ≤
      Nat.card V * Nat.card (V ≃ₗ[ZMod p] V) := by
  letI : Finite (V ≃ₗ[ZMod p] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hnormal : Nat.card (normalizers (V := V)) ≤
      Nat.card (V × (V ≃ₗ[ZMod p] V)) :=
    Nat.card_le_card_of_injective
      (fun g : normalizers (V := V) => (g.1 0, linearPartHom (p := p) g))
      (affine_parameters_injective (p := p) (V := V))
  calc
    Nat.card (AffineContainer.affineSubgroup H) ≤ Nat.card (AffineContainer.linearPreimage H) :=
      Nat.card_le_card_of_surjective (AffineContainer.toAffine H)
        (AffineContainer.toAffine_surjective H)
    _ ≤ Nat.card (normalizers (V := V)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ Nat.card V * Nat.card (V ≃ₗ[ZMod p] V) := by
      simpa only [Nat.card_prod] using hnormal

theorem card_affineSubgroup_le_four_pow_pred [FiniteDimensional (ZMod p) V]
    (H : Subgroup (V ≃ₗ[ZMod p] V)) :
    Nat.card (AffineContainer.affineSubgroup H) ≤ 4 ^ (Nat.card V - 1) := by
  letI : Fintype V := Fintype.ofFinite _
  let d : ℕ := Module.finrank (ZMod p) V
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcard : Nat.card V = p ^ d := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card, d] using
      (Module.card_eq_pow_finrank (K := ZMod p) (V := V))
  have hlinear : Nat.card (V ≃ₗ[ZMod p] V) ≤ p ^ (d * d) := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card, d] using
      (LinearAutomorphismCardinality.card_linearEquiv_le_pow_finrank_sq
        (F := ZMod p) (V := V))
  calc
    Nat.card (AffineContainer.affineSubgroup H) ≤
        Nat.card V * Nat.card (V ≃ₗ[ZMod p] V) := card_affineSubgroup_le_parameters H
    _ ≤ p ^ d * p ^ (d * d) := Nat.mul_le_mul (le_of_eq hcard) hlinear
    _ = (p ^ d) ^ (d + 1) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      ring
    _ ≤ 4 ^ (p ^ d - 1) := ContainerOrderArithmetic.affine_parameter_bound p d hp
    _ = 4 ^ (Nat.card V - 1) := by rw [hcard]

end Affine

theorem canonical_container_order (n : ℕ) (i : CanonicalAffineFamily.Index n) :
    Nat.card (CanonicalAffineFamily.container n i) ≤ 4 ^ (n - 1) := by
  letI : Fact i.1.1.1.1.Prime := ⟨i.1.1.2.1⟩
  letI : FiniteDimensional (ZMod i.1.1.1.1) (CanonicalAffineFamily.Vector i.1.1) :=
    inferInstance
  have hv : Nat.card (CanonicalAffineFamily.Vector i.1.1) = n :=
    (CanonicalAffineFamily.vector_card i.1.1).trans i.1.2
  calc
    Nat.card (CanonicalAffineFamily.container n i) ≤
        Nat.card (AffineContainer.affineSubgroup i.2.1) :=
      card_map_le (AffineContainer.affineSubgroup i.2.1)
        (inCoordinatesHom (CanonicalAffineFamily.label i.1).symm)
    _ ≤ 4 ^ (Nat.card (CanonicalAffineFamily.Vector i.1.1) - 1) :=
      card_affineSubgroup_le_four_pow_pred i.2.1
    _ = 4 ^ (n - 1) := by rw [hv]

/-- The actual wreath parameter space maps onto the concrete wreath group,
including empty action domains. No abstract wreath-order theorem is needed. -/
theorem card_wreath_le {α : Type u} {β : Type v} [Finite α] [Finite β]
    (P : Subgroup (Equiv.Perm α)) (Q : Subgroup (Equiv.Perm β)) :
    Nat.card (ConcreteWreathAction.wreath P Q) ≤
      (Nat.card P) ^ (Nat.card β) * Nat.card Q := by
  let onto : (β → P) × Q → ConcreteWreathAction.wreath P Q :=
    fun z => ⟨ConcreteWreathAction.action P Q z.1 z.2,
      ConcreteWreathAction.action_mem P Q z.1 z.2⟩
  have honto : Function.Surjective onto := by
    rintro ⟨g, q, f, hg⟩
    exact ⟨(f, q), Subtype.ext hg.symm⟩
  simpa only [Nat.card_prod, Nat.card_fun] using
    (Nat.card_le_card_of_surjective onto honto)

private theorem product_pos (l : List ℕ) :
    (∀ q ∈ l, 2 ≤ q) → 0 < l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
      intro hl
      have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) (hl q (by simp))
      have htail : 0 < l.prod := ih (fun r hr => hl r (by simp [hr]))
      simpa only [List.prod_cons] using Nat.mul_pos hq htail

private theorem wreath_exponent (q s : ℕ) (hq : 1 ≤ q) (hs : 1 ≤ s) :
    (q - 1) * s + (s - 1) = q * s - 1 := by
  have hq' : q - 1 + 1 = q := by omega
  have hs' : s - 1 + 1 = s := by omega
  have hplus : (q - 1) * s + (s - 1) + 1 = q * s := by
    calc
      _ = (q - 1) * s + (s - 1 + 1) := by omega
      _ = (q - 1) * s + s := by rw [hs']
      _ = (q - 1 + 1) * s := by ring
      _ = q * s := by rw [hq']
  omega

theorem iterated_order (l : List ℕ) :
    (∀ q ∈ l, 2 ≤ q) → ∀ c : IteratedAffineContainers.Choices l,
      Nat.card (IteratedAffineContainers.iterated l c) ≤ 4 ^ (l.prod - 1) := by
  induction l with
  | nil =>
      intro _hl c
      let collapse : IteratedAffineContainers.iterated [] c → PUnit := fun _ => PUnit.unit
      have hinj : Function.Injective collapse := by
        intro g h _
        apply Subtype.ext
        apply Equiv.ext
        intro x
        exact Subsingleton.elim _ _
      simpa using (Nat.card_le_card_of_injective collapse hinj)
  | cons q l ih =>
      intro hl c
      have hq : 2 ≤ q := hl q (by simp)
      have htail : ∀ r ∈ l, 2 ≤ r := fun r hr => hl r (by simp [hr])
      have hs : 1 ≤ l.prod := product_pos l htail
      calc
        Nat.card (IteratedAffineContainers.iterated (q :: l) c) ≤
            (Nat.card (CanonicalAffineFamily.container q c.1)) ^
              Nat.card (IteratedAffineContainers.Space l) *
                Nat.card (IteratedAffineContainers.iterated l c.2) :=
          card_wreath_le (CanonicalAffineFamily.container q c.1)
            (IteratedAffineContainers.iterated l c.2)
        _ ≤ (4 ^ (q - 1)) ^ l.prod * 4 ^ (l.prod - 1) := by
          rw [IteratedAffineContainers.space_card]
          exact Nat.mul_le_mul
            (Nat.pow_le_pow_left (canonical_container_order q c.1) l.prod) (ih htail c.2)
        _ = 4 ^ ((q - 1) * l.prod + (l.prod - 1)) := by rw [← pow_mul, ← pow_add]
        _ = 4 ^ ((q :: l).prod - 1) := by
          rw [wreath_exponent q l.prod (by omega) hs, List.prod_cons]

theorem transitive_container_order (n : ℕ) (i : IteratedAffineContainers.Index n) :
    Nat.card (IteratedAffineContainers.container n i) ≤ 4 ^ (n - 1) := by
  calc
    Nat.card (IteratedAffineContainers.container n i) ≤
        Nat.card (IteratedAffineContainers.iterated i.1.1 i.2) :=
      card_map_le (IteratedAffineContainers.iterated i.1.1 i.2)
        (inCoordinatesHom (IteratedAffineContainers.label i.1).symm)
    _ ≤ 4 ^ (i.1.1.prod - 1) := iterated_order i.1.1 i.1.2.1 i.2
    _ = 4 ^ (n - 1) := by rw [i.1.2.2]

theorem labelled_local_order {n : ℕ} (i : LabelledOrbitContainers.LabelledIndex n)
    (q : Quotient i.1) :
    Nat.card (LabelledOrbitContainers.localContainer i q) ≤
      4 ^ Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q) := by
  calc
    Nat.card (LabelledOrbitContainers.localContainer i q) ≤
        Nat.card (IteratedAffineContainers.container
          (Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q)) (i.2.1 q)) :=
      card_map_le (IteratedAffineContainers.container
        (Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q)) (i.2.1 q))
        (inCoordinatesHom (LabelledOrbitContainers.localEquiv i q).symm)
    _ ≤ 4 ^ (Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q) - 1) :=
      transitive_container_order _ _
    _ ≤ 4 ^ Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 4) (Nat.sub_le _ _)

theorem product_le_pow_sum {ι : Type*} (s : Finset ι) (a m : ι → ℕ) (b : ℕ)
    (h : ∀ i : ι, a i ≤ b ^ m i) :
    (∏ i ∈ s, a i) ≤ b ^ (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      calc
        a i * (∏ j ∈ s, a j) ≤ b ^ m i * b ^ (∑ j ∈ s, m j) :=
          Nat.mul_le_mul (h i) ih
        _ = b ^ (m i + ∑ j ∈ s, m j) := by rw [pow_add]

theorem labelled_container_order (n : ℕ) (i : LabelledOrbitContainers.LabelledIndex n) :
    Nat.card (LabelledOrbitContainers.container n i) ≤ 4 ^ n := by
  classical
  letI : Fintype (Quotient i.1) := Fintype.ofFinite _
  letI : ∀ q : Quotient i.1, Fintype (LabelledOrbitContainers.localContainer i q) :=
    fun q => Fintype.ofFinite _
  have hpi : Nat.card (∀ q : Quotient i.1, LabelledOrbitContainers.localContainer i q) =
      ∏ q : Quotient i.1, Nat.card (LabelledOrbitContainers.localContainer i q) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi]
  calc
    Nat.card (LabelledOrbitContainers.container n i) ≤
        Nat.card (OrbitContainerAssembly.productContainer (LabelledOrbitContainers.localContainer i)) :=
      card_map_le (OrbitContainerAssembly.productContainer (LabelledOrbitContainers.localContainer i))
        (inCoordinatesHom (LabelledOrbitFamilyCount.totalEquiv i.1).symm)
    _ ≤ Nat.card (∀ q : Quotient i.1, LabelledOrbitContainers.localContainer i q) :=
      Nat.card_le_card_of_surjective
        (OrbitContainerAssembly.productOnto (LabelledOrbitContainers.localContainer i))
        (OrbitContainerAssembly.productOnto_surjective (LabelledOrbitContainers.localContainer i))
    _ = ∏ q : Quotient i.1, Nat.card (LabelledOrbitContainers.localContainer i q) := hpi
    _ ≤ 4 ^ (∑ q : Quotient i.1, Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q)) :=
      product_le_pow_sum Finset.univ
        (fun q => Nat.card (LabelledOrbitContainers.localContainer i q))
        (fun q => Nat.card (LabelledOrbitFamilyCount.Fiber i.1 q)) 4 (labelled_local_order i)
    _ = 4 ^ n := by rw [LabelledOrbitFamilyCount.sum_fiber_cards i.1]

/-- Every soluble subgroup is covered by an actual container of order at most
4^n. This includes degree zero and uses no separate Dixon theorem. -/
theorem soluble_perm_order_nat (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    [Group.IsSolvable D] : Nat.card D ≤ 4 ^ n := by
  obtain ⟨i, _hpart, hD⟩ := LabelledOrbitContainers.covers_soluble_exact_partition D
  let inclusion : D → LabelledOrbitContainers.container n i := fun g => ⟨g.1, hD g.2⟩
  have hinj : Function.Injective inclusion := by
    intro g h heq
    exact Subtype.ext (congrArg Subtype.val heq)
  exact (Nat.card_le_card_of_injective inclusion hinj).trans (labelled_container_order n i)

/-- The exact Fin-labelled real order estimate consumed by support relabelling. -/
theorem soluble_perm_order_bound (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : Group.IsSolvable D) :
    (Nat.card D : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ)) := by
  letI : Group.IsSolvable D := hD
  have hnat := soluble_perm_order_nat n D
  have hreal : (Nat.card D : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
  calc
    (Nat.card D : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := hreal
    _ = ((2 : ℝ) ^ (2 : ℝ)) ^ n := by norm_num
    _ = (2 : ℝ) ^ (2 * (n : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 : ℝ)) n,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

end ContainerOrder
