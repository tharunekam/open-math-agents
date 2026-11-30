
namespace IteratedAffineContainers

open TranslationNormalizerAffine

/-- Ordered degree chains with all factors at least two; [] has degree one. -/
abbrev Chain (n : ℕ) :=
  {l : List ℕ // (∀ q ∈ l, 2 ≤ q) ∧ l.prod = n}

/-- One actual canonical affine index for every degree in the chain. -/
abbrev Choices (l : List ℕ) :=
  FiniteDependentFamilyCount.Choices CanonicalAffineFamily.Index l

/-- The Cartesian action domain is associated to the right. -/
def Space : List ℕ → Type
  | [] => PUnit
  | q :: l => Fin q × Space l

instance space_finite (l : List ℕ) : Finite (Space l) := by
  induction l with
  | nil =>
      change Finite PUnit
      infer_instance
  | cons q l ih =>
      letI : Finite (Space l) := ih
      change Finite (Fin q × Space l)
      infer_instance

theorem space_card (l : List ℕ) : Nat.card (Space l) = l.prod := by
  induction l with
  | nil => simp [Space]
  | cons q l ih =>
      simp only [Space, Nat.card_prod, Nat.card_fin, ih, List.prod_cons]

/-- A concrete iterated wreath subgroup, not an assumed containing family. -/
noncomputable def iterated : (l : List ℕ) → Choices l → Subgroup (Equiv.Perm (Space l))
  | [], _ => ⊤
  | q :: l, c => ConcreteWreathAction.wreath
      (CanonicalAffineFamily.container q c.1) (iterated l c.2)

theorem iterated_isSolvable (l : List ℕ) :
    ∀ c : Choices l, Group.IsSolvable (iterated l c) := by
  induction l with
  | nil =>
      intro c
      change Group.IsSolvable (⊤ : Subgroup (Equiv.Perm PUnit))
      apply Group.isSolvable_of_comm
      intro a b
      apply Subtype.ext
      apply Equiv.ext
      intro x
      exact Subsingleton.elim _ _
  | cons q l ih =>
      intro c
      letI : Group.IsSolvable (CanonicalAffineFamily.container q c.1) :=
        CanonicalAffineFamily.container_isSolvable q c.1
      letI : Group.IsSolvable (iterated l c.2) := ih c.2
      exact ConcreteWreathAction.wreath_isSolvable
        (CanonicalAffineFamily.container q c.1) (iterated l c.2)

theorem iterated_transitive (l : List ℕ) : ∀ c : Choices l,
    ∀ x y : Space l, ∃ g : iterated l c, (g : Equiv.Perm (Space l)) x = y := by
  induction l with
  | nil =>
      intro c x y
      refine ⟨1, ?_⟩
      exact Subsingleton.elim _ _
  | cons q l ih =>
      intro c
      exact ConcreteWreathAction.wreath_transitive
        (CanonicalAffineFamily.container q c.1) (iterated l c.2)
        (CanonicalAffineFamily.container_transitive q c.1) (ih c.2)

/-- Embed degree chains into the already counted bounded positive lists. -/
def chainToPositive (n : ℕ) (l : Chain n) :
    {l : List ℕ // (∀ q ∈ l, 0 < q) ∧ l.sum ≤ n} :=
  ⟨l.1, by
    constructor
    · intro q hq
      have htwo : 2 ≤ q := l.2.1 q hq
      omega
    · have hsum := FactorizationChainCount.sum_le_prod_of_two_le l.1 l.2.1
      simpa only [l.2.2] using hsum⟩

theorem chainToPositive_injective (n : ℕ) : Function.Injective (chainToPositive n) := by
  intro l m heq
  apply Subtype.ext
  exact congrArg Subtype.val heq

instance chain_finite (n : ℕ) : Finite (Chain n) := by
  letI : Finite {l : List ℕ // (∀ q ∈ l, 0 < q) ∧ l.sum ≤ n} :=
    FactorizationChainCount.finite_bounded_positive_lists n
  exact Finite.of_injective (chainToPositive n) (chainToPositive_injective n)

instance choices_finite (l : List ℕ) : Finite (Choices l) :=
  FiniteDependentFamilyCount.choices_finite CanonicalAffineFamily.Index l

/-- The complete canonical index contains only a degree chain and its factors. -/
abbrev Index (n : ℕ) := Σ l : Chain n, Choices l.1

instance index_finite (n : ℕ) : Finite (Index n) := inferInstance

theorem card_index_le (n : ℕ) : Nat.card (Index n) ≤ 2 ^ (65 * n) := by
  have hsum (l : Chain n) : l.1.sum ≤ n := by
    simpa only [l.2.2] using
      FactorizationChainCount.sum_le_prod_of_two_le l.1 l.2.1
  exact FiniteDependentFamilyCount.card_indexed_choices_le
    (Chain n) CanonicalAffineFamily.Index (fun l => l.1) 64 n
    (FactorizationChainCount.card_factorization_chains_le n)
    (fun q _ => CanonicalAffineFamily.card_index_le q)
    (fun l => l.2.1) hsum

/-- Fix the final labels once per degree chain, without adding an index choice. -/
noncomputable def label {n : ℕ} (l : Chain n) : Space l.1 ≃ Fin n := by
  letI : Fintype (Space l.1) := Fintype.ofFinite _
  have hcard : Fintype.card (Space l.1) = n := by
    simpa only [Nat.card_eq_fintype_card] using (space_card l.1).trans l.2.2
  exact Fintype.equivFinOfCardEq hcard

noncomputable def container (n : ℕ) (i : Index n) : Subgroup (Equiv.Perm (Fin n)) :=
  (iterated i.1.1 i.2).map (inCoordinatesHom (label i.1).symm)

theorem container_isSolvable (n : ℕ) (i : Index n) : Group.IsSolvable (container n i) := by
  letI : Group.IsSolvable (iterated i.1.1 i.2) := iterated_isSolvable i.1.1 i.2
  exact CanonicalAffineFamily.subgroup_map_isSolvable (iterated i.1.1 i.2)
    (inCoordinatesHom (label i.1).symm)

theorem container_transitive (n : ℕ) (i : Index n) :
    ∀ x y : Fin n, ∃ g : container n i, (g : Equiv.Perm (Fin n)) x = y := by
  intro x y
  obtain ⟨g, hg⟩ := iterated_transitive i.1.1 i.2
    ((label i.1).symm x) ((label i.1).symm y)
  refine ⟨⟨inCoordinatesHom (label i.1).symm g.1, ⟨g.1, g.2, rfl⟩⟩, ?_⟩
  change label i.1 (g.1 ((label i.1).symm x)) = y
  rw [hg, (label i.1).apply_symm_apply]

/-- The actual canonical family is the image of this concrete builder. -/
def family (n : ℕ) : Set (Subgroup (Equiv.Perm (Fin n))) := Set.range (container n)

instance family_finite (n : ℕ) : Finite (family n) := by
  let onto : Index n → family n := fun i => ⟨container n i, ⟨i, rfl⟩⟩
  have honto : Function.Surjective onto := by
    rintro ⟨H, i, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  exact Finite.of_surjective onto honto

theorem card_family_le (n : ℕ) : Nat.card (family n) ≤ 2 ^ (65 * n) :=
  (FiniteDependentFamilyCount.card_range_le
    (Index n) (Subgroup (Equiv.Perm (Fin n))) (container n)).trans (card_index_le n)

theorem family_properties (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (hH : H ∈ family n) :
    Group.IsSolvable H ∧
      (∀ x y : Fin n, ∃ g : H, (g : Equiv.Perm (Fin n)) x = y) := by
  obtain ⟨i, rfl⟩ := hH
  exact ⟨container_isSolvable n i, container_transitive n i⟩

/-- The empty chain supplies the one-point transitive container. -/
def emptyIndex : Index 1 := by
  refine ⟨⟨[], ?_⟩, PUnit.unit⟩
  constructor
  · intro q hq
    simp at hq
  · rfl

/-- No factor chain of factors at least two has product zero. -/
theorem index_zero_empty : IsEmpty (Index 0) := by
  refine ⟨?_⟩
  rintro ⟨⟨l, hl, hprod⟩, c⟩
  cases l with
  | nil => simp at hprod
  | cons q l =>
      have hq : 2 ≤ q := hl q (by simp)
      have hsum : q + l.sum ≤ 0 := by
        simpa only [hprod, List.sum_cons] using
          FactorizationChainCount.sum_le_prod_of_two_le (q :: l) hl
      omega

end IteratedAffineContainers
