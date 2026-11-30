/-!
Explicit selected theorem types for FactorizationChoiceBound.
All source-defined types and source theorem references are root-qualified.
This fragment has not been compiled; immutable guard binding is pending.
-/

namespace OMA.Research.Structural.FactorizationChoiceBound.Guards

universe u v w

theorem choices_finite (A : ℕ → Type u) [∀ q, Finite (A q)] (l : List ℕ) :
    Finite (_root_.FiniteDependentFamilyCount.Choices A l) :=
  _root_.FiniteDependentFamilyCount.choices_finite A l

theorem card_choices_le (A : ℕ → Type u) [∀ q, Finite (A q)] (c : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (l : List ℕ) (hl : ∀ q ∈ l, 2 ≤ q) :
    Nat.card (_root_.FiniteDependentFamilyCount.Choices A l) ≤ 2 ^ (c * l.sum) :=
  _root_.FiniteDependentFamilyCount.card_choices_le A c hA l hl

theorem card_sigma_le_const (ι : Type u) (β : ι → Type v)
    [Finite ι] [∀ i, Finite (β i)] (M : ℕ)
    (hβ : ∀ i, Nat.card (β i) ≤ M) :
    Nat.card (Sigma β) ≤ Nat.card ι * M :=
  _root_.FiniteDependentFamilyCount.card_sigma_le_const ι β M hβ

theorem card_indexed_choices_le (ι : Type u) (A : ℕ → Type v)
    [Finite ι] [∀ q, Finite (A q)] (l : ι → List ℕ) (c n : ℕ)
    (hι : Nat.card ι ≤ 2 ^ n)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (hpos : ∀ i q, q ∈ l i → 2 ≤ q)
    (hsum : ∀ i, (l i).sum ≤ n) :
    Nat.card (Σ i : ι, _root_.FiniteDependentFamilyCount.Choices A (l i)) ≤ 2 ^ ((c + 1) * n) :=
  _root_.FiniteDependentFamilyCount.card_indexed_choices_le ι A l c n hι hA hpos hsum

theorem card_range_le (D : Type u) (T : Type v) [Finite D] (build : D → T) :
    Nat.card (Set.range build) ≤ Nat.card D :=
  _root_.FiniteDependentFamilyCount.card_range_le D T build

theorem card_constructed_family_le (ι : Type u) (A : ℕ → Type v) (T : Type w)
    [Finite ι] [∀ q, Finite (A q)] (l : ι → List ℕ) (c n : ℕ)
    (hι : Nat.card ι ≤ 2 ^ n)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (hpos : ∀ i q, q ∈ l i → 2 ≤ q)
    (hsum : ∀ i, (l i).sum ≤ n)
    (build : (Σ i : ι, _root_.FiniteDependentFamilyCount.Choices A (l i)) → T) :
    Nat.card (Set.range build) ≤ 2 ^ ((c + 1) * n) :=
  _root_.FiniteDependentFamilyCount.card_constructed_family_le ι A T l c n hι hA hpos hsum build

theorem degree_chain_sum_le (n : ℕ) (l : _root_.FactorizationChoiceBound.DegreeChains n) : l.1.sum ≤ n :=
  _root_.FactorizationChoiceBound.degree_chain_sum_le n l

theorem finite_degree_chains (n : ℕ) : Finite (_root_.FactorizationChoiceBound.DegreeChains n) :=
  _root_.FactorizationChoiceBound.finite_degree_chains n

theorem card_degree_chains_le (n : ℕ) : Nat.card (_root_.FactorizationChoiceBound.DegreeChains n) ≤ 2 ^ n :=
  _root_.FactorizationChoiceBound.card_degree_chains_le n

theorem card_chain_choices_le (A : ℕ → Type u) [∀ q, Finite (A q)] (n c : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q)) :
    Nat.card (Σ l : _root_.FactorizationChoiceBound.DegreeChains n, _root_.FiniteDependentFamilyCount.Choices A l.1) ≤
      2 ^ ((c + 1) * n) :=
  _root_.FactorizationChoiceBound.card_chain_choices_le A n c hA

theorem card_chain_image_le (A : ℕ → Type u) (T : Type v)
    [∀ q, Finite (A q)] (n c : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (build : (Σ l : _root_.FactorizationChoiceBound.DegreeChains n, _root_.FiniteDependentFamilyCount.Choices A l.1) → T) :
    Nat.card (Set.range build) ≤ 2 ^ ((c + 1) * n) :=
  _root_.FactorizationChoiceBound.card_chain_image_le A T n c hA build

theorem card_chain_image_le_65 (A : ℕ → Type u) (T : Type v)
    [∀ q, Finite (A q)] (n : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (64 * q))
    (build : (Σ l : _root_.FactorizationChoiceBound.DegreeChains n, _root_.FiniteDependentFamilyCount.Choices A l.1) → T) :
    Nat.card (Set.range build) ≤ 2 ^ (65 * n) :=
  _root_.FactorizationChoiceBound.card_chain_image_le_65 A T n hA build

end OMA.Research.Structural.FactorizationChoiceBound.Guards
