/-!
Composition section for the standalone FactorizationChoiceBound bundle.
The bundle prepends the exact FactorizationChainCount and
FiniteDependentFamilyCount sources (with their single Mathlib imports removed).
This file alone is not a standalone compilation unit.
-/

namespace FactorizationChoiceBound

universe u v

/-- Ordered degree chains, with the empty chain retained at degree one. -/
def DegreeChains (n : ℕ) :=
  {l : List ℕ // (∀ q ∈ l, 2 ≤ q) ∧ l.prod = n}

theorem degree_chain_sum_le (n : ℕ) (l : DegreeChains n) : l.1.sum ≤ n := by
  simpa only [l.2.2] using
    (FactorizationChainCount.sum_le_prod_of_two_le l.1 l.2.1)

theorem finite_degree_chains (n : ℕ) : Finite (DegreeChains n) := by
  let _ : Finite {l : List ℕ // (∀ q ∈ l, 0 < q) ∧ l.sum ≤ n} :=
    FactorizationChainCount.finite_bounded_positive_lists n
  let encode : DegreeChains n →
      {l : List ℕ // (∀ q ∈ l, 0 < q) ∧ l.sum ≤ n} := fun l =>
    ⟨l.1, by
      constructor
      · intro q hq
        have htwo := l.2.1 q hq
        omega
      · exact degree_chain_sum_le n l⟩
  have hinj : Function.Injective encode := by
    intro l m heq
    apply Subtype.ext
    exact congrArg Subtype.val heq
  exact Finite.of_injective encode hinj

theorem card_degree_chains_le (n : ℕ) : Nat.card (DegreeChains n) ≤ 2 ^ n := by
  exact FactorizationChainCount.card_factorization_chains_le n

/-- A concrete dependent family of ordered factor choices. Its chain and
degree-sum bounds are proved, rather than supplied as extra hypotheses. -/
theorem card_chain_choices_le (A : ℕ → Type u) [∀ q, Finite (A q)] (n c : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q)) :
    Nat.card (Σ l : DegreeChains n, FiniteDependentFamilyCount.Choices A l.1) ≤
      2 ^ ((c + 1) * n) := by
  let _ : Finite (DegreeChains n) := finite_degree_chains n
  exact FiniteDependentFamilyCount.card_indexed_choices_le
    (DegreeChains n) A (fun l => l.1) c n (card_degree_chains_le n) hA
    (fun l => l.2.1) (degree_chain_sum_le n)

/-- Any fixed construction from the factor tuples has at most this many
distinct outputs; no multiplicity or coordinate-choice factor is required. -/
theorem card_chain_image_le (A : ℕ → Type u) (T : Type v)
    [∀ q, Finite (A q)] (n c : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (c * q))
    (build : (Σ l : DegreeChains n, FiniteDependentFamilyCount.Choices A l.1) → T) :
    Nat.card (Set.range build) ≤ 2 ^ ((c + 1) * n) := by
  let _ : Finite (DegreeChains n) := finite_degree_chains n
  exact FiniteDependentFamilyCount.card_constructed_family_le
    (DegreeChains n) A T (fun l => l.1) c n (card_degree_chains_le n) hA
    (fun l => l.2.1) (degree_chain_sum_le n) build

/-- The exponent used by the proposed coarse-container construction. -/
theorem card_chain_image_le_65 (A : ℕ → Type u) (T : Type v)
    [∀ q, Finite (A q)] (n : ℕ)
    (hA : ∀ q : ℕ, 2 ≤ q → Nat.card (A q) ≤ 2 ^ (64 * q))
    (build : (Σ l : DegreeChains n, FiniteDependentFamilyCount.Choices A l.1) → T) :
    Nat.card (Set.range build) ≤ 2 ^ (65 * n) := by
  simpa using card_chain_image_le A T n 64 hA build

end FactorizationChoiceBound
