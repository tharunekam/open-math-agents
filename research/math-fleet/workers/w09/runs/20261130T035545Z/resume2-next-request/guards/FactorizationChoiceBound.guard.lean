/-!
Explicit expected types for all twenty-five public declarations in the exact
factorization-choice bundle: thirteen chain, six dependent-family, and six
composition theorems. Every custom definition and source theorem reference
is root-qualified. This fragment has not been compiled in this session.
-/

namespace OMA.Research.FactorizationChoiceBound.Guards

universe u v w

theorem mem_endpoints_cons {a k : ℕ} {l : List ℕ} :
    k ∈ _root_.FactorizationChainCount.endpoints (a :: l) ↔ k = a ∨ ∃ t ∈ _root_.FactorizationChainCount.endpoints l, a + t = k :=
  _root_.FactorizationChainCount.mem_endpoints_cons (a := a) (k := k) (l := l)

theorem head_mem_endpoints (a : ℕ) (l : List ℕ) : a ∈ _root_.FactorizationChainCount.endpoints (a :: l) :=
  _root_.FactorizationChainCount.head_mem_endpoints a l

theorem head_le_of_mem_endpoints {a k : ℕ} {l : List ℕ}
    (hk : k ∈ _root_.FactorizationChainCount.endpoints (a :: l)) : a ≤ k :=
  _root_.FactorizationChainCount.head_le_of_mem_endpoints (a := a) (k := k) (l := l) hk

theorem endpoint_pos (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) {k : ℕ}
    (hk : k ∈ _root_.FactorizationChainCount.endpoints l) : 0 < k :=
  _root_.FactorizationChainCount.endpoint_pos l hl hk

theorem endpoint_le_sum (l : List ℕ) :
    ∀ {k : ℕ}, k ∈ _root_.FactorizationChainCount.endpoints l → k ≤ l.sum :=
  _root_.FactorizationChainCount.endpoint_le_sum l

theorem tail_endpoint_mem_of_cons_eq (a : ℕ) (l m : List ℕ)
    (hl : ∀ b ∈ l, 0 < b) (heq : _root_.FactorizationChainCount.endpoints (a :: l) = _root_.FactorizationChainCount.endpoints (a :: m))
    {k : ℕ} (hk : k ∈ _root_.FactorizationChainCount.endpoints l) : k ∈ _root_.FactorizationChainCount.endpoints m :=
  _root_.FactorizationChainCount.tail_endpoint_mem_of_cons_eq a l m hl heq hk

theorem endpoints_injective_on_positive (l : List ℕ) :
    ∀ m : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ m, 0 < a) →
      _root_.FactorizationChainCount.endpoints l = _root_.FactorizationChainCount.endpoints m → l = m :=
  _root_.FactorizationChainCount.endpoints_injective_on_positive l

theorem endpoint_mem_of_code_eq {n : ℕ} (l m : List ℕ)
    (hl : ∀ a ∈ l, 0 < a) (hsum : l.sum ≤ n)
    (heq : _root_.FactorizationChainCount.endpointCode n l = _root_.FactorizationChainCount.endpointCode n m) {k : ℕ}
    (hk : k ∈ _root_.FactorizationChainCount.endpoints l) : k ∈ _root_.FactorizationChainCount.endpoints m :=
  _root_.FactorizationChainCount.endpoint_mem_of_code_eq (n := n) l m hl hsum heq hk

theorem endpointCode_injective_on_bounded_positive_lists (n : ℕ) :
    Function.Injective
      (fun l : {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} =>
        _root_.FactorizationChainCount.endpointCode n l.1) :=
  _root_.FactorizationChainCount.endpointCode_injective_on_bounded_positive_lists n

theorem finite_bounded_positive_lists (n : ℕ) :
    Finite {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} :=
  _root_.FactorizationChainCount.finite_bounded_positive_lists n

theorem card_bounded_positive_lists_le (n : ℕ) :
    Nat.card {l : List ℕ // (∀ a ∈ l, 0 < a) ∧ l.sum ≤ n} ≤ 2 ^ n :=
  _root_.FactorizationChainCount.card_bounded_positive_lists_le n

theorem sum_le_prod_of_two_le (l : List ℕ) (hl : ∀ a ∈ l, 2 ≤ a) :
    l.sum ≤ l.prod :=
  _root_.FactorizationChainCount.sum_le_prod_of_two_le l hl

theorem card_factorization_chains_le (n : ℕ) :
    Nat.card {l : List ℕ // (∀ a ∈ l, 2 ≤ a) ∧ l.prod = n} ≤ 2 ^ n :=
  _root_.FactorizationChainCount.card_factorization_chains_le n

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

end OMA.Research.FactorizationChoiceBound.Guards
