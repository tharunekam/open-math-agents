/-!
Explicit expected types for all thirteen public factorization-chain theorems.
The private two-factor arithmetic lemma is a transitive source dependency.
Both public definitions used in theorem types are root-qualified throughout.
This fragment has not been compiled or kernel-checked in this session.
-/

namespace OMA.Research.FactorizationChainCount.Guards

theorem mem_endpoints_cons {a k : ℕ} {l : List ℕ} :
    k ∈ _root_.FactorizationChainCount.endpoints (a :: l) ↔
      k = a ∨ ∃ t ∈ _root_.FactorizationChainCount.endpoints l, a + t = k :=
  _root_.FactorizationChainCount.mem_endpoints_cons (a := a) (k := k) (l := l)

theorem head_mem_endpoints (a : ℕ) (l : List ℕ) :
    a ∈ _root_.FactorizationChainCount.endpoints (a :: l) :=
  _root_.FactorizationChainCount.head_mem_endpoints a l

theorem head_le_of_mem_endpoints {a k : ℕ} {l : List ℕ}
    (hk : k ∈ _root_.FactorizationChainCount.endpoints (a :: l)) : a ≤ k :=
  _root_.FactorizationChainCount.head_le_of_mem_endpoints
    (a := a) (k := k) (l := l) hk

theorem endpoint_pos (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) {k : ℕ}
    (hk : k ∈ _root_.FactorizationChainCount.endpoints l) : 0 < k :=
  _root_.FactorizationChainCount.endpoint_pos l hl hk

theorem endpoint_le_sum (l : List ℕ) :
    ∀ {k : ℕ}, k ∈ _root_.FactorizationChainCount.endpoints l → k ≤ l.sum :=
  _root_.FactorizationChainCount.endpoint_le_sum l

theorem tail_endpoint_mem_of_cons_eq (a : ℕ) (l m : List ℕ)
    (hl : ∀ b ∈ l, 0 < b)
    (heq : _root_.FactorizationChainCount.endpoints (a :: l) =
      _root_.FactorizationChainCount.endpoints (a :: m))
    {k : ℕ} (hk : k ∈ _root_.FactorizationChainCount.endpoints l) :
    k ∈ _root_.FactorizationChainCount.endpoints m :=
  _root_.FactorizationChainCount.tail_endpoint_mem_of_cons_eq a l m hl heq hk

theorem endpoints_injective_on_positive (l : List ℕ) :
    ∀ m : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ m, 0 < a) →
      _root_.FactorizationChainCount.endpoints l =
        _root_.FactorizationChainCount.endpoints m → l = m :=
  _root_.FactorizationChainCount.endpoints_injective_on_positive l

theorem endpoint_mem_of_code_eq {n : ℕ} (l m : List ℕ)
    (hl : ∀ a ∈ l, 0 < a) (hsum : l.sum ≤ n)
    (heq : _root_.FactorizationChainCount.endpointCode n l =
      _root_.FactorizationChainCount.endpointCode n m) {k : ℕ}
    (hk : k ∈ _root_.FactorizationChainCount.endpoints l) :
    k ∈ _root_.FactorizationChainCount.endpoints m :=
  _root_.FactorizationChainCount.endpoint_mem_of_code_eq
    (n := n) l m hl hsum heq hk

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

end OMA.Research.FactorizationChainCount.Guards
