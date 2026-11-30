/-!
UNCOMPILED named guards. Append after LeafTokenReconstruction.lean.
The local-token subtypes and original omitted-leaf domains are expanded here.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetLeafTokensGuard

def host_fiber_equiv_guard {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) :
    {t : Sigma Leaf // host t.1 t.2 = u} ≃
      (Σ k : K, {x : Leaf k // host k x = u}) :=
  _root_.FleetLeafTokens.host_fiber_equiv Leaf host u

def guest_fiber_equiv_guard {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) (k : K) :
    {t : {token : Sigma Leaf // host token.1 token.2 = u} // t.val.1 = k} ≃
      {x : Leaf k // host k x = u} :=
  _root_.FleetLeafTokens.guest_fiber_equiv Leaf host u k

theorem token_fiber_card_data_guard {K H : Type*} [Fintype K]
    (Leaf : K → Type*) [∀ k, Fintype (Leaf k)]
    (host : (k : K) → Leaf k → H) :
    (∀ u, Nat.card {t : Sigma Leaf // host t.1 t.2 = u} =
      ∑ k, Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u k, Nat.card
      {t : {token : Sigma Leaf // host token.1 token.2 = u} // t.val.1 = k} =
      Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u (Q : Finset {t : Sigma Leaf // host t.1 t.2 = u}) k,
      (Q.filter fun t => t.val.1 = k).card ≤
        Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ k (x : Leaf k), 0 < Nat.card {y : Leaf k // host k y = host k x}) :=
  _root_.FleetLeafTokens.token_fiber_card_data Leaf host

theorem reconstruct_embeddings_guard {K H V : Type*} [LinearOrder H]
    (Leaf : K → Type*) (host : (k : K) → Leaf k → H)
    (dest : Sigma Leaf → V) (D : H → Finset V) (A : K → Finset V)
    (hlocal : ∀ u, Function.Injective
      (fun t : {token : Sigma Leaf // host token.1 token.2 = u} => dest t.val))
    (hallowed : ∀ t : Sigma Leaf, dest t ∈ D (host t.1 t.2) ∩ A t.1)
    (hfresh : ∀ k (x y : Leaf k), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : K) → Leaf k ↪ V,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l :=
  _root_.FleetLeafTokens.reconstruct_embeddings
    Leaf host dest D A hlocal hallowed hfresh

theorem h2_token_fibers_guard (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n) :
    let w (u : Fin n) (k : Set.Icc 2 n) :=
      Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
    (∀ u, Nat.card
      {t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u} =
      ∑ k, w u k) ∧
    (∀ u k, Nat.card
      {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
        host token.1 token.2 = u} // t.val.1 = k} = w u k) ∧
    (∀ u (Q : Finset
      {t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u}) k,
      (Q.filter fun t => t.val.1 = k).card ≤ w u k) ∧
    (∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}), 0 < w (host k x) k) :=
  _root_.FleetLeafTokens.h2_token_fibers n C host

theorem h2_output_of_legal_schedule_guard (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (dest : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n)
    (hlocal : ∀ u, Function.Injective
      (fun t : {token : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
        host token.1 token.2 = u} => dest t.val))
    (hallowed : ∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}),
      dest ⟨k, x⟩ ∈ D (host k x) ∩ A k)
    (hfresh : ∀ (k : Set.Icc 2 n) (x y : {v : Fin k // v ∉ C k}), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l :=
  _root_.FleetLeafTokens.h2_output_of_legal_schedule
    n C host D A dest hlocal hallowed hfresh

end FleetLeafTokensGuard

#print axioms FleetLeafTokens.host_fiber_equiv
#print axioms FleetLeafTokensGuard.host_fiber_equiv_guard
#print axioms FleetLeafTokens.guest_fiber_equiv
#print axioms FleetLeafTokensGuard.guest_fiber_equiv_guard
#print axioms FleetLeafTokens.token_fiber_card_data
#print axioms FleetLeafTokensGuard.token_fiber_card_data_guard
#print axioms FleetLeafTokens.reconstruct_embeddings
#print axioms FleetLeafTokensGuard.reconstruct_embeddings_guard
#print axioms FleetLeafTokens.h2_token_fibers
#print axioms FleetLeafTokensGuard.h2_token_fibers_guard
#print axioms FleetLeafTokens.h2_output_of_legal_schedule
#print axioms FleetLeafTokensGuard.h2_output_of_legal_schedule_guard

end
