/-!
Actual H2 test loads and deterministic credit accounting.
The optional history and selected choice remain concrete token maps. These
definitions do not assume a full schedule or a completed embedding.
This append contains complete proof attempts and has not been compiled.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2Construction

abbrev Test (n : ℕ) := FleetH2TestBudget.Test n

def usedAt {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (old : Token → Option (Fin n)) (v : Fin n) (k : Set.Icc 2 n) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∃ x, label x = k ∧
    (if host x < v then old x else none) = some y

def chosenAt {Token : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (k : Set.Icc 2 n) : Finset (Fin n) :=
  Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y

def load {Token : Type*} {n : ℕ}
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (old : Token → Option (Fin n)) (test : Test n) : ℝ :=
  match test with
  | Sum.inl (v, k) => ((D v ∩ A k ∩ usedAt host label old v k).card : ℝ)
  | Sum.inr (v, y) => if y ∈ D v then
      ∑ k : Set.Icc 2 n,
        if y ∈ A k ∧ y ∈ usedAt host label old v k then (w v k : ℝ) else 0
    else 0

def allowance {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (u : Fin n) (test : Test n) : ℝ :=
  match test with
  | Sum.inl (v, k) => if u < v then
      (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * ((D u ∩ D v).card : ℝ)
    else 0
  | Sum.inr (v, y) => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
    else 0

def credit {n : ℕ} (μ p : ℝ)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ) (t : ℕ) (test : Test n) : ℝ :=
  ∑ u : Fin n, if u.val < t then allowance μ p D A w u test else 0

def increment {Token : Type*} {n : ℕ}
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (host : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (test : Test n) : ℝ :=
  match test with
  | Sum.inl (v, k) => if u < v then
      ((D v ∩ A k ∩ chosenAt host label u choice k).card : ℝ)
    else 0
  | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
      ∑ k : Set.Icc 2 n,
        if y ∈ A k ∧ y ∈ chosenAt host label u choice k then (w v k : ℝ) else 0
    else 0

end FleetH2Construction

end
