import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace MO259173.Registration

abbrev Point (m n : ℕ) := Fin n → ZMod m
abbrev RingFunction (m n : ℕ) := Point m n → ZMod m

/-- The proposed properties of a degree in a single modulus and arity. -/
def Admissible {m n : ℕ} (d : RingFunction m n → ℕ) : Prop :=
  (∀ P : MvPolynomial (Fin n) (ZMod m),
    d (fun x => MvPolynomial.eval x P) ≤ P.totalDegree) ∧
  (∀ f g, d (f + g) ≤ max (d f) (d g)) ∧
  (∀ f g, d (f * g) ≤ d f + d g) ∧
  (∀ (f : RingFunction m n) (s : Finset (Fin n)),
    (∀ x y : Point m n, (∀ i ∈ s, x i = y i) → f x = f y) →
    d f ≤ (m - 1) * s.card) ∧
  (∀ (k : ℕ) (fs : Fin k → RingFunction m n), (∑ i, d (fs i)) < n →
    ¬ ∃! x : Point m n, ∀ i, fs i x = 0)

/-- The full original question with all listed properties, classified by modulus. -/
def Classification : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ((∀ n : ℕ, ∃ d : RingFunction m n → ℕ, Admissible d) ↔
      ∃ p a : ℕ, Nat.Prime p ∧ m = p ^ (a + 1))

end MO259173.Registration

namespace OMA.S_mo_259173_ideal_degree

theorem main : MO259173.Registration.Classification := by sorry

end OMA.S_mo_259173_ideal_degree
