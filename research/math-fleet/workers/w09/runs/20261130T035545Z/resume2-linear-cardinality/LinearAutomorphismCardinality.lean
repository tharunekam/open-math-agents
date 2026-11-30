import Mathlib

/-!
# Finite linear automorphism cardinality

Standalone source candidate. No compilation or kernel acceptance is claimed.
The cardinality APIs follow the same-repository H3 proof identified in
DEVELOPMENT.md. All finite hypotheses are explicit.
-/

namespace LinearAutomorphismCardinality

universe u v

variable {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V]

/-- Forgetting linear structure embeds the automorphism type into all functions.
This bound only needs the underlying vector space to be a finite type. -/
theorem card_linearEquiv_le_card_fun [Finite V] :
    Nat.card (V ≃ₗ[F] V) ≤ (Nat.card V) ^ (Nat.card V) := by
  have h : Nat.card (V ≃ₗ[F] V) ≤ Nat.card (V → V) :=
    Nat.card_le_card_of_injective DFunLike.coe DFunLike.coe_injective
  simpa only [Nat.card_fun] using h

/-- The two field elements zero and one give the required cardinal lower bound. -/
theorem two_le_card_field [Finite F] : 2 ≤ Nat.card F := by
  let pair : Bool → F := fun b => if b then 1 else 0
  have hpair : Function.Injective pair := by
    intro a b h
    cases a <;> cases b <;> simp_all [pair]
  have h : Nat.card Bool ≤ Nat.card F :=
    Nat.card_le_card_of_injective pair hpair
  have htwo : Nat.card Bool = 2 := by
    norm_num [Nat.card_eq_fintype_card]
  simpa only [htwo] using h

section FiniteField

variable [Finite F] [Finite V] [FiniteDimensional F V]

/-- A linear endomorphism is specified by a square matrix in any basis. -/
theorem card_linearMap_eq_pow_finrank_sq :
    Nat.card (V →ₗ[F] V) =
      (Nat.card F) ^ (Module.finrank F V * Module.finrank F V) := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype V := Fintype.ofFinite V
  letI : Finite (V →ₗ[F] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI : Fintype (V →ₗ[F] V) := Fintype.ofFinite _
  have h : Fintype.card (V →ₗ[F] V) =
      (Fintype.card F) ^ Module.finrank F (V →ₗ[F] V) :=
    Module.card_eq_pow_finrank
  rw [Module.finrank_linearMap] at h
  simpa only [Nat.card_eq_fintype_card] using h

/-- The invertible linear maps inject into all linear maps. -/
theorem card_linearEquiv_le_pow_finrank_sq :
    Nat.card (V ≃ₗ[F] V) ≤
      (Nat.card F) ^ (Module.finrank F V * Module.finrank F V) := by
  letI : Finite (V →ₗ[F] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let forget : (V ≃ₗ[F] V) → (V →ₗ[F] V) := fun e => e.toLinearMap
  have hforget : Function.Injective forget := by
    intro e f h
    apply DFunLike.coe_injective
    funext x
    exact congrArg (fun L : V →ₗ[F] V => L x) h
  exact (Nat.card_le_card_of_injective forget hforget).trans
    (le_of_eq (card_linearMap_eq_pow_finrank_sq (F := F) (V := V)))

end FiniteField

/-- An upper dyadic bound for `p^d`, with `p` at least two, bounds `d`. -/
theorem exponent_le_of_pow_le_two_pow (p d m : ℕ)
    (hp : 2 ≤ p) (hupper : p ^ d ≤ 2 ^ m) : d ≤ m := by
  by_contra hnot
  have hmd : m + 1 ≤ d := by omega
  have hbad : 2 ^ (m + 1) ≤ 2 ^ m :=
    (Nat.pow_le_pow_right (by omega) hmd).trans
      ((Nat.pow_le_pow_left hp d).trans hupper)
  have hpositive : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ] at hbad
  omega

/-- Every positive natural number has a dyadic bracket with a positive index.
The choice `m = 1` also covers `q = 1`. -/
theorem exists_dyadic_bracket (q : ℕ) (hq : 1 ≤ q) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 ^ (m - 1) ≤ q ∧ q ≤ 2 ^ m := by
  have hsucc : ∀ k : ℕ,
      ∃ m : ℕ, 1 ≤ m ∧ 2 ^ (m - 1) ≤ k + 1 ∧ k + 1 ≤ 2 ^ m := by
    intro k
    induction k with
    | zero =>
        refine ⟨1, by omega, ?_, ?_⟩ <;> norm_num
    | succ k ih =>
        obtain ⟨m, hm, hlower, hupper⟩ := ih
        by_cases hnext : k + 1 + 1 ≤ 2 ^ m
        · refine ⟨m, hm, ?_, ?_⟩ <;> omega
        · have heq : k + 1 = 2 ^ m := by omega
          refine ⟨m + 1, by omega, ?_, ?_⟩
          · have hexponent : m + 1 - 1 = m := by omega
            rw [hexponent]
            omega
          · rw [pow_succ]
            have hpositive : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            omega
  obtain ⟨m, hm, hlower, hupper⟩ := hsucc (q - 1)
  exact ⟨m, hm, by omega, by omega⟩

/-- The square-matrix bound in the dyadic form used by subgroup counting.
The field cardinal and the dimension are supplied as exact equalities. -/
theorem card_linearEquiv_le_two_pow_sq
    [Finite F] [Finite V] [FiniteDimensional F V]
    (p d m : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d)
    (hp : 2 ≤ p) (hupper : p ^ d ≤ 2 ^ m) :
    Nat.card (V ≃ₗ[F] V) ≤ 2 ^ (m ^ 2) := by
  have hdm : d ≤ m := exponent_le_of_pow_le_two_pow p d m hp hupper
  calc
    Nat.card (V ≃ₗ[F] V) ≤ p ^ (d * d) := by
      simpa only [hF, hd] using
        (card_linearEquiv_le_pow_finrank_sq (F := F) (V := V))
    _ = (p ^ d) ^ d := by rw [pow_mul]
    _ ≤ (2 ^ m) ^ d := Nat.pow_le_pow_left hupper d
    _ = 2 ^ (m * d) := by rw [pow_mul]
    _ ≤ 2 ^ (m * m) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left m hdm)
    _ = 2 ^ (m ^ 2) := by rw [pow_two]

end LinearAutomorphismCardinality
