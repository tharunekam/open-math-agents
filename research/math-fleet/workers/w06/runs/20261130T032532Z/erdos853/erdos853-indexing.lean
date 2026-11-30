import FormalConjectures.ErdosProblems.«853»

namespace Erdos853Certificate

/-- Consecutive primes occur at consecutive indices of `Nat.nth Nat.Prime`. -/
lemma gap_occurs {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q)
    (hgap : ∀ m : ℕ, p < m → m < q → ¬m.Prime) :
    ∃ n : ℕ, primeGap n = q - p := by
  have hcount_aux (m : ℕ) : p < m → m ≤ q →
      Nat.count Nat.Prime m = Nat.count Nat.Prime p + 1 := by
    induction m with
    | zero =>
        intro hpm hmq
        omega
    | succ m ih =>
        intro hpm hmq
        by_cases hmp : m = p
        · subst m
          simpa only [Nat.count_succ, hp, if_true]
        · have hpm' : p < m := by omega
          have hmnp : ¬m.Prime := hgap m hpm' (by omega)
          rw [Nat.count_succ, if_neg hmnp, Nat.add_zero]
          exact ih hpm' (by omega)
  have hcount : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 :=
    hcount_aux q hpq le_rfl
  have hnq : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
    rw [← hcount]
    exact Nat.nth_count hq
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  change Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) -
    Nat.nth Nat.Prime (Nat.count Nat.Prime p) = q - p
  rw [hnq, Nat.nth_count hp]

end Erdos853Certificate
