/-!
Actual finite H2 row/column test space and the potential-to-loss implication.
The dependencies are the already kernel-checked potential load bound and the
explicit logarithmic budget. This append is an uncompiled proof attempt.
-/

open scoped BigOperators Classical

namespace FleetH2TestBudget

abbrev Test (n : ℕ) := (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)

/-- The row tests and column tests together have at most two n-squared entries. -/
theorem test_card_le (n : ℕ) : Fintype.card (Test n) ≤ 2 * n ^ 2 := by
  let guestIndex : Set.Icc 2 n → Fin n := fun k =>
    ⟨k.val - 1, by
      have hkLower : 2 ≤ k.val := k.property.1
      have hkUpper : k.val ≤ n := k.property.2
      omega⟩
  have hinj : Function.Injective guestIndex := by
    intro k l h
    apply Subtype.ext
    have heq := congrArg (fun x : Fin n => x.val) h
    change k.val - 1 = l.val - 1 at heq
    have hkLower : 2 ≤ k.val := k.property.1
    have hlLower : 2 ≤ l.val := l.property.1
    omega
  have hguest : Fintype.card (Set.Icc 2 n) ≤ n := by
    calc
      Fintype.card (Set.Icc 2 n) ≤ Fintype.card (Fin n) :=
        Fintype.card_le_of_injective guestIndex hinj
      _ = n := Fintype.card_fin n
  calc
    Fintype.card (Test n) = n * Fintype.card (Set.Icc 2 n) + n * n := by
      simp only [Test, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    _ ≤ n * n + n * n := Nat.add_le_add_right (Nat.mul_le_mul_left n hguest) _
    _ = 2 * n ^ 2 := by ring

/-- The concrete finite test count turns the potential invariant into a
strict load bound, with the original H2 constants and no additional slack. -/
theorem loads_below_deletion_budget (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hp : 0 < p)
    (hpq : p < μ ^ 4 / 65536)
    (load credit : Test n → ℝ)
    (hcredit : ∀ i, credit i ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2)
    (hpotential :
      (∑ i : Test n,
        Real.exp ((load i - 2 * credit i) /
          ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)))) ≤
        (Fintype.card (Test n) : ℝ)) :
    ∀ i, load i < μ ^ 2 * (p * (n : ℝ) / 2) / 128 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith only [hnR]
  have hC : 0 < 2 * (n : ℝ) ^ 2 := by positivity
  have hcard : (Fintype.card (Test n) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    exact_mod_cast test_card_le n
  have hW := (FleetH2Budget.logarithmic_scale_bound hμ hp hnR).1
  intro i
  have hbound := FleetPotentialSchedule.load_le_of_potential_bound
    (Finset.univ : Finset (Test n)) i (Finset.mem_univ i)
    ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ))
    (2 * (n : ℝ) ^ 2) hW hC load credit (hpotential.trans hcard)
  have hbudget := FleetH2Budget.load_budget_margin_of_logarithmic_scale
    hμ hp hnR hpq (hcredit i)
  have hstrict : load i < μ ^ 2 * p * (n : ℝ) / 256 :=
    hbound.trans_lt (hbudget.1.trans hbudget.2)
  convert hstrict using 1 <;> ring

/-- Applied to the literal row intersections and eligible weighted columns,
the potential invariant gives precisely the two local-pool loss premises.
The used set may be frozen separately at each prospective host. -/
theorem row_column_losses_below_budget (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hp : 0 < p)
    (hpq : p < μ ^ 4 / 65536)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (used : Fin n → Set.Icc 2 n → Finset (Fin n))
    (credit : Test n → ℝ)
    (hcredit : ∀ i, credit i ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2)
    (hpotential :
      (∑ i : Test n,
        Real.exp (((match i with
          | Sum.inl (u, k) => ((D u ∩ A k ∩ used u k).card : ℝ)
          | Sum.inr (u, y) => if y ∈ D u then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0
            else 0) - 2 * credit i) /
          ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)))) ≤
        (Fintype.card (Test n) : ℝ)) :
    ∀ u,
      (∀ k, ((D u ∩ A k ∩ used u k).card : ℝ) <
        μ ^ 2 * (p * (n : ℝ) / 2) / 128) ∧
      (∀ y ∈ D u,
        (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0) <
          μ ^ 2 * (p * (n : ℝ) / 2) / 128) := by
  let load : Test n → ℝ := fun i => match i with
    | Sum.inl (u, k) => ((D u ∩ A k ∩ used u k).card : ℝ)
    | Sum.inr (u, y) => if y ∈ D u then
        ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0
      else 0
  have hload := loads_below_deletion_budget n μ p hn hμ hp hpq
    load credit hcredit hpotential
  intro u
  constructor
  · intro k
    exact hload (Sum.inl (u, k))
  · intro y hy
    simpa only [load, if_pos hy] using hload (Sum.inr (u, y))

end FleetH2TestBudget
