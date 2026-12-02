import submission.proofs.«mo-503885»

open Classical in
theorem Independent.MO503885.answer :
    ∀ (G : Type) [Group G] [Fintype G] (p : G → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x : G, p x) = 1 →
      (∑ z : G, |(∑ x : G, p x * p (x⁻¹ * z)) - p z|) ≤ (1/10 : ℝ) →
      ∃ H : Subgroup G,
        (∑ z : G, |p z - (if z ∈ H then 1 / (Nat.card H : ℝ) else 0)|) ≤
          5*(∑ z : G, |(∑ x : G, p x * p (x⁻¹ * z)) - p z|) := by
  exact OMA.solution

#print axioms OMA.solution
#print axioms Independent.MO503885.answer
