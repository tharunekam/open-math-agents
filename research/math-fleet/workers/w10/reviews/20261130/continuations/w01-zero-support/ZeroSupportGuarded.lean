import Mathlib

namespace Research.Green65
open Set Filter
open scoped Topology

/-!
Unchecked research draft, based on Mathlib pin 0df444a360eaa60ab8c11dca51a86af692955474.
No claim of compilation or of the analytic Green65 target.
-/

/-- Nonzero entire functions have finitely many zeros in a compact set. -/
lemma finite_zeros_on_compact (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (x : ℂ) (hx : f x ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    {z | z ∈ K ∧ f z = 0}.Finite := by
  have ha : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hc : f ⁻¹' ({0} : Set ℂ)ᶜ ∈ codiscreteWithin (univ : Set ℂ) :=
    ha.preimage_zero_mem_codiscreteWithin hx (mem_univ x) isConnected_univ
  have hcK : f ⁻¹' ({0} : Set ℂ)ᶜ ∈ codiscreteWithin K :=
    (Filter.codiscreteWithin_mono (subset_univ K)) hc
  have he : K \ f ⁻¹' ({0} : Set ℂ)ᶜ = {z | z ∈ K ∧ f z = 0} := by
    ext z
    simp
  rw [← he]
  exact hK.finite_sdiff_of_mem_codiscreteWithin hcK

/-- Treat the trivial character by multiplying away the pole; allowing the
single totalized point 1 does not compromise finiteness. -/
lemma finite_dirichlet_zeros_on_compact {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (K : Set ℂ) (hK : IsCompact K) :
    {z | z ∈ K ∧ χ.LFunction z = 0}.Finite := by
  by_cases hχ : χ = 1
  · subst χ
    have h := finite_zeros_on_compact
      (DirichletCharacter.LFunctionTrivChar₁ q)
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ q)
      1 (DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q) K hK
    refine (h.union (Set.finite_singleton (1 : ℂ))).subset ?_
    intro z hz
    rcases hz with ⟨hzK, hz0⟩
    by_cases hz1 : z = 1
    · exact Or.inr (Set.mem_singleton_iff.mpr hz1)
    · left
      refine ⟨hzK, ?_⟩
      change Function.update (fun s => (s - 1) *
        DirichletCharacter.LFunctionTrivChar q s) 1 _ z = 0
      rw [Function.update_of_ne hz1]
      change (z - 1) * ((1 : DirichletCharacter ℂ q).LFunction z) = 0
      rw [hz0, mul_zero]
  · exact finite_zeros_on_compact χ.LFunction
      (DirichletCharacter.differentiable_LFunction hχ) 1
      (DirichletCharacter.LFunction_apply_one_ne_zero hχ) K hK

/-- This is the zero-index set in the pending Green65 reduction. -/
lemma finite_sharp_zero_indices {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    {ρ | χ.LFunction ρ = 0 ∧ (47 / 48 : ℝ) ≤ ρ.re ∧ |ρ.im| ≤ T}.Finite := by
  have hfin := finite_dirichlet_zeros_on_compact χ
    (Metric.closedBall (0 : ℂ) (1 + T)) (isCompact_closedBall _ _)
  refine hfin.subset ?_
  intro ρ hρ
  rcases hρ with ⟨hz, hre, him⟩
  have hu : ρ.re ≤ 1 := by
    by_contra! h
    have hne : ρ ≠ 1 := by
      intro he
      subst ρ
      norm_num at h
    exact (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inr hne) h.le) hz
  have hl : 0 ≤ ρ.re := by linarith
  refine ⟨?_, hz⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    _ ≤ 1 + T := add_le_add (by simpa [abs_of_nonneg hl] using hu) him

#print axioms finite_zeros_on_compact
#print axioms finite_dirichlet_zeros_on_compact
#print axioms finite_sharp_zero_indices

end Research.Green65

example (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (x : ℂ) (hx : f x ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    {z | z ∈ K ∧ f z = 0}.Finite :=
  _root_.Research.Green65.finite_zeros_on_compact f hf x hx K hK

example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K : Set ℂ) (hK : IsCompact K) :
    {z | z ∈ K ∧ χ.LFunction z = 0}.Finite :=
  _root_.Research.Green65.finite_dirichlet_zeros_on_compact χ K hK

example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    {ρ | χ.LFunction ρ = 0 ∧ (47 / 48 : ℝ) ≤ ρ.re ∧ |ρ.im| ≤ T}.Finite :=
  _root_.Research.Green65.finite_sharp_zero_indices χ T

#print axioms _root_.Research.Green65.finite_zeros_on_compact
#print axioms _root_.Research.Green65.finite_dirichlet_zeros_on_compact
#print axioms _root_.Research.Green65.finite_sharp_zero_indices
