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
