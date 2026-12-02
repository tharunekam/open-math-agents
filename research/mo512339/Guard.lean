import MO512339PrimeCyclicProof

open scoped BigOperators

namespace MO512339Audit

noncomputable section

private def functional {m : ℕ} (u : Fin m → ℝ) : ℝ :=
  (∑ i, u i) * (∑ i, (u i) ^ 3) - (∑ i, (u i) ^ 2) ^ 2

private def convolution (x : Fin 3 → ℝ) (y : Fin 7 → ℝ) (k : Fin 7) : ℝ :=
  ∑ i : Fin 3, x i * y ⟨(k.val + 7 - i.val) % 7, Nat.mod_lt _ (by decide)⟩

example {m : ℕ} (u : Fin m → ℝ) : _root_.PrimeCyclic.F u = functional u := rfl

example (x : Fin 3 → ℝ) (y : Fin 7 → ℝ) (k : Fin 7) :
    _root_.PrimeCyclic.cyclicConvolution x y k = convolution x y k := rfl

theorem prime_cyclic_target :
    Nat.Prime 7 ∧ (2 : ℕ) * 2 + 1 < 7 ∧
      ∃ (x : Fin 3 → ℝ) (y : Fin 7 → ℝ),
        (∀ i, 0 < x i) ∧ (∀ j, 0 < y j) ∧
        0 < functional x ∧ 0 < functional y ∧ functional (convolution x y) = 0 ∧
        ∀ C : ℝ, 0 < C → ¬ C * functional x * functional y ≤ functional (convolution x y) :=
  _root_.PrimeCyclic.prime_cyclic_counterexample

end

end MO512339Audit

#print axioms PrimeCyclic.prime_cyclic_counterexample
#print axioms MO512339Audit.prime_cyclic_target
