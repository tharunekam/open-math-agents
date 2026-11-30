noncomputable section
open Filter Finset
open scoped BigOperators Classical

namespace FleetH2CompletionGuard

theorem finite_h2_guard (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hμOne : μ ≤ 1)
    (hp : p ∈ Set.Ioo 0 (μ ^ 4 / 65536))
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hlog : 8 / μ ≤ Real.log (n : ℝ))
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (hsource :
      let w (u : Fin n) (k : Set.Icc 2 n) :=
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
      let m := p * (n : ℝ) / 2
      let near (x y : ℝ) := |x - y| ≤ p * y
      (∀ u, ∑ k, w u k = (D u).card) ∧
      (∀ u, near (D u).card m) ∧
      (∀ u k, (w u k : ℝ) ≤ (μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)) ∧
      (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
      (∀ u, ∀ y ∈ D u,
        near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
      (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
        near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)) ∧
      (∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ)) ∧
      (∀ k, (∑ u, (w u k : ℝ)) ≤ p * (n : ℝ) / μ) ∧
      (∀ k, ∀ y ∈ A k,
        (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ)) :
    ∃ g : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  exact _root_.FleetH2Completion.finite_h2 n μ p hn hμ hμOne hp hsize hlog C host D A hsource

theorem original_h2_guard :
∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∃ q > (0 : ℝ), ∀ p ∈ Set.Ioo 0 q,
  ∃ d > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  let S := Set.Icc 2 n
  ∀ (C : (k : S) → Set (Fin k)) (host : (k : S) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : S → Finset (Fin n)),
    let w (u : Fin n) (k : S) := Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
    (let m := p * n / 2
     let near (x y : ℝ) := |x - y| ≤ p * y
     (∀ u, ∑ k, w u k = (D u).card) ∧
     (∀ u, near (D u).card m) ∧
     (∀ u k, (w u k : ℝ) ≤ d * n / Real.log n) ∧
     (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
     (∀ u, ∀ y ∈ D u, near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
     (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
       near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)) ∧
     (∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * n) ∧
     (∀ k, (∑ u, (w u k : ℝ)) ≤ p * n / μ) ∧
     (∀ k, ∀ y ∈ A k, (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * n / μ)) →
    ∃ g : (k : S) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  exact _root_.FleetH2Completion.h2_matching_exists

end FleetH2CompletionGuard
end
