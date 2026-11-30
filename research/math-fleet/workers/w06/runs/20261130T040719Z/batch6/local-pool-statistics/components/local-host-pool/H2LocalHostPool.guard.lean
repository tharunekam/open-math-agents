/-! UNCOMPILED literal original-domain guard for the direct H2 local host pool. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2LocalPoolGuard

theorem local_host_pool_guard (n : ℕ) (μ p d : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (hμ : 0 < μ) (hμOne : μ ≤ 1) (hp : 0 < p)
    (hpSmall : p ≤ μ / 4096)
    (hWsmall : d * (n : ℝ) / Real.log (n : ℝ) ≤
      μ ^ 3 * (p * (n : ℝ) / 2) / 16384)
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hsource :
      let w (u : Fin n) (k : Set.Icc 2 n) :=
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
      let m := p * (n : ℝ) / 2
      let near (x y : ℝ) := |x - y| ≤ p * y
      (∀ u, ∑ k, w u k = (D u).card) ∧
      (∀ u, near (D u).card m) ∧
      (∀ u k, (w u k : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ)) ∧
      (∀ u k, 0 < w u k → near ((D u ∩ A k).card) (μ * m)) ∧
      (∀ u, ∀ y ∈ D u,
        near (∑ k, if y ∈ A k then (w u k : ℝ) else 0) (μ * m)) ∧
      (∀ u k l, k ≠ l → 0 < w u k → 0 < w u l →
        near ((D u ∩ A k ∩ A l).card) (μ ^ 2 * m)))
    (u : Fin n) (used : Set.Icc 2 n → Finset (Fin n))
    (hrowLoss : ∀ k, ((D u ∩ A k ∩ used k).card : ℝ) ≤
      μ ^ 2 * (p * (n : ℝ) / 2) / 128)
    (hcolLoss : ∀ y ∈ D u,
      (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used k then
        (Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u} : ℝ) else 0) ≤
      μ ^ 2 * (p * (n : ℝ) / 2) / 128) :
    ∃ P : Finset
      ({t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
          host t.1 t.2 = u} ≃ {y : Fin n // y ∈ D u}),
      P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ t,
        (f t).val ∈ A t.val.1 ∧ (f t).val ∉ used t.val.1) ∧
      (∀ t y, (P.filter fun f => f t = y).card ≤ 1) ∧
      ∀ t y, ((P.filter fun f => f t = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ : ℝ) := by
  exact _root_.FleetH2LocalPool.local_host_pool
    n μ p d C host D A hμ hμOne hp hpSmall hWsmall hsize
    hsource u used hrowLoss hcolLoss

end FleetH2LocalPoolGuard

end

#print axioms FleetH2LocalPool.local_host_pool
#print axioms FleetH2LocalPoolGuard.local_host_pool_guard
