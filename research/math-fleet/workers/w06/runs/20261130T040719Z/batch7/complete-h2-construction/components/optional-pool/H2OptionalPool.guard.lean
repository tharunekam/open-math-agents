/-! UNCOMPILED original-domain guard. Every increment/allowance and chosen-set
definition is expanded literally; the original Nat.card weights remain explicit. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2OptionalPoolGuard

theorem exists_optional_pool_guard (n : ℕ) (μ p d : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (hμ : 0 < μ) (hμOne : μ ≤ 1) (hp : 0 < p)
    (hpSmall : p ≤ μ / 4096)
    (hW : 0 ≤ d * (n : ℝ) / Real.log (n : ℝ))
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
    (old : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Option (Fin n))
    (holdused : ∀ x y, old x = some y → y ∈ used x.1)
    (hrowLoss : ∀ k, ((D u ∩ A k ∩ used k).card : ℝ) ≤
      μ ^ 2 * (p * (n : ℝ) / 2) / 128)
    (hcolLoss : ∀ y ∈ D u,
      (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used k then
        (Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u} : ℝ) else 0) ≤
      μ ^ 2 * (p * (n : ℝ) / 2) / 128) :
    let w (v : Fin n) (k : Set.Icc 2 n) :=
      Nat.card {x : {z : Fin k // z ∉ C k} // host k x = v}
    let tokHost : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n :=
      fun t => host t.1 t.2
    let label : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Set.Icc 2 n :=
      fun t => t.1
    ∃ Q : Finset ((Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Option (Fin n)),
      Q.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊ ∧ Q.Nonempty ∧
      (∀ choice ∈ Q,
        (∀ t, (∃ y, choice t = some y) ↔ tokHost t = u) ∧
        (∀ t, tokHost t ≠ u → choice t = none) ∧
        (∀ t y, choice t = some y → y ∈ D (tokHost t) ∩ A (label t)) ∧
        (∀ t t' y, choice t = some y → choice t' = some y → t = t') ∧
        (∀ t t' y, tokHost t = u → label t = label t' →
          choice t = some y → old t' = some y → False)) ∧
      (∀ choice ∈ Q, ∀ test : (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n),
        0 ≤ (match test with
          | Sum.inl (v, k) => if u < v then
              ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x,
                label x = k ∧ tokHost x = u ∧ choice x = some y)).card : ℝ)
            else 0
          | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧
                y ∈ (Finset.univ.filter fun z => ∃ x,
                  label x = k ∧ tokHost x = u ∧ choice x = some z)
                then (w v k : ℝ) else 0
            else 0) ∧
        (match test with
          | Sum.inl (v, k) => if u < v then
              ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x,
                label x = k ∧ tokHost x = u ∧ choice x = some y)).card : ℝ)
            else 0
          | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧
                y ∈ (Finset.univ.filter fun z => ∃ x,
                  label x = k ∧ tokHost x = u ∧ choice x = some z)
                then (w v k : ℝ) else 0
            else 0) ≤
          d * (n : ℝ) / Real.log (n : ℝ)) ∧
      ∀ test : (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n),
        (∑ choice ∈ Q, (match test with
          | Sum.inl (v, k) => if u < v then
              ((D v ∩ A k ∩ (Finset.univ.filter fun y => ∃ x,
                label x = k ∧ tokHost x = u ∧ choice x = some y)).card : ℝ)
            else 0
          | Sum.inr (v, y) => if u < v ∧ y ∈ D v then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧
                y ∈ (Finset.univ.filter fun z => ∃ x,
                  label x = k ∧ tokHost x = u ∧ choice x = some z)
                then (w v k : ℝ) else 0
            else 0)) ≤
          (Q.card : ℝ) * (match test with
            | Sum.inl (v, k) => if u < v then
                (4 / (μ * p * (n : ℝ))) * (w u k : ℝ) * ((D u ∩ D v).card : ℝ)
              else 0
            | Sum.inr (v, y) => if u < v ∧ y ∈ D v ∧ y ∈ D u then
                (4 / (μ * p * (n : ℝ))) *
                  (∑ k : Set.Icc 2 n,
                    if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
              else 0) := by
  have h := _root_.FleetH2OptionalPool.exists_optional_pool
    n μ p d C host D A hμ hμOne hp hpSmall hW hWsmall hsize hsource
    u used old holdused hrowLoss hcolLoss
  simpa only [FleetH2Construction.increment, FleetH2Construction.chosenAt,
    FleetH2Construction.allowance, Finset.filter_congr_decidable] using h

end FleetH2OptionalPoolGuard

#print axioms FleetH2OptionalPool.exists_optional_pool
#print axioms FleetH2OptionalPoolGuard.exists_optional_pool_guard

end
