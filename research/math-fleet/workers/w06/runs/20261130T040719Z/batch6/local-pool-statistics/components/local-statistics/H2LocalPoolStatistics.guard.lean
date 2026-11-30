/-! Literal original-domain guards for the two uncompiled H2 local pool statistics. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2LocalStatisticsGuard

theorem row_pool_statistics_guard (n : ℕ) (μ p W : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u v : Fin n) (k : Set.Icc 2 n)
    (P : Finset
      ({t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u} ≃ {y : Fin n // y ∈ D u}))
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hcard : P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊)
    (hsparse : ∀ t y, (P.filter fun f => f t = y).card ≤ 1)
    (hcap : ∀ (a : Fin n) (l : Set.Icc 2 n),
      (Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a} : ℝ) ≤ W) :
    (∀ f ∈ P,
      0 ≤ (((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u}).filter
            fun t => t.val.1 = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ∧
      (((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u}).filter
            fun t => t.val.1 = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤ W) ∧
    (∑ f ∈ P, (((Finset.univ : Finset
      {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host t.1 t.2 = u}).filter
          fun t => t.val.1 = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ)) ≤
      (P.card : ℝ) * ((4 / (μ * p * (n : ℝ))) *
        (Nat.card {x : {z : Fin k // z ∉ C k} // host k x = u} : ℝ) *
        ((D u ∩ D v).card : ℝ)) := by
  exact _root_.FleetH2LocalStatistics.row_pool_statistics
    n μ p W C host D A u v k P hsize hcard hsparse hcap

theorem column_pool_statistics_guard (n : ℕ) (μ p W : ℝ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u v : Fin n) (y : Fin n)
    (P : Finset
      ({t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
          host t.1 t.2 = u} ≃ {z : Fin n // z ∈ D u}))
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hcard : P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊)
    (hsparse : ∀ t z, (P.filter fun f => f t = z).card ≤ 1)
    (hlegal : ∀ f ∈ P, ∀ t, (f t).val ∈ A t.val.1)
    (hW : 0 ≤ W)
    (hcap : ∀ (a : Fin n) (l : Set.Icc 2 n),
      (Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a} : ℝ) ≤ W) :
    let w (a : Fin n) (l : Set.Icc 2 n) :=
      Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a}
    (∀ f ∈ P,
      0 ≤ (∑ t : {token : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host token.1 token.2 = u},
          if (f t).val = y then (w v t.val.1 : ℝ) else 0) ∧
      (∑ t : {token : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host token.1 token.2 = u},
          if (f t).val = y then (w v t.val.1 : ℝ) else 0) ≤ W) ∧
    (∑ f ∈ P, ∑ t :
      {token : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
        host token.1 token.2 = u},
          if (f t).val = y then (w v t.val.1 : ℝ) else 0) ≤
      (P.card : ℝ) *
        (if y ∈ D u then (4 / (μ * p * (n : ℝ))) *
          (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
        else 0) := by
  exact _root_.FleetH2LocalStatistics.column_pool_statistics
    n μ p W C host D A u v y P hsize hcard hsparse hlegal hW hcap

end FleetH2LocalStatisticsGuard

end

#print axioms FleetH2LocalStatistics.row_pool_statistics
#print axioms FleetH2LocalStatisticsGuard.row_pool_statistics_guard
#print axioms FleetH2LocalStatistics.column_pool_statistics
#print axioms FleetH2LocalStatisticsGuard.column_pool_statistics_guard
