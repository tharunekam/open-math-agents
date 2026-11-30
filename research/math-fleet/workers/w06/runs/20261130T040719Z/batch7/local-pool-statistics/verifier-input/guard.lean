/-! UNCOMPILED literal original-statement guard for the residual relation composition. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetResidualPoolGuard

theorem exists_matching_pool_of_labelled_residual_bounds_guard
    {X Y Label : Type*} [Fintype X] [Fintype Y]
    (label : X → Label) (R R' : X → Y → Prop)
    (μ p m W : ℝ) (hμ : 0 < μ) (hμOne : μ ≤ 1)
    (hp : 0 ≤ p) (hm : 0 < m) (hW : 0 ≤ W)
    (hpSmall : p ≤ μ / 4096)
    (hWsmall : W ≤ μ ^ 3 * m / 16384) (hsize : 16 ≤ μ * m)
    (bal : Fintype.card X = Fintype.card Y)
    (hcard : (1 - p) * m ≤ (Fintype.card Y : ℝ) ∧
      (Fintype.card Y : ℝ) ≤ (1 + p) * m)
    (hcap : ∀ k, (((Finset.univ : Finset X).filter
      fun x => label x = k).card : ℝ) ≤ W)
    (hrow : ∀ x, (1 - p) * μ * m ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) ∧
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) ≤
        (1 + p) * μ * m)
    (hcol : ∀ y, (1 - p) * μ * m ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hdiff : ∀ x x', label x ≠ label x' →
      (((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (1 + p) * μ ^ 2 * m)
    (hsub : ∀ x y, R' x y → R x y)
    (hrowLoss : ∀ x, (((Finset.univ : Finset Y).filter
      fun y => R x y ∧ ¬ R' x y).card : ℝ) ≤ μ ^ 2 * m / 128)
    (hcolLoss : ∀ y, (((Finset.univ : Finset X).filter
      fun x => R x y ∧ ¬ R' x y).card : ℝ) ≤ μ ^ 2 * m / 128) :
    ∃ P : Finset (X ≃ Y),
      P.card = ⌈μ * m / 2⌉₊ ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R' x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (⌈μ * m / 2⌉₊ : ℝ) := by
  exact _root_.FleetResidualPool.exists_matching_pool_of_labelled_residual_bounds
    label R R' μ p m W hμ hμOne hp hm hW hpSmall hWsmall hsize
    bal hcard hcap hrow hcol hdiff hsub hrowLoss hcolLoss

end FleetResidualPoolGuard

end



/-! UNCOMPILED literal guards for source-specific allowed-incidence counts. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetAllowedIncidenceGuard

theorem row_card_eq_intersection_guard {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A : K → Finset V) (x : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x)).card = (D ∩ A (label x)).card := by
  exact _root_.FleetAllowedIncidence.row_card_eq_intersection label D A x

theorem codegree_card_eq_intersection_guard {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A : K → Finset V) (x x' : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x) ∧ y.val ∈ A (label x')).card =
        (D ∩ A (label x) ∩ A (label x')).card := by
  exact _root_.FleetAllowedIncidence.codegree_card_eq_intersection label D A x x'

theorem column_card_eq_sum_label_fibers_guard {X K V : Type*}
    [Fintype X] [Fintype K]
    (label : X → K) (D : Finset V) (A : K → Finset V)
    (y : {y : V // y ∈ D}) :
    (((Finset.univ : Finset X).filter fun x => y.val ∈ A (label x)).card : ℝ) =
      ∑ k, if y.val ∈ A k then
        (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
  exact _root_.FleetAllowedIncidence.column_card_eq_sum_label_fibers label D A y

theorem lost_row_card_eq_intersection_guard {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A used : K → Finset V) (x : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x) ∧
        ¬ (y.val ∈ A (label x) ∧ y.val ∉ used (label x))).card =
      (D ∩ A (label x) ∩ used (label x)).card := by
  exact _root_.FleetAllowedIncidence.lost_row_card_eq_intersection label D A used x

theorem lost_column_card_eq_sum_label_fibers_guard {X K V : Type*}
    [Fintype X] [Fintype K]
    (label : X → K) (D : Finset V) (A used : K → Finset V)
    (y : {y : V // y ∈ D}) :
    (((Finset.univ : Finset X).filter
      fun x => y.val ∈ A (label x) ∧
        ¬ (y.val ∈ A (label x) ∧ y.val ∉ used (label x))).card : ℝ) =
      ∑ k, if y.val ∈ A k ∧ y.val ∈ used k then
        (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
  exact _root_.FleetAllowedIncidence.lost_column_card_eq_sum_label_fibers label D A used y

theorem h2_host_fiber_counts_and_positive_guard (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n) :
    (∀ (u : Fin n) (k : Set.Icc 2 n),
      ((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter fun t => t.val.1 = k).card =
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}) ∧
    (∀ (u : Fin n)
      (t : {token : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
        host token.1 token.2 = u}),
      0 < Nat.card
        {x : {v : Fin t.val.1 // v ∉ C t.val.1} // host t.val.1 x = u}) := by
  exact _root_.FleetAllowedIncidence.h2_host_fiber_counts_and_positive n C host

end FleetAllowedIncidenceGuard

end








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

