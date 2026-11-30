/-!
UNCOMPILED optional-pool availability composition for the actual H2 tokens.
Only the local matching-pool theorem, exact matching lift, actual pool statistics,
and concrete accountant definitions are used. No successful schedule is assumed.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2OptionalPool

private theorem chosen_at_eq_history {Token : Type*} {n : ℕ}
    (tokHost : Token → Fin n) (label : Token → Set.Icc 2 n)
    (u : Fin n) (choice : Token → Option (Fin n)) (k : Set.Icc 2 n) :
    FleetH2Construction.chosenAt tokHost label u choice k =
      FleetHostHistory.chosenDestinations tokHost label u choice k := by
  ext y
  simp only [FleetH2Construction.chosenAt, FleetHostHistory.chosenDestinations,
    Finset.mem_filter, Finset.mem_univ, true_and]

private theorem lifted_row_count {Token : Type*} [Fintype Token] {n : ℕ}
    (tokHost : Token → Fin n) (label : Token → Set.Icc 2 n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u v : Fin n) (k : Set.Icc 2 n)
    (f : {t : Token // tokHost t = u} ≃ {y : Fin n // y ∈ D u}) :
    ((D v ∩ A k ∩ FleetH2Construction.chosenAt tokHost label u
      (FleetMatchingLift.liftChoice tokHost u (D u) f) k).card : ℝ) =
      (((Finset.univ : Finset {t : Token // tokHost t = u}).filter
        fun t => label t.val = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) := by
  classical
  have h := FleetMatchingLift.chosen_intersection_card_eq_local_count
    tokHost label u (D u) f k (D v ∩ A k)
  have hnat : (D v ∩ A k ∩ FleetH2Construction.chosenAt tokHost label u
      (FleetMatchingLift.liftChoice tokHost u (D u) f) k).card =
      ((Finset.univ : Finset {t : Token // tokHost t = u}).filter
        fun t => label t.val = k ∧ (f t).val ∈ D v ∩ A k).card := by
    convert h using 1 <;>
      apply congrArg Finset.card <;>
      ext z <;>
      simp only [chosen_at_eq_history, Finset.mem_inter,
        Finset.mem_filter, Finset.mem_univ, true_and] <;>
      tauto
  exact_mod_cast hnat

private theorem lifted_column_sum {Token : Type*} [Fintype Token] {n : ℕ}
    (tokHost : Token → Fin n) (label : Token → Set.Icc 2 n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (u : Fin n) (y : Fin n) (weight : Set.Icc 2 n → ℝ)
    (f : {t : Token // tokHost t = u} ≃ {z : Fin n // z ∈ D u})
    (hlegal : ∀ t, (f t).val ∈ A (label t.val)) :
    (∑ k : Set.Icc 2 n, if y ∈ A k ∧
      y ∈ FleetH2Construction.chosenAt tokHost label u
        (FleetMatchingLift.liftChoice tokHost u (D u) f) k
      then weight k else 0) =
    ∑ t : {token : Token // tokHost token = u},
      if (f t).val = y then weight (label t.val) else 0 := by
  classical
  have h := FleetMatchingLift.weighted_chosen_indicator_eq_local_sum
    tokHost label u (D u) f y weight (fun k => y ∈ A k)
    (by
      intro t hty
      simpa only [hty] using hlegal t)
  simp only [chosen_at_eq_history]
  convert h using 1 <;>
    apply Finset.sum_congr rfl <;>
    intro z hz <;>
    split_ifs <;> rfl


theorem exists_optional_pool (n : ℕ) (μ p d : ℝ)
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
        0 ≤ FleetH2Construction.increment D A w tokHost label u choice test ∧
        FleetH2Construction.increment D A w tokHost label u choice test ≤
          d * (n : ℝ) / Real.log (n : ℝ)) ∧
      ∀ test : (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n),
        (∑ choice ∈ Q, FleetH2Construction.increment D A w tokHost label u choice test) ≤
          (Q.card : ℝ) * FleetH2Construction.allowance μ p D A w u test := by
  dsimp only
  let Token := Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}
  let tokHost : Token → Fin n := fun t => host t.1 t.2
  let label : Token → Set.Icc 2 n := fun t => t.1
  let X := {t : Token // tokHost t = u}
  let Y := {y : Fin n // y ∈ D u}
  let w (v : Fin n) (k : Set.Icc 2 n) :=
    Nat.card {x : {z : Fin k // z ∉ C k} // host k x = v}
  let W : ℝ := d * (n : ℝ) / Real.log (n : ℝ)
  have hcap : ∀ (a : Fin n) (k : Set.Icc 2 n),
      (Nat.card {x : {z : Fin k // z ∉ C k} // host k x = a} : ℝ) ≤ W :=
    hsource.2.2.1
  obtain ⟨P, hPcard, hPne, hlegal, hsparse, hfrequency⟩ :=
    FleetH2LocalPool.local_host_pool n μ p d C host D A
      hμ hμOne hp hpSmall hWsmall hsize hsource u used hrowLoss hcolLoss
  let lift : (X ≃ Y) → Token → Option (Fin n) :=
    FleetMatchingLift.liftChoice tokHost u (D u)
  let Q : Finset (Token → Option (Fin n)) := P.image lift
  have hops := FleetMatchingLift.h2_lift_pool_operations n C host D A used u P hlegal
  have hQcard : Q.card = P.card := hops.1
  have hQne : Q.Nonempty := hops.2.1.mpr hPne
  have hlegalOnly : ∀ f ∈ P, ∀ t, (f t).val ∈ A t.val.1 := by
    intro f hf t
    exact (hlegal f hf t).1

  have hrow (f : X ≃ Y) (v : Fin n) (k : Set.Icc 2 n) :
      FleetH2Construction.increment D A w tokHost label u (lift f) (Sum.inl (v, k)) =
        if u < v then
          (((Finset.univ : Finset X).filter
            fun t => label t.val = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ)
        else 0 := by
    by_cases huv : u < v
    · simpa only [FleetH2Construction.increment, if_pos huv, lift] using
        lifted_row_count tokHost label D A u v k f
    · simp only [FleetH2Construction.increment, if_neg huv]
  have hcolumn (f : X ≃ Y) (hf : f ∈ P) (v y : Fin n) :
      FleetH2Construction.increment D A w tokHost label u (lift f) (Sum.inr (v, y)) =
        if u < v ∧ y ∈ D v then
          (∑ t : X, if (f t).val = y then (w v (label t.val) : ℝ) else 0)
        else 0 := by
    by_cases hmask : u < v ∧ y ∈ D v
    · simpa only [FleetH2Construction.increment, if_pos hmask, lift] using
        lifted_column_sum tokHost label D A u y (fun k => (w v k : ℝ)) f
          (hlegalOnly f hf)
    · simp only [FleetH2Construction.increment, if_neg hmask]
  have htransport (test : (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)) :
      (∑ choice ∈ Q, FleetH2Construction.increment D A w tokHost label u choice test) =
        ∑ f ∈ P, FleetH2Construction.increment D A w tokHost label u (lift f) test :=
    hops.2.2.2 (fun choice =>
      FleetH2Construction.increment D A w tokHost label u choice test)

  refine ⟨Q, hQcard.trans hPcard, hQne, ?_, ?_, ?_⟩
  · intro choice hchoice
    have hc := hops.2.2.1 choice hchoice
    refine ⟨hc.1, hc.2.1, ?_, hc.2.2.2, ?_⟩
    · intro t y hty
      have ht : tokHost t = u := (hc.1 t).mp ⟨y, hty⟩
      have hy := hc.2.2.1 t y hty
      apply Finset.mem_inter.mpr
      exact ⟨by simpa only [ht] using hy.1, hy.2.1⟩
    · intro t t' y htu hlabel hty hold
      have hnot : y ∉ used (label t) := (hc.2.2.1 t y hty).2.2
      have hyused : y ∈ used (label t') := holdused t' y hold
      rw [← hlabel] at hyused
      exact hnot hyused
  · intro choice hchoice test
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hchoice
    cases test with
    | inl vk =>
      rcases vk with ⟨v, k⟩
      have hr := FleetH2LocalStatistics.row_pool_statistics
        n μ p W C host D A u v k P hsize hPcard hsparse hcap
      by_cases huv : u < v
      · simpa only [hrow f v k, if_pos huv, Finset.filter_congr_decidable] using hr.1 f hf
      · constructor
        · simp only [hrow f v k, if_neg huv, le_refl]
        · simpa only [hrow f v k, if_neg huv] using hW
    | inr vy =>
      rcases vy with ⟨v, y⟩
      have hc := FleetH2LocalStatistics.column_pool_statistics
        n μ p W C host D A u v y P hsize hPcard hsparse hlegalOnly hW hcap
      by_cases hmask : u < v ∧ y ∈ D v
      · simpa only [hcolumn f hf v y, if_pos hmask] using hc.1 f hf
      · constructor
        · simp only [hcolumn f hf v y, if_neg hmask, le_refl]
        · simpa only [hcolumn f hf v y, if_neg hmask] using hW
  · intro test
    rw [htransport test, hQcard]
    cases test with
    | inl vk =>
      rcases vk with ⟨v, k⟩
      have hr := FleetH2LocalStatistics.row_pool_statistics
        n μ p W C host D A u v k P hsize hPcard hsparse hcap
      have hsum :
          (∑ f ∈ P, FleetH2Construction.increment D A w tokHost label u
            (lift f) (Sum.inl (v, k))) =
          ∑ f ∈ P, (if u < v then
            (((Finset.univ : Finset X).filter
              fun t => label t.val = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ)
            else 0) := by
        apply Finset.sum_congr rfl
        intro f hf
        exact hrow f v k
      rw [hsum]
      by_cases huv : u < v
      · simpa only [if_pos huv, FleetH2Construction.allowance,
          Finset.filter_congr_decidable] using hr.2
      · simp only [if_neg huv, Finset.sum_const_zero,
          FleetH2Construction.allowance, mul_zero, le_refl]
    | inr vy =>
      rcases vy with ⟨v, y⟩
      have hc := FleetH2LocalStatistics.column_pool_statistics
        n μ p W C host D A u v y P hsize hPcard hsparse hlegalOnly hW hcap
      have hsum :
          (∑ f ∈ P, FleetH2Construction.increment D A w tokHost label u
            (lift f) (Sum.inr (v, y))) =
          ∑ f ∈ P, (if u < v ∧ y ∈ D v then
            (∑ t : X, if (f t).val = y then (w v (label t.val) : ℝ) else 0)
            else 0) := by
        apply Finset.sum_congr rfl
        intro f hf
        exact hcolumn f hf v y
      rw [hsum]
      by_cases hmask : u < v ∧ y ∈ D v
      · simpa only [if_pos hmask, FleetH2Construction.allowance,
          hmask.1, hmask.2, true_and] using hc.2
      · have hmask' : ¬ (u < v ∧ y ∈ D v ∧ y ∈ D u) := by
          intro h
          exact hmask ⟨h.1, h.2.1⟩
        simp only [if_neg hmask, Finset.sum_const_zero,
          FleetH2Construction.allowance, if_neg hmask', mul_zero, le_refl]

end FleetH2OptionalPool

end
