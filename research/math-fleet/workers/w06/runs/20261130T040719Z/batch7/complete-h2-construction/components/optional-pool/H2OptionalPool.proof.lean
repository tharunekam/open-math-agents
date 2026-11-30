 := by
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
