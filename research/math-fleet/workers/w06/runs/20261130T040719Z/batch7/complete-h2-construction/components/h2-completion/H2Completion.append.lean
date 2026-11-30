/-!
End-to-end H2 construction on the original omitted-leaf domains.
This is a complete proof attempt, pending independent review and compilation.
The local pools are constructed from bounded partial histories; no completed
assignment or availability conclusion is assumed in either public theorem.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Classical

namespace FleetH2Completion

/-- The finite H2 conclusion with explicit numerical choices. All nine
combinatorial premises are the original premises on the actual leaf fibers. -/
theorem finite_h2 (n : ℕ) (μ p : ℝ)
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
  classical
  let Token := Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}
  let History := Token → Option (Fin n)
  let tokHost : Token → Fin n := fun x => host x.1 x.2
  let label : Token → Set.Icc 2 n := fun x => x.1
  let w (u : Fin n) (k : Set.Icc 2 n) :=
    Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
  let admissible : Token → Fin n → Prop := fun x y => y ∈ D (tokHost x) ∩ A (label x)
  let W : ℝ := (μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)
  let Test := FleetH2Construction.Test n
  let L : History → Test → ℝ := FleetH2Construction.load D A w tokHost label
  let Cr : ℕ → Test → ℝ := FleetH2Construction.credit μ p D A w
  obtain ⟨hbalance, hD, hcap, hrow, hcolumn, hcodegree, hoverlap, hmass, hincoming⟩ := hsource
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hparameters := (FleetH2Parameters.parameter_choices μ hμ hμOne).2 p hp
  have hWbounds := FleetH2Parameters.increment_scale_bounds μ p (n : ℝ) hμ hp.1 hnR hlog
  have hW : 0 < W := hWbounds.1
  have hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) else 0) ≤
        (1 + p) * μ * (p * (n : ℝ) / 2) := by
    intro v y hy
    have hh := (abs_le.mp (hcolumn v y hy)).2
    change (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) else 0) -
      μ * (p * (n : ℝ) / 2) ≤ p * (μ * (p * (n : ℝ) / 2)) at hh
    nlinarith only [hh]
  have hcredit := FleetH2Construction.credit_allowance_bounds μ p D A w
    hμ hp.1 hnR hμOne hparameters.2.2.2 hoverlap hmass hincoming hdegree
  have hinit : FleetPotential.potential (univ : Finset Test) W
      (L (fun _ => none)) (Cr 0) = (Fintype.card Test : ℝ) :=
    (FleetH2Construction.initial_accounting μ p W D A w tokHost label).2.2
  let Good (t : ℕ) (old : History) : Prop :=
    FleetConcreteHistorySchedule.ValidHistory tokHost label admissible t old ∧
      FleetPotential.potential (univ : Finset Test) W (L old) (Cr t) ≤
        (Fintype.card Test : ℝ)
  let PoolGood (u : Fin n) (old : History) (Q : Finset History) : Prop :=
    Q.Nonempty ∧
    (∀ choice ∈ Q,
      (∀ x, (∃ y, choice x = some y) ↔ tokHost x = u) ∧
      (∀ x, tokHost x ≠ u → choice x = none) ∧
      (∀ x y, choice x = some y → admissible x y) ∧
      (∀ x x' y, choice x = some y → choice x' = some y → x = x') ∧
      (∀ x x' y, tokHost x = u → label x = label x' →
        choice x = some y → old x' = some y → False)) ∧
    (∀ choice ∈ Q, ∀ test : Test,
      0 ≤ FleetH2Construction.increment D A w tokHost label u choice test ∧
        FleetH2Construction.increment D A w tokHost label u choice test ≤ W) ∧
    (∀ test : Test,
      (∑ choice ∈ Q, FleetH2Construction.increment D A w tokHost label u choice test) ≤
        (Q.card : ℝ) * FleetH2Construction.allowance μ p D A w u test)
  have hexists : ∀ t (ht : t < n) (old : History), Good t old →
      ∃ Q : Finset History, PoolGood (⟨t, ht⟩ : Fin n) old Q := by
    intro t ht old hgood
    let u : Fin n := ⟨t, ht⟩
    let used : Set.Icc 2 n → Finset (Fin n) :=
      FleetH2Construction.usedAt tokHost label old u
    have holdused : ∀ x y, old x = some y → y ∈ used (label x) := by
      intro x y hxy
      have hbefore : tokHost x < u := (hgood.1.1 x).mp ⟨y, hxy⟩
      change y ∈ univ.filter (fun z => ∃ x', label x' = label x ∧
        (if tokHost x' < u then old x' else none) = some z)
      exact mem_filter.mpr ⟨mem_univ _, x, rfl, by simpa only [if_pos hbefore] using hxy⟩
    have hloads := FleetH2TestBudget.loads_below_deletion_budget n μ p hn hμ hp.1 hp.2
      (L old) (Cr t) (fun test => (hcredit.2 t test).2)
      (by simpa only [FleetPotential.potential, W] using hgood.2)
    have hrowLoss : ∀ k, ((D u ∩ A k ∩ used k).card : ℝ) ≤
        μ ^ 2 * (p * (n : ℝ) / 2) / 128 := by
      intro k
      exact (hloads (Sum.inl (u, k))).le
    have hcolLoss : ∀ y ∈ D u,
        (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used k then (w u k : ℝ) else 0) ≤
          μ ^ 2 * (p * (n : ℝ) / 2) / 128 := by
      intro y hy
      simpa only [L, FleetH2Construction.load, if_pos hy] using
        (hloads (Sum.inr (u, y))).le
    obtain ⟨Q, hQcard, hQne, hQchoices, hQcap, hQmean⟩ :=
      FleetH2OptionalPool.exists_optional_pool n μ p (μ ^ 2 * p / 4096)
        C host D A hμ hμOne hp.1 hparameters.2.1 hW.le hWbounds.2 hsize
        ⟨hbalance, hD, hcap, hrow, hcolumn, hcodegree⟩ u used old holdused hrowLoss hcolLoss
    exact ⟨Q, hQne, hQchoices, hQcap, hQmean⟩
  let pool : ℕ → History → Finset History := fun t old =>
    if ht : t < n then
      if hg : Good t old then Classical.choose (hexists t ht old hg) else ∅
    else ∅
  have hselected : ∀ t (ht : t < n) (old : History), Good t old →
      PoolGood (⟨t, ht⟩ : Fin n) old (pool t old) := by
    intro t ht old hg
    simpa only [pool, dif_pos ht, dif_pos hg] using
      (Classical.choose_spec (hexists t ht old hg))
  let allowance : ℕ → History → Test → ℝ := fun t _ test =>
    if ht : t < n then FleetH2Construction.allowance μ p D A w (⟨t, ht⟩ : Fin n) test
      else 0
  let increment : ℕ → History → History → Test → ℝ := fun t _ choice test =>
    if ht : t < n then
      FleetH2Construction.increment D A w tokHost label (⟨t, ht⟩ : Fin n) choice test
    else 0
  have hchoices : ∀ t (ht : t < n) (old : History),
      FleetConcreteHistorySchedule.ValidHistory tokHost label admissible t old →
      ∀ choice ∈ pool t old,
      (∀ x, tokHost x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y) ∧
      (∀ x y, tokHost x = (⟨t, ht⟩ : Fin n) → choice x = some y → admissible x y) ∧
      (∀ x x' y, tokHost x = (⟨t, ht⟩ : Fin n) → tokHost x' = (⟨t, ht⟩ : Fin n) →
        choice x = some y → choice x' = some y → x = x') ∧
      (∀ x x' y, tokHost x = (⟨t, ht⟩ : Fin n) → label x = label x' →
        choice x = some y → old x' = some y → False) := by
    intro t ht old hvalid choice hchoice
    have hg : Good t old := by
      by_contra hnot
      have hempty : pool t old = ∅ := by simp only [pool, dif_pos ht, dif_neg hnot]
      rw [hempty] at hchoice
      exact not_mem_empty choice hchoice
    obtain ⟨hcover, hoff, hlegal, hinj, hfresh⟩ := (hselected t ht old hg).2.1 choice hchoice
    exact ⟨fun x hx => (hcover x).mpr hx,
      fun x y _ hxy => hlegal x y hxy,
      fun x x' y _ _ hxy hx'y => hinj x x' y hxy hx'y,
      hfresh⟩
  obtain ⟨histories, dest, hzero, hvalid, hpotential, hsteps, hterminal,
      hlegal, hguest, hhost⟩ :=
    FleetConcreteHistorySchedule.exists_concrete_history_schedule
      tokHost label admissible (univ : Finset Test) W hW
      (fun _ old => L old) (fun t _ => Cr t) pool allowance increment
      (by
        intro t ht old hold hpotential
        have hg : Good t old := ⟨hold, hpotential.trans_eq hinit⟩
        have hs := hselected t ht old hg
        refine ⟨hs.1, ?_, ?_, ?_⟩
        · intro test htest
          simpa only [allowance, dif_pos ht] using hcredit.1 (⟨t, ht⟩ : Fin n) test
        · intro choice hchoice test htest
          simpa only [increment, dif_pos ht] using hs.2.2.1 choice hchoice test
        · intro test htest
          simpa only [increment, allowance, dif_pos ht] using hs.2.2.2 test)
      hchoices
      (by
        intro t ht old hold choice hchoice
        have hfresh := (hchoices t ht old hold choice hchoice).2.2.2
        constructor
        · intro test htest
          simpa only [L, increment, dif_pos ht] using
            (FleetH2Construction.load_accounting_step D A w tokHost label
              admissible t ht old choice hold hfresh test)
        · intro test htest
          simpa only [Cr, allowance, dif_pos ht] using
            (FleetH2Construction.credit_accounting_step μ p D A w t ht test))
  apply FleetLeafTokens.h2_output_of_legal_schedule n C host D A dest
  · intro u x y hxy
    apply Subtype.ext
    exact hhost x.val y.val (x.property.trans y.property.symm) hxy
  · intro k x
    exact hlegal ⟨k, x⟩
  · intro k x y hbefore hxy
    have htokens : (⟨k, x⟩ : Token) = ⟨k, y⟩ := hguest ⟨k, x⟩ ⟨k, y⟩ rfl hxy
    have heq : host k x = host k y := congrArg tokHost htokens
    exact (ne_of_lt hbefore) heq

/-- The original H2 quantifiers, including one q for μ, one d for p, and
one eventual threshold before all actual choices of C, host, D and A. -/
theorem h2_matching_exists :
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
       (∀ k, ∀ y ∈ A k,
         (∑ u, if y ∈ D u then (w u k : ℝ) else 0) ≤ 10 * p ^ 2 * n / μ)) →
      ∃ g : (k : S) → {v : Fin k // v ∉ C k} ↪ Fin n,
        (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
        ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  intro μ hμ hμOne
  have hparameters := FleetH2Parameters.parameter_choices μ hμ hμOne
  refine ⟨μ ^ 4 / 65536, hparameters.1, ?_⟩
  intro p hp
  refine ⟨μ ^ 2 * p / 4096, (hparameters.2 p hp).1, ?_⟩
  filter_upwards [FleetH2Parameters.eventually_size_and_log_bounds μ p hμ hp.1] with n hn
  dsimp only
  intro C host D A hsource
  exact finite_h2 n μ p hn.1 hμ hμOne hp
    (by nlinarith only [hn.2.1]) hn.2.2 C host D A hsource

end FleetH2Completion
end
