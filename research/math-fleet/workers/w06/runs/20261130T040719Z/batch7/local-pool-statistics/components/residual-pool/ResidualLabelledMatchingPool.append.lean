/-!
UNCOMPILED composition from a labelled initial relation and bounded residual
deletions to an actual matching pool. Append after FleetIncidence,
FleetVarianceCuts, FleetH2Parameters, and FleetFactorCuts dependencies.
The original relation R is fixed; all second moments are computed in R.
Only the explicit lost-edge bounds depend on the residual relation R'.
This is not an instantiation of the full H2 leaf/history statement.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetResidualPool

private theorem sum_indicator_eq_card {X : Type*}
    (S : Finset X) (P : X → Prop) [DecidablePred P] :
    (∑ x ∈ S, if P x then (1 : ℝ) else 0) =
      ((S.filter P).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem filter_card_split_loss {X : Type*}
    (S : Finset X) (P Q : X → Prop) [DecidablePred P] [DecidablePred Q]
    (hsub : ∀ x, Q x → P x) :
    ((S.filter P).card : ℝ) = ((S.filter Q).card : ℝ) +
      ((S.filter fun x => P x ∧ ¬ Q x).card : ℝ) := by
  classical
  calc
    ((S.filter P).card : ℝ) =
        ∑ x ∈ S, if P x then (1 : ℝ) else 0 :=
      (sum_indicator_eq_card S P).symm
    _ = ∑ x ∈ S, ((if Q x then (1 : ℝ) else 0) +
        (if P x ∧ ¬ Q x then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hQ : Q x
      · simp [hQ, hsub x hQ]
      · by_cases hP : P x <;> simp [hP, hQ]
    _ = ((S.filter Q).card : ℝ) +
        ((S.filter fun x => P x ∧ ¬ Q x).card : ℝ) := by
      rw [Finset.sum_add_distrib, sum_indicator_eq_card, sum_indicator_eq_card]

private theorem restricted_loss_bound {X : Type*} [Fintype X]
    (S : Finset X) (P Q : X → Prop) [DecidablePred P] [DecidablePred Q]
    (hsub : ∀ x, Q x → P x) (B : ℝ)
    (hloss : (((Finset.univ : Finset X).filter
      fun x => P x ∧ ¬ Q x).card : ℝ) ≤ B) :
    ((S.filter P).card : ℝ) - B ≤ ((S.filter Q).card : ℝ) := by
  classical
  have hsubset : (S.filter fun x => P x ∧ ¬ Q x) ⊆
      ((Finset.univ : Finset X).filter fun x => P x ∧ ¬ Q x) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hmono : ((S.filter fun x => P x ∧ ¬ Q x).card : ℝ) ≤
      (((Finset.univ : Finset X).filter fun x => P x ∧ ¬ Q x).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  have hsplit := filter_card_split_loss S P Q hsub
  linarith only [hsplit, hmono, hloss]

private theorem rectangle_column_sum_eq_card {X Y : Type*}
    (S : Finset X) (T : Finset Y) (R : X → Y → Prop) [DecidableRel R] :
    (∑ y ∈ T, ((S.filter fun x => R x y).card : ℝ)) =
      (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ) := by
  classical
  calc
    (∑ y ∈ T, ((S.filter fun x => R x y).card : ℝ)) =
        ∑ y ∈ T, ∑ x ∈ S, if R x y then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      exact (sum_indicator_eq_card S (fun x => R x y)).symm
    _ = ∑ x ∈ S, ∑ y ∈ T, if R x y then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ pair ∈ S.product T,
        if R pair.1 pair.2 then (1 : ℝ) else 0 := by
      rw [Finset.product_eq_sprod, Finset.sum_product]
    _ = (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ) :=
      sum_indicator_eq_card (S.product T) (fun pair => R pair.1 pair.2)

/-- A labelled initial relation with the H2 degree/codegree bounds retains
a uniform finite matching pool after row and column losses at most mu^2*m/128.
All assumptions and the natural ceiling pool size are written literally. -/
theorem exists_matching_pool_of_labelled_residual_bounds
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
  classical
  let degree : ℕ := ⌈μ * m / 2⌉₊
  obtain ⟨hdegreePos, hdegreeLower, hdegreeUpper⟩ :=
    FleetH2Parameters.natural_ceil_pool_bounds μ m hsize
  have hk : 0 < degree := hdegreePos
  have hkUpper : (degree : ℝ) ≤ 9 * μ * m / 16 := hdegreeUpper
  have hpEighth : p ≤ (1 / 8 : ℝ) := by nlinarith only [hpSmall, hμOne]
  have hpOne : p ≤ 1 := by linarith only [hpEighth]
  have hμm : 0 ≤ μ * m := by positivity
  have hNlower : (1 - p) * m ≤ (Fintype.card X : ℝ) := by
    simpa only [bal] using hcard.1
  have hNseven : (7 / 8 : ℝ) * m ≤ (Fintype.card X : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hpEighth hm.le
    nlinarith only [h, hNlower]
  have hNpos : 0 < (Fintype.card X : ℝ) :=
    lt_of_lt_of_le (by positivity) hNseven
  have hNnat : 0 < Fintype.card X := by exact_mod_cast hNpos
  have hUniv : 0 < (Finset.univ : Finset X).card := by
    simpa only [Finset.card_univ] using hNnat
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hUniv
  letI : Nonempty X := ⟨x0⟩

  -- Numerical capacity bounds are kept inside this substantive composition.
  have hpTerm : p * μ * m ≤ μ * m / 8 := by
    have h := mul_le_mul_of_nonneg_right hpEighth hμm
    nlinarith only [h]
  have hmuTerm : μ ^ 2 * m / 128 ≤ μ * m / 128 := by
    have h := mul_le_mul_of_nonneg_right hμOne hμm
    nlinarith only [h]
  have hresidualMargin : 111 * μ * m / 128 ≤
      (1 - p) * μ * m - μ ^ 2 * m / 128 := by
    nlinarith only [hpTerm, hmuTerm]
  have hdegreeMargin : (degree : ℝ) + μ * m / 8 ≤ 111 * μ * m / 128 := by
    nlinarith only [hkUpper, hμm]
  have hdegreeAllowance : (degree : ℝ) + μ * m / 8 ≤
      (1 - p) * μ * m - μ ^ 2 * m / 128 :=
    hdegreeMargin.trans hresidualMargin
  have hdegreeDensity : (degree : ℝ) ≤
      (13 * μ / 16) * (Fintype.card X : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hNseven
      (show 0 ≤ 13 * μ / 16 by positivity)
    nlinarith only [hkUpper, h, hμm]

  have rowAfter (x : X) : (degree : ℝ) + μ * m / 8 ≤
      (((Finset.univ : Finset Y).filter fun y => R' x y).card : ℝ) := by
    have hkeep := restricted_loss_bound (Finset.univ : Finset Y)
      (R x) (R' x) (hsub x) (μ ^ 2 * m / 128) (hrowLoss x)
    nlinarith only [hdegreeAllowance, (hrow x).1, hkeep]
  have colAfter (y : Y) : (degree : ℝ) + μ * m / 8 ≤
      (((Finset.univ : Finset X).filter fun x => R' x y).card : ℝ) := by
    have hkeep := restricted_loss_bound (Finset.univ : Finset X)
      (fun x => R x y) (fun x => R' x y) (fun x => hsub x y)
      (μ ^ 2 * m / 128) (hcolLoss y)
    nlinarith only [hdegreeAllowance, hcol y, hkeep]

  have allCodegree (x x' : X) :
      (((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (1 + p) * μ * m := by
    have hsubset : ((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y) ⊆
        ((Finset.univ : Finset Y).filter fun y => R x y) := by
      intro y hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
    have hmono :
        (((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    exact hmono.trans (hrow x).2
  have subsetFiber (S : Finset X) (k : Label) :
      ((S.filter fun x => label x = k).card : ℝ) ≤ W := by
    have hsubset : (S.filter fun x => label x = k) ⊆
        ((Finset.univ : Finset X).filter fun x => label x = k) := by
      intro x hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    have hmono : ((S.filter fun x => label x = k).card : ℝ) ≤
        (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubset
    exact hmono.trans (hcap k)

  have largeAfter : ∀ S : Finset X, ∀ T : Finset Y,
      μ * m / 8 < (S.card : ℝ) → μ * m / 8 < (T.card : ℝ) →
      (degree : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R' pair.1 pair.2).card : ℝ) := by
    intro S T hS hT
    have hvariance := FleetIncidence.incidence_second_moment_bound
      S (Finset.univ : Finset Y) label R μ p m W hμ.le hp hm.le
      (subsetFiber S)
      (by simpa only [Finset.card_univ] using hcard.2)
      (fun x _ => (hrow x).1)
      (fun x _ x' _ hne => hdiff x x' hne)
      (fun x _ x' _ => allCodegree x x')
    have hkeep (y : Y) :
        ((S.filter fun x => R x y).card : ℝ) - μ ^ 2 * m / 128 ≤
          ((S.filter fun x => R' x y).card : ℝ) :=
      restricted_loss_bound S (fun x => R x y) (fun x => R' x y)
        (fun x => hsub x y) (μ ^ 2 * m / 128) (hcolLoss y)
    have hcutSum := FleetVarianceCuts.large_cut_after_bounded_deletion
      (Finset.univ : Finset Y) T (Finset.subset_univ T)
      (fun y => ((S.filter fun x => R x y).card : ℝ))
      (fun y => ((S.filter fun x => R' x y).card : ℝ))
      μ p m W (S.card : ℝ) hμ.le hp hm.le hW hpSmall hpOne hWsmall
      hS.le hT.le hvariance (fun y _ => hkeep y)
    have hrectangle :
        (13 * μ / 16) * (S.card : ℝ) * (T.card : ℝ) ≤
          (((S.product T).filter fun pair => R' pair.1 pair.2).card : ℝ) := by
      calc
        (13 * μ / 16) * (S.card : ℝ) * (T.card : ℝ) ≤
            ∑ y ∈ T, ((S.filter fun x => R' x y).card : ℝ) := hcutSum
        _ = (((S.product T).filter fun pair => R' pair.1 pair.2).card : ℝ) :=
          rectangle_column_sum_eq_card S T R'
    calc
      (degree : ℝ) * (S.card : ℝ) * (T.card : ℝ) =
          (degree : ℝ) * ((S.card : ℝ) * (T.card : ℝ)) := by ring
      _ ≤ ((13 * μ / 16) * (Fintype.card X : ℝ)) *
          ((S.card : ℝ) * (T.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hdegreeDensity (by positivity)
      _ = (Fintype.card X : ℝ) *
          ((13 * μ / 16) * (S.card : ℝ) * (T.card : ℝ)) := by ring
      _ ≤ (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R' pair.1 pair.2).card : ℝ) :=
        mul_le_mul_of_nonneg_left hrectangle (by positivity)

  simpa only [degree] using
    (FleetFactorCuts.exists_matching_pool_of_min_degree_and_large_cut
      R' degree hk (μ * m / 8) bal rowAfter colAfter largeAfter)

end FleetResidualPool

end
