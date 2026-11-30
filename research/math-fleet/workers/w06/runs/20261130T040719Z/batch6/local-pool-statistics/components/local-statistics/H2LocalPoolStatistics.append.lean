/-!
UNCOMPILED actual-domain statistics for a local H2 bijection pool.
The two public statements use the original omitted-leaf Sigma type and
Nat.card weights. They do not assume a completed history or schedule.
Chronological and prospective-host masks belong to the outer accounting.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2LocalStatistics

private theorem pool_card_and_reciprocal {Z : Type*}
    (P : Finset Z) (n : ℕ) (μ p : ℝ)
    (hsize : 16 ≤ μ * (p * (n : ℝ) / 2))
    (hcard : P.card = ⌈μ * (p * (n : ℝ) / 2) / 2⌉₊) :
    P.Nonempty ∧ 0 ≤ 4 / (μ * p * (n : ℝ)) ∧
      1 / (P.card : ℝ) ≤ 4 / (μ * p * (n : ℝ)) := by
  have hb := FleetH2Parameters.natural_ceil_pool_bounds
    μ (p * (n : ℝ) / 2) hsize
  have hpos : 0 < P.card := by
    rw [hcard]
    exact hb.1
  have hposReal : 0 < (P.card : ℝ) := by exact_mod_cast hpos
  have hden : 0 < μ * p * (n : ℝ) := by nlinarith only [hsize]
  have hlo : μ * (p * (n : ℝ) / 2) / 2 ≤ (P.card : ℝ) := by
    rw [hcard]
    exact hb.2.1
  refine ⟨Finset.card_pos.mp hpos, div_nonneg (by norm_num) hden.le, ?_⟩
  apply (div_le_div_iff₀ hposReal hden).2
  nlinarith only [hlo]

private theorem actual_label_fiber_card (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (u : Fin n) (k : Set.Icc 2 n) :
    ((Finset.univ : Finset
      {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
        host t.1 t.2 = u}).filter fun t => t.val.1 = k).card =
      Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u} := by
  calc
    _ = Nat.card
        {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host token.1 token.2 = u} // t.val.1 = k} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.filter_congr_decidable]
    _ = _ := (FleetLeafTokens.h2_token_fibers n C host).2.1 u k

/-- Actual guest-row token damage is bounded by the original fiber cap;
its pool average has exactly the overlap-credit coefficient used by H2. -/
theorem row_pool_statistics (n : ℕ) (μ p W : ℝ)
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
  let X := {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
    host t.1 t.2 = u}
  let Y := {y : Fin n // y ∈ D u}
  let label : X → Set.Icc 2 n := fun t => t.val.1
  let R : Finset Y := Finset.univ.filter fun y => y.val ∈ D v
  let w : ℕ := Nat.card {x : {z : Fin k // z ∉ C k} // host k x = u}
  let β : ℝ := 4 / (μ * p * (n : ℝ))
  obtain ⟨hP, hβnonneg, hβ⟩ := pool_card_and_reciprocal P n μ p hsize hcard
  have hfiber : ((Finset.univ : Finset X).filter fun t => label t = k).card = w := by
    simpa only [X, label, w, Finset.filter_congr_decidable] using
      actual_label_fiber_card n C host u k
  have hRcard : R.card = (D u ∩ D v).card := by
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      exact Finset.mem_inter.mpr
        ⟨y.property, (Finset.mem_filter.mp hy).2⟩
    · intro y hy y' hy' heq
      exact Subtype.ext heq
    · intro y hy
      obtain ⟨hyu, hyv⟩ := Finset.mem_inter.mp hy
      exact ⟨⟨y, hyu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv⟩, rfl⟩
  have hpoint (f : X ≃ Y) :
      (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤ W := by
    have hsub :
        (Finset.univ : Finset X).filter
          (fun t => label t = k ∧ (f t).val ∈ D v ∩ A k) ⊆
        (Finset.univ : Finset X).filter (fun t => label t = k) := by
      intro t ht
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
    have hc :
        (((Finset.univ : Finset X).filter
          fun t => label t = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤
          (((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [hfiber] at hc
    exact hc.trans (hcap u k)
  have hrowCompare (f : X ≃ Y) :
      (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ (f t).val ∈ D v ∩ A k).card : ℝ) ≤
      (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ f t ∈ R).card : ℝ) := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro t ht
    obtain ⟨htU, hlabel, hmem⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htU, hlabel,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hmem).1⟩⟩
  have hmean :
      (∑ f ∈ P, (((Finset.univ : Finset X).filter
        fun t => label t = k ∧ f t ∈ R).card : ℝ)) ≤
        (P.card : ℝ) * (β *
          ((((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) *
            (R.card : ℝ))) := by
    simpa only [Finset.filter_congr_decidable] using
      FleetMatchingDamage.row_damage_credit_bound
        P hP (Finset.univ : Finset X) label k R β
        (by
          intro t y
          simpa only [Finset.filter_congr_decidable] using hsparse t y) hβ
  rw [hfiber, hRcard] at hmean
  refine ⟨?_, ?_⟩
  · intro f hf
    exact ⟨Nat.cast_nonneg _, hpoint f⟩
  · calc
      _ ≤ ∑ f ∈ P, (((Finset.univ : Finset X).filter
          fun t => label t = k ∧ f t ∈ R).card : ℝ) :=
        Finset.sum_le_sum (fun f hf => hrowCompare f)
      _ ≤ _ := by simpa only [β, w, mul_assoc] using hmean

/-- The actual weighted-column increment is the weight of at most one
token. Legality preserves the A(k) mask in its finite-pool mean credit. -/
theorem column_pool_statistics (n : ℕ) (μ p W : ℝ)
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
  let X := {t : (Σ l : Set.Icc 2 n, {z : Fin l // z ∉ C l}) //
    host t.1 t.2 = u}
  let Y := {z : Fin n // z ∈ D u}
  let label : X → Set.Icc 2 n := fun t => t.val.1
  let w (a : Fin n) (l : Set.Icc 2 n) :=
    Nat.card {x : {z : Fin l // z ∉ C l} // host l x = a}
  let weight : Set.Icc 2 n → ℝ := fun k => (w v k : ℝ)
  let β : ℝ := 4 / (μ * p * (n : ℝ))
  change
    (∀ f ∈ P,
      0 ≤ (∑ t : X, if (f t).val = y then weight (label t) else 0) ∧
      (∑ t : X, if (f t).val = y then weight (label t) else 0) ≤ W) ∧
    (∑ f ∈ P, ∑ t : X, if (f t).val = y then weight (label t) else 0) ≤
      (P.card : ℝ) * (if y ∈ D u then β *
        (∑ k : Set.Icc 2 n, if y ∈ A k then (w v k : ℝ) * (w u k : ℝ) else 0)
      else 0)
  obtain ⟨hP, hβnonneg, hβ⟩ := pool_card_and_reciprocal P n μ p hsize hcard
  have hfiber (k : Set.Icc 2 n) :
      ((Finset.univ : Finset X).filter fun t => label t = k).card = w u k := by
    simpa only [X, label, w, Finset.filter_congr_decidable] using
      actual_label_fiber_card n C host u k
  by_cases hy : y ∈ D u
  · let z : Y := ⟨y, hy⟩
    have hcolumn (f : X ≃ Y) :
        (∑ t : X, if (f t).val = y then weight (label t) else 0) =
        (∑ t : X, if f t = z then weight (label t) else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases he : (f t).val = y
      · have he' : f t = z := Subtype.ext he
        simp only [if_pos he, if_pos he']
      · have he' : f t ≠ z := fun h => he (congrArg Subtype.val h)
        simp only [if_neg he, if_neg he']
    have hpoint (f : X ≃ Y) :
        (∑ t : X, if (f t).val = y then weight (label t) else 0) =
          weight (label (f.symm z)) := by
      rw [hcolumn]
      convert FleetMatchingDamage.column_damage_eq_preimage_weight f label weight z using 1
      all_goals
        first
        | rfl
        | (apply Finset.sum_congr rfl
           intro t ht
           by_cases he : f t = z
           · simp only [if_pos he]
           · simp only [if_neg he])
    have hgroup :
        (∑ k : Set.Icc 2 n, if y ∈ A k then
          (((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) *
            weight k else 0) =
        ∑ k : Set.Icc 2 n, if y ∈ A k then
          (w v k : ℝ) * (w u k : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hfiber k]
      by_cases hkA : y ∈ A k
      · simp only [if_pos hkA, weight]
        exact mul_comm _ _
      · simp only [if_neg hkA]
    have hmean :
        (∑ f ∈ P, ∑ t : X, if f t = z then weight (label t) else 0) ≤
          (P.card : ℝ) * (β *
            (∑ k : Set.Icc 2 n, if y ∈ A k then
              (((Finset.univ : Finset X).filter fun t => label t = k).card : ℝ) *
                weight k else 0)) := by
      convert
        FleetMatchingDamage.eligible_weighted_column_credit_bound
          P hP (Finset.univ : Finset X) (Finset.univ : Finset (Set.Icc 2 n))
          label weight (fun k => y ∈ A k) z β
          (by
            intro t a
            simpa only [Finset.filter_congr_decidable] using hsparse t a)
          (fun k => Nat.cast_nonneg _) (fun t ht => Finset.mem_univ _)
          (by
            intro f hf t ht he
            have hval : (f t).val = y := congrArg Subtype.val he
            exact hval ▸ hlegal f hf t) hβ using 1
      all_goals
        first
        | rfl
        | (apply Finset.sum_congr rfl
           intro f hf
           apply Finset.sum_congr rfl
           intro t ht
           by_cases he : f t = z
           · simp only [if_pos he]
           · simp only [if_neg he])
        | (apply congrArg (fun a : ℝ => (P.card : ℝ) * (β * a))
           apply Finset.sum_congr rfl
           intro k hk
           by_cases hkA : y ∈ A k
           · simp only [if_pos hkA]
             apply congrArg (fun a : ℕ => (a : ℝ) * weight k)
             apply congrArg Finset.card
             apply Finset.filter_congr_decidable
           · simp only [if_neg hkA])
    rw [hgroup] at hmean
    refine ⟨?_, ?_⟩
    · intro f hf
      constructor
      · rw [hpoint]
        exact Nat.cast_nonneg _
      · rw [hpoint]
        exact hcap v (label (f.symm z))
    · calc
        _ = ∑ f ∈ P, ∑ t : X, if f t = z then weight (label t) else 0 :=
          Finset.sum_congr rfl (fun f hf => hcolumn f)
        _ ≤ _ := by simpa only [if_pos hy] using hmean
  · have hzero (f : X ≃ Y) :
        (∑ t : X, if (f t).val = y then weight (label t) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      have hne : (f t).val ≠ y := fun he => hy (he ▸ (f t).property)
      exact if_neg hne
    refine ⟨?_, ?_⟩
    · intro f hf
      constructor
      · simpa only [hzero] using (le_refl (0 : ℝ))
      · rw [hzero]
        exact hW
    · simp only [hzero, Finset.sum_const_zero, if_neg hy, mul_zero, le_refl]

end FleetH2LocalStatistics

end
