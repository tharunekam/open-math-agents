/-!
UNCOMPILED direct local-availability wrapper for the original H2 domains.
Append after FleetAllowedIncidence and FleetResidualPool dependencies.
The first six structural premises are the original source assumptions.
Only the two displayed loss bounds depend on the used-destination history.
No complete schedule, embedding, or parent H2 conclusion is assumed.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2LocalPool

/-- The actual omitted-leaf token relation at a host has a nonempty sparse
matching pool once the exact row and column losses are bounded. -/
theorem local_host_pool (n : ℕ) (μ p d : ℝ)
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
  classical
  let Leaf (k : Set.Icc 2 n) := {v : Fin k // v ∉ C k}
  let X := FleetLeafTokens.AtHost Leaf host u
  let Y := {y : Fin n // y ∈ D u}
  let label : X → Set.Icc 2 n := fun t => t.val.1
  let R : X → Y → Prop := fun x y => y.val ∈ A (label x)
  let R' : X → Y → Prop := fun x y =>
    y.val ∈ A (label x) ∧ y.val ∉ used (label x)
  let w (v : Fin n) (k : Set.Icc 2 n) :=
    Nat.card {x : {a : Fin k // a ∉ C k} // host k x = v}
  let m : ℝ := p * (n : ℝ) / 2
  let W : ℝ := d * (n : ℝ) / Real.log (n : ℝ)
  obtain ⟨balance, nearSize, fiberCap, nearRow, nearColumn, nearCodegree⟩ := hsource

  have hnNat : 0 < n := lt_of_le_of_lt (Nat.zero_le u.val) u.isLt
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hm : 0 < m := by dsimp [m]; positivity
  have hpOne : p < 1 := by nlinarith only [hpSmall, hμOne]
  have tokenData := FleetLeafTokens.h2_token_fibers n C host
  have sourceFibers := FleetAllowedIncidence.h2_host_fiber_counts_and_positive n C host
  have fiberCount (k : Set.Icc 2 n) :
      ((Finset.univ : Finset X).filter fun x => label x = k).card = w u k :=
    sourceFibers.1 u k
  have tokenPositive (x : X) : 0 < w u (label x) := sourceFibers.2 u x

  have hXcard : Fintype.card X = (D u).card := by
    have htotal : Nat.card X = (D u).card := (tokenData.1 u).trans (balance u)
    simpa only [Nat.card_eq_fintype_card] using htotal
  have hYcard : Fintype.card Y = (D u).card := by
    have hcard : (Finset.univ : Finset Y).card = (D u).card := by
      apply Finset.card_bij (fun y _ => y.val)
      · intro y hy
        exact y.property
      · intro y hy y' hy' heq
        exact Subtype.ext heq
      · intro y hy
        exact ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩
    simpa only [Finset.card_univ] using hcard
  have bal : Fintype.card X = Fintype.card Y := hXcard.trans hYcard.symm
  have hcardBounds : (1 - p) * m ≤ (Fintype.card Y : ℝ) ∧
      (Fintype.card Y : ℝ) ≤ (1 + p) * m := by
    have hnear : |((D u).card : ℝ) - m| ≤ p * m := nearSize u
    have hb := abs_le.mp hnear
    rw [hYcard]
    constructor <;> nlinarith only [hb.1, hb.2]

  -- The nonnegative increment scale follows from the actual fiber cap.
  -- No additional sign assumption on d or log n is introduced here.
  have hYpos : 0 < (Fintype.card Y : ℝ) :=
    lt_of_lt_of_le (mul_pos (sub_pos.mpr hpOne) hm) hcardBounds.1
  have hXpos : 0 < Fintype.card X := by
    rw [bal]
    exact_mod_cast hYpos
  have hUniv : 0 < (Finset.univ : Finset X).card := by
    simpa only [Finset.card_univ] using hXpos
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hUniv
  have hW : 0 ≤ W :=
    (Nat.cast_nonneg (w u (label x0))).trans (fiberCap u (label x0))
  have hcap : ∀ k, (((Finset.univ : Finset X).filter
      fun x => label x = k).card : ℝ) ≤ W := by
    intro k
    rw [fiberCount k]
    exact fiberCap u k

  have rowBounds (x : X) : (1 - p) * μ * m ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) ∧
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) ≤
        (1 + p) * μ * m := by
    have hnear : |((D u ∩ A (label x)).card : ℝ) - μ * m| ≤ p * (μ * m) :=
      nearRow u (label x) (tokenPositive x)
    have hb := abs_le.mp hnear
    have heq : ((Finset.univ : Finset Y).filter fun y => R x y).card =
        (D u ∩ A (label x)).card := by
      convert FleetAllowedIncidence.row_card_eq_intersection label (D u) A x using 1 <;>
        apply congrArg Finset.card <;>
        ext z <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Finset.mem_inter]
    rw [heq]
    constructor <;> nlinarith only [hb.1, hb.2]

  have columnCount (y : Y) :
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ) =
        ∑ k, if y.val ∈ A k then (w u k : ℝ) else 0 := by
    calc
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ) =
          ∑ k, if y.val ∈ A k then
            (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
        convert FleetAllowedIncidence.column_card_eq_sum_label_fibers label (D u) A y using 1
        all_goals
          first
          | (apply Finset.sum_congr (by ext k; simp only [Finset.mem_univ])
             intro k hk
             by_cases hA : y.val ∈ A k <;>
               simp only [hA, if_true, if_false] <;>
               congr 2 <;>
               ext z <;>
               simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          | (congr 2 <;>
             ext z <;>
             simp only [Finset.mem_filter, Finset.mem_univ, true_and, R])
      _ = ∑ k, if y.val ∈ A k then (w u k : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [fiberCount k]
  have columnBound (y : Y) : (1 - p) * μ * m ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ) := by
    have hnear : |(∑ k, if y.val ∈ A k then (w u k : ℝ) else 0) - μ * m| ≤
        p * (μ * m) := nearColumn u y.val y.property
    have hb := abs_le.mp hnear
    rw [columnCount y]
    nlinarith only [hb.1]

  have codegreeBound (x x' : X) (hne : label x ≠ label x') :
      (((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card : ℝ) ≤
        (1 + p) * μ ^ 2 * m := by
    have hnear : |((D u ∩ A (label x) ∩ A (label x')).card : ℝ) - μ ^ 2 * m| ≤
        p * (μ ^ 2 * m) :=
      nearCodegree u (label x) (label x') hne (tokenPositive x) (tokenPositive x')
    have hb := abs_le.mp hnear
    have heq :
        ((Finset.univ : Finset Y).filter fun y => R x y ∧ R x' y).card =
          (D u ∩ A (label x) ∩ A (label x')).card := by
      convert FleetAllowedIncidence.codegree_card_eq_intersection label (D u) A x x' using 1 <;>
        apply congrArg Finset.card <;>
        ext z <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, Finset.mem_inter]
    rw [heq]
    nlinarith only [hb.2]

  have rowLoss (x : X) : (((Finset.univ : Finset Y).filter
      fun y => R x y ∧ ¬ R' x y).card : ℝ) ≤ μ ^ 2 * m / 128 := by
    have heq : ((Finset.univ : Finset Y).filter
        fun y => R x y ∧ ¬ R' x y).card =
          (D u ∩ A (label x) ∩ used (label x)).card := by
      convert FleetAllowedIncidence.lost_row_card_eq_intersection label (D u) A used x using 1 <;>
        apply congrArg Finset.card <;>
        ext z <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R', Finset.mem_inter]
    rw [heq]
    exact hrowLoss (label x)
  have columnLoss (y : Y) : (((Finset.univ : Finset X).filter
      fun x => R x y ∧ ¬ R' x y).card : ℝ) ≤ μ ^ 2 * m / 128 := by
    calc
      (((Finset.univ : Finset X).filter fun x => R x y ∧ ¬ R' x y).card : ℝ) =
          ∑ k, if y.val ∈ A k ∧ y.val ∈ used k then
            (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
        convert FleetAllowedIncidence.lost_column_card_eq_sum_label_fibers
          label (D u) A used y using 1
        all_goals
          first
          | (apply Finset.sum_congr (by ext k; simp only [Finset.mem_univ])
             intro k hk
             by_cases hmask : y.val ∈ A k ∧ y.val ∈ used k <;>
               simp only [hmask, if_true, if_false] <;>
               congr 2 <;>
               ext z <;>
               simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          | (congr 2 <;>
             ext z <;>
             simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, R'])
      _ = ∑ k, if y.val ∈ A k ∧ y.val ∈ used k then (w u k : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [fiberCount k]
      _ ≤ μ ^ 2 * m / 128 := hcolLoss y.val y.property

  obtain ⟨P, hPcard, hPne, hlegal, hsparse, hfrequency⟩ :=
    FleetResidualPool.exists_matching_pool_of_labelled_residual_bounds
      label R R' μ p m W hμ hμOne hp.le hm hW hpSmall hWsmall hsize
      bal hcardBounds
      (by
        intro k
        convert hcap k using 1 <;>
          apply congrArg (fun c : ℕ => (c : ℝ)) <;>
          apply congrArg Finset.card <;>
          ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (by
        intro x
        constructor
        · convert (rowBounds x).1 using 1 <;>
            apply congrArg (fun c : ℕ => (c : ℝ)) <;>
            apply congrArg Finset.card <;>
            ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        · convert (rowBounds x).2 using 1 <;>
            apply congrArg (fun c : ℕ => (c : ℝ)) <;>
            apply congrArg Finset.card <;>
            ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (by
        intro y
        convert columnBound y using 1 <;>
          apply congrArg (fun c : ℕ => (c : ℝ)) <;>
          apply congrArg Finset.card <;>
          ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (by
        intro x x' hne
        convert codegreeBound x x' hne using 1 <;>
          apply congrArg (fun c : ℕ => (c : ℝ)) <;>
          apply congrArg Finset.card <;>
          ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun x y h => h.1)
      (by
        intro x
        convert rowLoss x using 1 <;>
          apply congrArg (fun c : ℕ => (c : ℝ)) <;>
          apply congrArg Finset.card <;>
          ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (by
        intro y
        convert columnLoss y using 1 <;>
          apply congrArg (fun c : ℕ => (c : ℝ)) <;>
          apply congrArg Finset.card <;>
          ext z <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  refine ⟨P, hPcard, hPne, ?_, ?_, ?_⟩
  · intro f hf t
    exact hlegal f hf t
  · intro t y
    convert hsparse t y using 1 <;>
      apply congrArg Finset.card <;>
      ext f <;> simp only [Finset.mem_filter]
  · intro t y
    convert hfrequency t y using 1 <;>
      apply congrArg (fun c : ℕ => (c : ℝ) / (P.card : ℝ)) <;>
      apply congrArg Finset.card <;>
      ext f <;> simp only [Finset.mem_filter]

end FleetH2LocalPool

end
