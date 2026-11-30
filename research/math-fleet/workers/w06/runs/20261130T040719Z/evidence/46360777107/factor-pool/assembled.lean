import Mathlib

/-! Research helper, not an OMA submission. Uncompiled. The arithmetic of
Ore's bipartite factor condition follows from minimum degree and cut density.
The edge-count inequalities are hypotheses to be discharged by double counting.
-/
namespace HourlyFactorResearch

theorem cut_arithmetic {n r h s t e : ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsn : s ≤ n) (htn : t ≤ n)
    (row : s * (r + h - (n - t)) ≤ e)
    (col : t * (r + h - (n - s)) ≤ e)
    (large : h < s → h < t → r * s * t ≤ n * e) :
    r * (s + t - n) ≤ e := by
  by_cases hsum : s + t ≤ n
  · exact (mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr hsum)).trans he
  by_cases hsmall : s ≤ h
  · have h₁ : r ≤ r + h - (n - t) := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ hs
    have h₃ : r * (s + t - n) ≤ r * s :=
      mul_le_mul_of_nonneg_left (by linarith) hr
    exact h₃.trans (by simpa only [mul_comm s r] using h₂.trans row)
  by_cases hsmall' : t ≤ h
  · have h₁ : r ≤ r + h - (n - s) := by linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ ht
    have h₃ : r * (s + t - n) ≤ r * t :=
      mul_le_mul_of_nonneg_left (by linarith) hr
    exact h₃.trans (by simpa only [mul_comm t r] using h₂.trans col)
  · have hprod := mul_nonneg (sub_nonneg.mpr hsn) (sub_nonneg.mpr htn)
    have hcross : n * (s + t - n) ≤ s * t := by nlinarith only [hprod]
    have hbound' : n * (r * (s + t - n)) ≤ n * e := by
      calc
        _ = r * (n * (s + t - n)) := by ring
        _ ≤ r * (s * t) := mul_le_mul_of_nonneg_left hcross hr
        _ = r * s * t := by ring
        _ ≤ n * e := large (lt_of_not_ge hsmall) (lt_of_not_ge hsmall')
    exact le_of_mul_le_mul_left hbound' hn

end HourlyFactorResearch

/-!
Complementary finite-relation bridge for the reviewed Erdos743 H2 argument.
The preceding HourlyFactorResearch.cut_arithmetic is an existing, previously
uncompiled owned-repository helper with two explicit multiplication-commutation
repairs. The exact original and narrow derived-copy diff are recorded separately. The new work below discharges its row and column edge-count premises and
produces the literal natural-number cut required by the checked factor bridge.
This source is UNCOMPILED until an exact hosted verification records otherwise.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetFactorCuts

private theorem sum_indicator_eq_card {X : Type*}
    (S : Finset X) (predicate : X → Prop) [DecidablePred predicate] :
    (∑ x ∈ S, if predicate x then (1 : ℝ) else 0) =
      ((S.filter predicate).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem restricted_sum_lower_bound {Y : Type*} [Fintype Y]
    (a : Y → ℝ) (c : ℝ) (hupper : ∀ y, a y ≤ 1)
    (hdegree : c ≤ ∑ y, a y) (T : Finset Y) :
    c - ((Fintype.card Y : ℝ) - (T.card : ℝ)) ≤ ∑ y ∈ T, a y := by
  classical
  have hrest : (∑ y ∈ (Finset.univ : Finset Y) \ T, a y) ≤
      (((Finset.univ : Finset Y) \ T).card : ℝ) := by
    calc
      (∑ y ∈ (Finset.univ : Finset Y) \ T, a y) ≤
          ∑ _y ∈ (Finset.univ : Finset Y) \ T, (1 : ℝ) :=
        Finset.sum_le_sum (fun y _ => hupper y)
      _ = (((Finset.univ : Finset Y) \ T).card : ℝ) := by simp
  have hcardNat : ((Finset.univ : Finset Y) \ T).card + T.card =
      Fintype.card Y := by
    simpa only [Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  have hcard : (((Finset.univ : Finset Y) \ T).card : ℝ) +
      (T.card : ℝ) = (Fintype.card Y : ℝ) := by
    exact_mod_cast hcardNat
  have hsplit := Finset.sum_sdiff (Finset.subset_univ T) (f := a)
  linarith only [hdegree, hrest, hcard, hsplit]

/-- Unit-capacity finite matrices: minimum row/column mass and the displayed
large-rectangle inequality imply every real factor cut. Nonempty X supplies
the positive common side size used by the existing scalar lemma. -/
theorem matrix_cut_bound {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (a : X → Y → ℝ) (r h : ℝ) (hr : 0 ≤ r)
    (bal : Fintype.card X = Fintype.card Y)
    (hentry : ∀ x y, 0 ≤ a x y ∧ a x y ≤ 1)
    (hrow : ∀ x, r + h ≤ ∑ y, a x y)
    (hcol : ∀ y, r + h ≤ ∑ x, a x y)
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      r * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) * (∑ x ∈ S, ∑ y ∈ T, a x y)) :
    ∀ S : Finset X, ∀ T : Finset Y,
      r * ((S.card : ℝ) + (T.card : ℝ) - (Fintype.card X : ℝ)) ≤
        ∑ x ∈ S, ∑ y ∈ T, a x y := by
  classical
  intro S T
  have hn : 0 < (Fintype.card X : ℝ) := by
    have hnNat : 0 < Fintype.card X := Fintype.card_pos
    exact_mod_cast hnNat
  have hs : 0 ≤ (S.card : ℝ) := by positivity
  have ht : 0 ≤ (T.card : ℝ) := by positivity
  have hsn : (S.card : ℝ) ≤ (Fintype.card X : ℝ) := by
    exact_mod_cast Finset.card_le_univ S
  have htn : (T.card : ℝ) ≤ (Fintype.card X : ℝ) := by
    rw [bal]
    exact_mod_cast Finset.card_le_univ T
  have he : 0 ≤ ∑ x ∈ S, ∑ y ∈ T, a x y := by
    apply Finset.sum_nonneg
    intro x hx
    exact Finset.sum_nonneg (fun y _ => (hentry x y).1)
  have lower_row (x : X) :
      r + h - ((Fintype.card X : ℝ) - (T.card : ℝ)) ≤
        ∑ y ∈ T, a x y := by
    simpa only [bal] using
      restricted_sum_lower_bound (a x) (r + h) (fun y => (hentry x y).2)
        (hrow x) T
  have lower_col (y : Y) :
      r + h - ((Fintype.card X : ℝ) - (S.card : ℝ)) ≤
        ∑ x ∈ S, a x y :=
    restricted_sum_lower_bound (fun x => a x y) (r + h)
      (fun x => (hentry x y).2) (hcol y) S
  have row : (S.card : ℝ) *
      (r + h - ((Fintype.card X : ℝ) - (T.card : ℝ))) ≤
        ∑ x ∈ S, ∑ y ∈ T, a x y := by
    calc
      (S.card : ℝ) * (r + h - ((Fintype.card X : ℝ) - (T.card : ℝ))) =
          ∑ _x ∈ S, (r + h - ((Fintype.card X : ℝ) - (T.card : ℝ))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, ∑ y ∈ T, a x y :=
        Finset.sum_le_sum (fun x _ => lower_row x)
  have col : (T.card : ℝ) *
      (r + h - ((Fintype.card X : ℝ) - (S.card : ℝ))) ≤
        ∑ x ∈ S, ∑ y ∈ T, a x y := by
    calc
      (T.card : ℝ) * (r + h - ((Fintype.card X : ℝ) - (S.card : ℝ))) =
          ∑ _y ∈ T, (r + h - ((Fintype.card X : ℝ) - (S.card : ℝ))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ T, ∑ x ∈ S, a x y :=
        Finset.sum_le_sum (fun y _ => lower_col y)
      _ = ∑ x ∈ S, ∑ y ∈ T, a x y := Finset.sum_comm
  exact HourlyFactorResearch.cut_arithmetic hn hr he hs ht hsn htn row col
    (fun hS hT => hlarge S T hS hT)

private theorem rectangle_indicator_sum_eq_card {X Y : Type*}
    (S : Finset X) (T : Finset Y) (R : X → Y → Prop) :
    (∑ x ∈ S, ∑ y ∈ T, if R x y then (1 : ℝ) else 0) =
      (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ) := by
  classical
  calc
    (∑ x ∈ S, ∑ y ∈ T, if R x y then (1 : ℝ) else 0) =
        ∑ pair ∈ S.product T, if R pair.1 pair.2 then (1 : ℝ) else 0 := by
      rw [Finset.product_eq_sprod, Finset.sum_product]
    _ = (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ) :=
      sum_indicator_eq_card (S.product T) (fun pair => R pair.1 pair.2)

/-- Relation form with literal rectangle cardinalities. No cut hypothesis is
assumed for small sets, and k = 0 and empty S or V are permitted. -/
theorem relation_all_cut_of_min_degree_and_large_cut
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (h : ℝ)
    (bal : Fintype.card X = Fintype.card Y)
    (hrow : ∀ x, (k : ℝ) + h ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ))
    (hcol : ∀ y, (k : ℝ) + h ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ)) :
    ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((S.product ((Finset.univ : Finset Y) \ V)).filter
          fun pair => R pair.1 pair.2).card := by
  classical
  let a : X → Y → ℝ := fun x y => if R x y then 1 else 0
  have row_eq (x : X) : (∑ y, a x y) =
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ) :=
    sum_indicator_eq_card Finset.univ (fun y => R x y)
  have col_eq (y : Y) : (∑ x, a x y) =
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ) :=
    sum_indicator_eq_card Finset.univ (fun x => R x y)
  have rectangle_eq (S : Finset X) (T : Finset Y) :
      (∑ x ∈ S, ∑ y ∈ T, a x y) =
        (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ) :=
    rectangle_indicator_sum_eq_card S T R
  have hentry : ∀ x y, 0 ≤ a x y ∧ a x y ≤ 1 := by
    intro x y
    by_cases hR : R x y <;> simp [a, hR]
  have rowA (x : X) : (k : ℝ) + h ≤ ∑ y, a x y := by
    rw [row_eq]
    exact hrow x
  have colA (y : Y) : (k : ℝ) + h ≤ ∑ x, a x y := by
    rw [col_eq]
    exact hcol y
  have largeA : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) * (∑ x ∈ S, ∑ y ∈ T, a x y) := by
    intro S T hS hT
    rw [rectangle_eq]
    exact hlarge S T hS hT
  intro S V
  have hbound := matrix_cut_bound a (k : ℝ) h (by positivity) bal hentry
    rowA colA largeA S ((Finset.univ : Finset Y) \ V)
  rw [rectangle_eq] at hbound
  have hcardNat : ((Finset.univ : Finset Y) \ V).card + V.card =
      Fintype.card Y := by
    simpa only [Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V)
  have hcard : (((Finset.univ : Finset Y) \ V).card : ℝ) +
      (V.card : ℝ) = (Fintype.card X : ℝ) := by
    rw [bal]
    exact_mod_cast hcardNat
  have hsize : (S.card : ℝ) + (((Finset.univ : Finset Y) \ V).card : ℝ) -
      (Fintype.card X : ℝ) = (S.card : ℝ) - (V.card : ℝ) := by
    linarith only [hcard]
  rw [hsize] at hbound
  have hreal : (k : ℝ) * (S.card : ℝ) ≤ (k : ℝ) * (V.card : ℝ) +
      (((S.product ((Finset.univ : Finset Y) \ V)).filter
        fun pair => R pair.1 pair.2).card : ℝ) := by
    nlinarith only [hbound]
  exact_mod_cast hreal

/-- The same conclusion written literally for the finite subtype of relation
edges. With left e = e.val.1 and right e = e.val.2, this is the exact all-cut
premise of FleetFactorBridge.exists_matching_pool_of_cut. Endpoint-pair
injectivity follows from Subtype.ext; no parallel edge multiplicity occurs. -/
theorem subtype_edge_all_cut_of_min_degree_and_large_cut
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (h : ℝ)
    (bal : Fintype.card X = Fintype.card Y)
    (hrow : ∀ x, (k : ℝ) + h ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ))
    (hcol : ∀ y, (k : ℝ) + h ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ)) :
    ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((Finset.univ : Finset {pair : X × Y // R pair.1 pair.2}).filter
          fun e => e.val.1 ∈ S ∧ e.val.2 ∉ V).card := by
  classical
  intro S V
  have hcard :
      ((Finset.univ : Finset {pair : X × Y // R pair.1 pair.2}).filter
        fun e => e.val.1 ∈ S ∧ e.val.2 ∉ V).card =
      ((S.product ((Finset.univ : Finset Y) \ V)).filter
        fun pair => R pair.1 pair.2).card := by
    apply Finset.card_bij (fun e _ => e.val)
    · intro e he
      have hedge := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨hedge.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hedge.2⟩⟩,
          e.property⟩
    · intro e he e' he' heq
      exact Subtype.ext heq
    · intro pair hpair
      obtain ⟨hprod, hR⟩ := Finset.mem_filter.mp hpair
      obtain ⟨hS, hT⟩ := Finset.mem_product.mp hprod
      refine ⟨⟨pair, hR⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hS, (Finset.mem_sdiff.mp hT).2⟩
  rw [hcard]
  exact relation_all_cut_of_min_degree_and_large_cut R k h bal hrow hcol hlarge S V

end FleetFactorCuts

end




/-! Research helper. A finite capacity-one bipartite factor via Hall.
The edge type E can also index parallel edges; for a simple graph take E to be
 the subtype of allowed pairs. This is not a catalog proof. -/
namespace FleetFactor
open Finset
open scoped Classical
variable {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E]

noncomputable def neighbors (left : E → X) (right : E → Y) (k : ℕ) :
    (X × Fin k ⊕ E) → Finset (Y × Fin k ⊕ E)
  | .inl a => (∅ : Finset (Y × Fin k)).disjSum
      (univ.filter fun e => left e = a.1)
  | .inr e => (({right e} : Finset Y) ×ˢ (univ : Finset (Fin k))).disjSum {e}

/-- The natural-number cut form avoids truncated subtraction. V is the set
of right vertices whose slots are already neighbors of private left nodes. -/
theorem gadget_hall (left : E → X) (right : E → Y) (k : ℕ)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        (univ.filter fun e : E => left e ∈ S ∧ right e ∉ V).card)
    (U : Finset (X × Fin k ⊕ E)) :
    U.card ≤ (U.biUnion (neighbors left right k)).card := by
  classical
  let S := U.toLeft.image Prod.fst
  let P := U.toRight
  let V := P.image right
  let Z := (univ : Finset E).filter fun e => left e ∈ S ∧ right e ∉ V
  let N := U.biUnion (neighbors left right k)
  have slots : U.toLeft ⊆ S ×ˢ (univ : Finset (Fin k)) := by
    intro a ha
    exact mem_product.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩, mem_univ _⟩
  have rightSlots : V ×ˢ (univ : Finset (Fin k)) ⊆ N.toLeft := by
    rintro ⟨y,i⟩ hy
    obtain ⟨e,he,hey⟩ := mem_image.mp (mem_product.mp hy).1
    apply mem_toLeft.mpr
    refine mem_biUnion.mpr ⟨Sum.inr e, mem_toRight.mp he, ?_⟩
    simp [neighbors,hey]
  have privateNodes : P ⊆ N.toRight := by
    intro e he
    exact mem_toRight.mpr (mem_biUnion.mpr
      ⟨Sum.inr e, mem_toRight.mp he, by simp [neighbors]⟩)
  have crossNodes : Z ⊆ N.toRight := by
    intro e he
    obtain ⟨a,ha,hae⟩ := mem_image.mp (mem_filter.mp he).2.1
    apply mem_toRight.mpr
    refine mem_biUnion.mpr ⟨Sum.inl a, mem_toLeft.mp ha, ?_⟩
    simpa [neighbors] using hae.symm
  have disj : Disjoint P Z := by
    apply Finset.disjoint_left.mpr
    intro e he hz
    exact (mem_filter.mp hz).2.2 (mem_image.mpr ⟨e,he,rfl⟩)
  have c1 : U.toLeft.card ≤ k * S.card := by
    simpa [mul_comm] using card_le_card slots
  have c2 : k * V.card ≤ N.toLeft.card := by
    simpa [mul_comm] using card_le_card rightSlots
  have c3 : P.card + Z.card ≤ N.toRight.card := by
    rw [← card_union_of_disjoint disj]
    exact card_le_card (union_subset privateNodes crossNodes)
  have cu : U.toLeft.card + P.card = U.card := card_toLeft_add_card_toRight
  have cn : N.toLeft.card + N.toRight.card = N.card := card_toLeft_add_card_toRight
  have hcut : k * S.card ≤ k * V.card + Z.card := cut S V
  change U.card ≤ N.card
  omega

/-- Equal side sizes turn the Hall injection into a bijection, including k=0. -/
theorem exists_auxiliary_equiv (left : E → X) (right : E → Y) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        (univ.filter fun e : E => left e ∈ S ∧ right e ∉ V).card) :
    ∃ f : (X × Fin k ⊕ E) ≃ (Y × Fin k ⊕ E),
      ∀ a, f a ∈ neighbors left right k a := by
  classical
  obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (neighbors left right k)).mp (gadget_hall left right k cut)
  have cards : Fintype.card (X × Fin k ⊕ E) = Fintype.card (Y × Fin k ⊕ E) := by
    simp [bal]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,cards⟩),hf⟩

/-- Extract a capacity-one factor from an auxiliary perfect matching. -/
theorem factor_of_auxiliary (left : E → X) (right : E → Y) (k : ℕ)
    (f : (X × Fin k ⊕ E) ≃ (Y × Fin k ⊕ E))
    (legal : ∀ a, f a ∈ neighbors left right k a) :
    ∃ F : Finset E,
      (∀ x, (F.filter fun e => left e = x).card = k) ∧
      (∀ y, (F.filter fun e => right e = y).card = k) := by
  classical
  have leftShape (a : X × Fin k) :
      ∃ e : E, f (.inl a) = .inr e ∧ left e = a.1 := by
    have h := legal (.inl a)
    cases he : f (.inl a) with
    | inl b => simp [he,neighbors] at h
    | inr e => exact ⟨e,by first | exact he | rfl,by simpa [he,neighbors] using h⟩
  have rightShape (b : Y × Fin k) :
      ∃ e : E, f (.inr e) = .inl b ∧ right e = b.1 := by
    obtain ⟨a,ha⟩ := f.surjective (.inl b)
    have h := legal a
    rcases a with a | e
    · simp [ha,neighbors] at h
    · refine ⟨e, ha, ?_⟩
      have hb : ∃ i : Fin k, (right e, i) = b := by
        simpa [ha, neighbors] using h
      obtain ⟨i, hi⟩ := hb
      exact congrArg Prod.fst hi
  let selected (e : E) : Prop := ∃ a : X × Fin k, f (.inl a) = .inr e
  have selected_iff (e : E) : selected e ↔ ∃ b : Y × Fin k, f (.inr e) = .inl b := by
    constructor
    · rintro ⟨a,ha⟩
      cases he : f (.inr e) with
      | inl b => exact ⟨b,by first | exact he | rfl⟩
      | inr e' =>
        have ee : e' = e := by simpa [he,neighbors] using legal (.inr e)
        have bad : Sum.inl a = Sum.inr e := f.injective (ha.trans (by simpa [ee] using he.symm))
        cases bad
    · rintro ⟨b,hb⟩
      obtain ⟨a,ha⟩ := f.surjective (.inr e)
      rcases a with a | e'
      · exact ⟨a,ha⟩
      · have ee : e = e' := by simpa [ha,neighbors] using legal (.inr e')
        subst e'
        rw [hb] at ha
        cases ha
  let F := (univ : Finset E).filter selected
  let pickL (x : X) (i : Fin k) := Classical.choose (leftShape (x,i))
  let pickR (y : Y) (i : Fin k) := Classical.choose (rightShape (y,i))
  have leftSpec (x : X) (i : Fin k) :
      f (.inl (x,i)) = .inr (pickL x i) ∧ left (pickL x i) = x :=
    Classical.choose_spec (leftShape (x,i))
  have rightSpec (y : Y) (i : Fin k) :
      f (.inr (pickR y i)) = .inl (y,i) ∧ right (pickR y i) = y :=
    Classical.choose_spec (rightShape (y,i))
  refine ⟨F,?_,?_⟩
  · intro x
    have inj : Function.Injective (pickL x) := by
      intro i j h
      have eq : Sum.inl (x,i) = Sum.inl (x,j) := f.injective
        (calc
          f (.inl (x,i)) = .inr (pickL x i) := (leftSpec x i).1
          _ = .inr (pickL x j) := by rw [h]
          _ = f (.inl (x,j)) := (leftSpec x j).1.symm)
      simpa using eq
    have same : (univ : Finset (Fin k)).image (pickL x) = F.filter (fun e => left e = x) := by
      ext e
      constructor
      · intro he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨(x,i),(leftSpec x i).1⟩⟩,(leftSpec x i).2⟩
      · intro he
        obtain ⟨hf,hx⟩ := mem_filter.mp he
        obtain ⟨⟨z,i⟩,hzi⟩ := (mem_filter.mp hf).2
        have hz : left e = z := by simpa [hzi,neighbors] using legal (.inl (z,i))
        have zx : z = x := hz.symm.trans hx
        have hxi : f (.inl (x, i)) = .inr e := by
          simpa only [zx] using hzi
        exact mem_image.mpr ⟨i, mem_univ _,
          Sum.inr.inj ((leftSpec x i).1.symm.trans hxi)⟩
    rw [← same,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · intro y
    have inj : Function.Injective (pickR y) := by
      intro i j h
      have eq : Sum.inl (y,i) = Sum.inl (y,j) :=
        calc
          Sum.inl (y,i) = f (.inr (pickR y i)) := (rightSpec y i).1.symm
          _ = f (.inr (pickR y j)) := by rw [h]
          _ = Sum.inl (y,j) := (rightSpec y j).1
      simpa using eq
    have same : (univ : Finset (Fin k)).image (pickR y) = F.filter (fun e => right e = y) := by
      ext e
      constructor
      · intro he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(selected_iff _).2 ⟨(y,i),(rightSpec y i).1⟩⟩,(rightSpec y i).2⟩
      · intro he
        obtain ⟨hf,hy⟩ := mem_filter.mp he
        obtain ⟨⟨z,i⟩,hzi⟩ := (selected_iff e).1 (mem_filter.mp hf).2
        have hz : right e = z := by simpa [hzi,neighbors,eq_comm] using legal (.inr e)
        have zy : z = y := hz.symm.trans hy
        have hyi : f (.inr e) = .inl (y, i) := by
          simpa only [zy] using hzi
        have eq : Sum.inr (pickR y i) = Sum.inr e := f.injective ((rightSpec y i).1.trans hyi.symm)
        exact mem_image.mpr ⟨i,mem_univ _,by simpa using eq⟩
    rw [← same,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

/-- The sufficient direction of the finite capacity-one factor criterion. -/
theorem exists_factor (left : E → X) (right : E → Y) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        (univ.filter fun e : E => left e ∈ S ∧ right e ∉ V).card) :
    ∃ F : Finset E,
      (∀ x, (F.filter fun e => left e = x).card = k) ∧
      (∀ y, (F.filter fun e => right e = y).card = k) := by
  obtain ⟨f,hf⟩ := exists_auxiliary_equiv left right k bal cut
  exact factor_of_auxiliary left right k f hf

end FleetFactor




/-! Complementary research helper. A finite regular bipartite relation
decomposes into edge-disjoint perfect matchings. This is not the H2 schedule
or a catalog submission. -/

namespace FleetRegular

open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Positive equal degrees imply the full Hall condition. -/
theorem regular_hall (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((univ : Finset X).filter fun x => R x y).card = k)
    (S : Finset X) :
    S.card ≤ (S.biUnion fun x => (univ : Finset Y).filter (R x)).card := by
  classical
  let T := S.biUnion fun x => (univ : Finset Y).filter (R x)
  have rowT (x : X) (hx : x ∈ S) :
      T.bipartiteAbove R x = (univ : Finset Y).filter (R x) := by
    ext y
    simp only [mem_bipartiteAbove, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, h⟩⟩, h⟩
  have count : S.card * k ≤ T.card * k :=
    card_mul_le_card_mul R
      (fun x hx => by rw [rowT x hx, row x])
      (fun y _ => by
        calc
          (S.bipartiteBelow R y).card ≤
              ((univ : Finset X).filter fun x => R x y).card := by
            apply card_le_card
            intro x hx
            exact mem_filter.mpr ⟨mem_univ _, ((mem_bipartiteBelow R).mp hx).2⟩
          _ = k := col y)
  exact Nat.le_of_mul_le_mul_right count hk

/-- A positive regular relation on equal finite sides has a legal equivalence. -/
theorem exists_perfect_matching (R : X → Y → Prop) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y) (hk : 0 < k)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((univ : Finset X).filter fun x => R x y).card = k) :
    ∃ f : X ≃ Y, ∀ x, R x (f x) := by
  classical
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun x => (univ : Finset Y).filter (R x))).mp
      (regular_hall R k hk row col)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, bal⟩), ?_⟩
  intro x
  exact (mem_filter.mp (hf x)).2

/-- Every finite regular balanced bipartite relation is a union of k
pointwise edge-disjoint legal perfect matchings. No nonempty-side hypothesis
is needed for this indexed-family statement. -/
theorem exists_decomposition (R : X → Y → Prop) (k : ℕ)
    (bal : Fintype.card X = Fintype.card Y)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((univ : Finset X).filter fun x => R x y).card = k) :
    ∃ σ : Fin k → (X ≃ Y),
      (∀ i x, R x (σ i x)) ∧
      (∀ i j x, σ i x = σ j x → i = j) := by
  classical
  induction k generalizing R with
  | zero =>
      refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ k ih =>
      obtain ⟨f, hf⟩ := exists_perfect_matching R (k + 1) bal (Nat.succ_pos _) row col
      let R' : X → Y → Prop := fun x y => R x y ∧ y ≠ f x
      letI : DecidableRel R' := fun _ _ => Classical.propDecidable _
      have row' (x : X) : ((univ : Finset Y).filter (R' x)).card = k := by
        have erase_eq : (univ : Finset Y).filter (R' x) =
            ((univ : Finset Y).filter (R x)).erase (f x) := by
          ext y
          simp [R', and_comm]
        rw [erase_eq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hf x⟩), row x]
        exact Nat.add_sub_cancel k 1
      have col' (y : Y) : ((univ : Finset X).filter fun x => R' x y).card = k := by
        have erase_eq : (univ : Finset X).filter (fun x => R' x y) =
            ((univ : Finset X).filter fun x => R x y).erase (f.symm y) := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_erase]
          change (R x y ∧ y ≠ f x) ↔ (x ≠ f.symm y ∧ R x y)
          constructor
          · rintro ⟨hxy, hne⟩
            refine ⟨?_, hxy⟩
            intro hx
            apply hne
            simp [hx]
          · rintro ⟨hne, hxy⟩
            refine ⟨hxy, ?_⟩
            intro hy
            exact hne (f.eq_symm_apply.mpr hy.symm)
        have hmem : f.symm y ∈ (univ : Finset X).filter fun x => R x y := by
          exact mem_filter.mpr ⟨mem_univ _, by simpa using hf (f.symm y)⟩
        rw [erase_eq, card_erase_of_mem hmem, col y]
        exact Nat.add_sub_cancel k 1
      obtain ⟨σ, hlegal, hdisjoint⟩ := ih R' row' col'
      refine ⟨Fin.cases f σ, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hf
        · intro x
          exact (hlegal j x).1
      · intro i j x
        refine Fin.cases ?_ (fun a => ?_) i
        · refine Fin.cases ?_ (fun b => ?_) j
          · exact fun _ => rfl
          · intro h
            exact False.elim ((hlegal b x).2 h.symm)
        · refine Fin.cases ?_ (fun b => ?_) j
          · intro h
            exact False.elim ((hlegal a x).2 h)
          · intro h
            exact congrArg Fin.succ (hdisjoint a b x h)

/-- A pointwise edge-disjoint legal family of k matchings covers every edge
when every row of the relation has exactly k elements. -/
theorem decomposition_covers (R : X → Y → Prop) (k : ℕ)
    (row : ∀ x, ((univ : Finset Y).filter (R x)).card = k)
    (σ : Fin k → (X ≃ Y))
    (legal : ∀ i x, R x (σ i x))
    (disjoint : ∀ i j x, σ i x = σ j x → i = j) :
    ∀ x y, R x y ↔ ∃ i, σ i x = y := by
  classical
  intro x y
  have inj : Function.Injective (fun i => σ i x) := fun i j h => disjoint i j x h
  have image_eq : (univ : Finset (Fin k)).image (fun i => σ i x) =
      (univ : Finset Y).filter (R x) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _, legal i x⟩
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, row x]
  constructor
  · intro h
    have hy : y ∈ (univ : Finset (Fin k)).image (fun i => σ i x) := by
      rw [image_eq]
      exact mem_filter.mpr ⟨mem_univ _, h⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp hy
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    exact legal i x

end FleetRegular




/-! Research helper: a nonempty finite pool from an edge-disjoint family.
This does not establish the global guest-colored matching schedule. -/
namespace FleetMatchingPool
open Finset
open scoped Classical

theorem matching_pool {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (σ : Fin k → X ≃ Y)
    (legal : ∀ i x, R x (σ i x))
    (edge_disjoint : ∀ i j x, σ i x = σ j x → i = j) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  classical
  let P := (univ : Finset (Fin k)).image σ
  have inj : Function.Injective σ := by
    intro i j hij
    exact edge_disjoint i j (Classical.arbitrary X)
      (congrArg (fun f : X ≃ Y => f (Classical.arbitrary X)) hij)
  have count : P.card = k := by
    simpa [P] using card_image_of_injective (univ : Finset (Fin k)) inj
  have sparse (x : X) (y : Y) : (P.filter fun f => f x = y).card ≤ 1 := by
    apply card_le_one.mpr
    intro f hf g hg
    obtain ⟨hf, hfy⟩ := mem_filter.mp hf
    obtain ⟨hg, hgy⟩ := mem_filter.mp hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    obtain ⟨j, _, rfl⟩ := mem_image.mp hg
    exact congrArg σ (edge_disjoint i j x (hfy.trans hgy.symm))
  refine ⟨P, count, card_pos.mp (count ▸ hk), ?_, sparse, ?_⟩
  · intro f hf x
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    exact legal i x
  · intro x y
    rw [count]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast sparse x y) (Nat.cast_nonneg k)

end FleetMatchingPool


namespace FleetRegular
open scoped Classical

/-- A positive regular balanced bipartite relation has a uniform finite pool
of legal perfect matchings with edge marginals bounded by the reciprocal degree.
Nonempty X is needed for the pool to have k distinct elements. -/
theorem exists_matching_pool {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k)
    (bal : Fintype.card X = Fintype.card Y)
    (row : ∀ x, ((Finset.univ : Finset Y).filter (R x)).card = k)
    (col : ∀ y, ((Finset.univ : Finset X).filter (fun x => R x y)).card = k) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  obtain ⟨σ, legal, disjoint⟩ := exists_decomposition R k bal row col
  exact FleetMatchingPool.matching_pool R k hk σ legal disjoint

end FleetRegular


/-! Complementary research component. Combine the finite indexed-edge factor
criterion with the regular-relation matching pool. Endpoint-pair injectivity
is essential: parallel edge indices cannot be collapsed into a simple relation
while preserving degree. This component does not prove the global H2 schedule.
Dependencies: the checked HallFactor and RegularMatchingPool components. -/

namespace FleetFactorBridge

open Finset
open scoped Classical

/-- A simple finite bipartite edge system satisfying every k-factor cut
inequality has a k-element pool of legal perfect matchings, with no original
endpoint pair occurring in more than one member of the pool. -/
theorem exists_matching_pool_of_cut
    {X Y E : Type*} [Fintype X] [Fintype Y] [Fintype E] [Nonempty X]
    (left : E → X) (right : E → Y)
    (simple : Function.Injective fun e => (left e, right e))
    (k : ℕ) (hk : 0 < k)
    (bal : Fintype.card X = Fintype.card Y)
    (cut : ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((univ : Finset E).filter fun e => left e ∈ S ∧ right e ∉ V).card) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, ∃ e : E, left e = x ∧ right e = f x) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  classical
  obtain ⟨F, rowF, colF⟩ := FleetFactor.exists_factor left right k bal cut
  let R : X → Y → Prop := fun x y => ∃ e ∈ F, left e = x ∧ right e = y
  letI : DecidableRel R := fun _ _ => Classical.propDecidable _
  have rowR (x : X) : ((univ : Finset Y).filter (R x)).card = k := by
    have image_eq : (F.filter fun e => left e = x).image right =
        (univ : Finset Y).filter (R x) := by
      ext y
      constructor
      · intro hy
        obtain ⟨e, he, rfl⟩ := mem_image.mp hy
        obtain ⟨he, hx⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_univ _, ⟨e, he, hx, rfl⟩⟩
      · intro hy
        obtain ⟨e, he, hx, hy⟩ := (mem_filter.mp hy).2
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩, hy⟩
    have inj : Set.InjOn right (F.filter fun e => left e = x) := by
      intro e he e' he' hright
      apply simple
      apply Prod.ext
      · exact (mem_filter.mp he).2.trans (mem_filter.mp he').2.symm
      · exact hright
    rw [← image_eq, card_image_of_injOn inj, rowF x]
  have colR (y : Y) : ((univ : Finset X).filter fun x => R x y).card = k := by
    have image_eq : (F.filter fun e => right e = y).image left =
        (univ : Finset X).filter (fun x => R x y) := by
      ext x
      constructor
      · intro hx
        obtain ⟨e, he, rfl⟩ := mem_image.mp hx
        obtain ⟨he, hy⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_univ _, ⟨e, he, rfl, hy⟩⟩
      · intro hx
        obtain ⟨e, he, hx, hy⟩ := (mem_filter.mp hx).2
        exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hy⟩, hx⟩
    have inj : Set.InjOn left (F.filter fun e => right e = y) := by
      intro e he e' he' hleft
      apply simple
      apply Prod.ext
      · exact hleft
      · exact (mem_filter.mp he).2.trans (mem_filter.mp he').2.symm
    rw [← image_eq, card_image_of_injOn inj, colF y]
  obtain ⟨P, hcard, hne, hlegal, hsingle, hfreq⟩ :=
    FleetRegular.exists_matching_pool R k hk bal rowR colR
  refine ⟨P, hcard, hne, ?_, hsingle, hfreq⟩
  intro f hf x
  obtain ⟨e, _, hx, hy⟩ := hlegal f hf x
  exact ⟨e, hx, hy⟩

end FleetFactorBridge



/-! Compose the finite degree/density cut bridge with the unchanged checked
factor-to-pool proof. The hypotheses are expanded relation degree and rectangle
counts, not an assumed all-cut condition. This additional statement is
UNCOMPILED until exact hosted evidence records its acceptance. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetFactorCuts

/-- A finite balanced relation with the displayed minimum degrees and large
rectangle bounds has a nonempty pool of k legal, edge-disjoint bijections.
The edge marginal is at most the reciprocal pool size. -/
theorem exists_matching_pool_of_min_degree_and_large_cut
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k) (h : ℝ)
    (bal : Fintype.card X = Fintype.card Y)
    (hrow : ∀ x, (k : ℝ) + h ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ))
    (hcol : ∀ y, (k : ℝ) + h ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ)) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  classical
  let E := {pair : X × Y // R pair.1 pair.2}
  let left : E → X := fun e => e.val.1
  let right : E → Y := fun e => e.val.2
  have simple : Function.Injective fun e : E => (left e, right e) := by
    intro e e' heq
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Prod.fst heq
    · exact congrArg Prod.snd heq
  obtain ⟨P, hcard, hne, hlegal, hsingle, hfreq⟩ :=
    _root_.FleetFactorBridge.exists_matching_pool_of_cut left right simple k hk bal
      (subtype_edge_all_cut_of_min_degree_and_large_cut R k h bal hrow hcol hlarge)
  refine ⟨P, hcard, hne, ?_, hsingle, hfreq⟩
  intro f hf x
  obtain ⟨e, hx, hy⟩ := hlegal f hf x
  have he : R (left e) (right e) := e.property
  simpa only [hx, hy] using he

end FleetFactorCuts

end


/-! Literal statement guards for the new finite-cut bridge. Author-provided; independent review and kernel verification remain separate. -/
noncomputable section
open scoped BigOperators Classical
namespace FleetFactorCutsGuard

theorem matrix_cut_bound_guard {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (a : X → Y → ℝ) (r h : ℝ) (hr : 0 ≤ r)
    (bal : Fintype.card X = Fintype.card Y)
    (hentry : ∀ x y, 0 ≤ a x y ∧ a x y ≤ 1)
    (hrow : ∀ x, r + h ≤ ∑ y, a x y)
    (hcol : ∀ y, r + h ≤ ∑ x, a x y)
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      r * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) * (∑ x ∈ S, ∑ y ∈ T, a x y)) :
    ∀ S : Finset X, ∀ T : Finset Y,
      r * ((S.card : ℝ) + (T.card : ℝ) - (Fintype.card X : ℝ)) ≤
        ∑ x ∈ S, ∑ y ∈ T, a x y := by
  exact _root_.FleetFactorCuts.matrix_cut_bound a r h hr bal hentry hrow hcol hlarge

theorem relation_all_cut_of_min_degree_and_large_cut_guard
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (h : ℝ)
    (bal : Fintype.card X = Fintype.card Y)
    (hrow : ∀ x, (k : ℝ) + h ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ))
    (hcol : ∀ y, (k : ℝ) + h ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ)) :
    ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((S.product ((Finset.univ : Finset Y) \ V)).filter
          fun pair => R pair.1 pair.2).card := by
  exact _root_.FleetFactorCuts.relation_all_cut_of_min_degree_and_large_cut R k h bal hrow hcol hlarge

theorem subtype_edge_all_cut_of_min_degree_and_large_cut_guard
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (h : ℝ)
    (bal : Fintype.card X = Fintype.card Y)
    (hrow : ∀ x, (k : ℝ) + h ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ))
    (hcol : ∀ y, (k : ℝ) + h ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ)) :
    ∀ S : Finset X, ∀ V : Finset Y,
      k * S.card ≤ k * V.card +
        ((Finset.univ : Finset {pair : X × Y // R pair.1 pair.2}).filter
          fun e => e.val.1 ∈ S ∧ e.val.2 ∉ V).card := by
  exact _root_.FleetFactorCuts.subtype_edge_all_cut_of_min_degree_and_large_cut R k h bal hrow hcol hlarge

end FleetFactorCutsGuard
end


noncomputable section
open scoped BigOperators Classical
namespace FleetFactorCutsGuard

theorem exists_matching_pool_of_min_degree_and_large_cut_guard
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (R : X → Y → Prop) (k : ℕ) (hk : 0 < k) (h : ℝ)
    (bal : Fintype.card X = Fintype.card Y)
    (hrow : ∀ x, (k : ℝ) + h ≤
      (((Finset.univ : Finset Y).filter fun y => R x y).card : ℝ))
    (hcol : ∀ y, (k : ℝ) + h ≤
      (((Finset.univ : Finset X).filter fun x => R x y).card : ℝ))
    (hlarge : ∀ S : Finset X, ∀ T : Finset Y,
      h < (S.card : ℝ) → h < (T.card : ℝ) →
      (k : ℝ) * (S.card : ℝ) * (T.card : ℝ) ≤
        (Fintype.card X : ℝ) *
          (((S.product T).filter fun pair => R pair.1 pair.2).card : ℝ)) :
    ∃ P : Finset (X ≃ Y),
      P.card = k ∧ P.Nonempty ∧
      (∀ f ∈ P, ∀ x, R x (f x)) ∧
      (∀ x y, (P.filter fun f => f x = y).card ≤ 1) ∧
      ∀ x y, ((P.filter fun f => f x = y).card : ℝ) / (P.card : ℝ) ≤
        1 / (k : ℝ) := by
  exact _root_.FleetFactorCuts.exists_matching_pool_of_min_degree_and_large_cut R k hk h bal hrow hcol hlarge

end FleetFactorCutsGuard
end


#print axioms _root_.FleetFactorCuts.matrix_cut_bound
#print axioms _root_.FleetFactorCutsGuard.matrix_cut_bound_guard
#print axioms _root_.FleetFactorCuts.relation_all_cut_of_min_degree_and_large_cut
#print axioms _root_.FleetFactorCutsGuard.relation_all_cut_of_min_degree_and_large_cut_guard
#print axioms _root_.FleetFactorCuts.subtype_edge_all_cut_of_min_degree_and_large_cut
#print axioms _root_.FleetFactorCutsGuard.subtype_edge_all_cut_of_min_degree_and_large_cut_guard
#print axioms _root_.FleetFactorCuts.exists_matching_pool_of_min_degree_and_large_cut
#print axioms _root_.FleetFactorCutsGuard.exists_matching_pool_of_min_degree_and_large_cut_guard
