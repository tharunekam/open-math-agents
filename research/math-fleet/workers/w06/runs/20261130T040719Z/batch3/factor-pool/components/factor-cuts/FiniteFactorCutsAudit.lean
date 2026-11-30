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


#print axioms _root_.FleetFactorCuts.matrix_cut_bound
#print axioms _root_.FleetFactorCutsGuard.matrix_cut_bound_guard
#print axioms _root_.FleetFactorCuts.relation_all_cut_of_min_degree_and_large_cut
#print axioms _root_.FleetFactorCutsGuard.relation_all_cut_of_min_degree_and_large_cut_guard
#print axioms _root_.FleetFactorCuts.subtype_edge_all_cut_of_min_degree_and_large_cut
#print axioms _root_.FleetFactorCutsGuard.subtype_edge_all_cut_of_min_degree_and_large_cut_guard
