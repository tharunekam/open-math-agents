import W08CountSupport
import W08DensePairs
import W08TriBound12
import W08FanMultiplicity
import W08EnhancedBudget
import W08HyperbolaSupport

/-!
# Concrete aggregate budgets for a single geometric radius coloring

UNCOMPILED research source until an exact hosted kernel check and the declared
allowed-axiom reports pass. All geometric predicates retain their original definitions.
No one-dense hypothesis, catalogue target, or whole proof module is imported.

The clean-five-set witnesses and finite-sum argument are adapted from
OMA.DenseMany.rainbow_refined in the original R3 reduction, pinned to project
commit 9022c04362ddea54f83818720ab39cf3251986c7, Git blob
c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3. The local triangle bound is replaced
by W08RecoveryTriBound12.tri_bound12; the rich family is identified with the
all-equal family using the actual geometric closure. W08CountSupport supplies
the original generic fan and chord-deficit bounds. See the accompanying notes.

Source credits: @bnb9001; shadow/link counting by Marcus Buffett (#4926) and
@lettucrisp (#25886), with original geometry by @ivillar (#4882) and @Genbox
(#1550). The elementary four-distinct-label proof is retained from the pinned
H2 proof, Git blob 9cf22fba4fa993d5aef5db05692f061aa59cfe4e.
-/

open Finset OMA.DenseMany EuclideanGeometry Erdos827
open scoped Classical EuclideanGeometry

noncomputable section

namespace W08AggregateBudget

/-- Preserve both exact filter decisions while transporting a named predicate. -/
private theorem filter_transport {β : Type*} (s t : Finset β)
    (p q : β → Prop) (dp : DecidablePred p) (dq : DecidablePred q)
    (sets : s = t) (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter β p dp s = @Finset.filter β q dq t := by
  subst t
  exact @_root_.Finset.filter_congr β p q dp dq s h

variable {α : Type*} [DecidableEq α]

/-- Four-sets containing a collision of the actual triangle colors. -/
def BadFoursets (X : Finset α) (c : Finset α → ℝ) : Finset (Finset α) :=
  (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))

/-- Five-sets containing no bad four-set; they may still contain collisions
between triangles whose intersection has exactly one point. -/
def CleanFive (X : Finset α) (c : Finset α → ℝ) : Finset (Finset α) :=
  (X.powersetCard 5).filter (fun Y => ¬ ∃ Q ∈ BadFoursets X c, Q ⊆ Y)

def BadCount (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  (BadFoursets X c).card

def AdjCount (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  (_root_.W08PairAggregation.SharedEdgePairs X c).card

def TwoTwoCount (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ((X.powersetCard 4).filter
    (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) c)).card

def AllEqualCount (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ((X.powersetCard 4).filter
    (fun Q => _root_.W08Multiplicity.AllEqual (Q.powersetCard 3) c)).card

/-- The original sum of ordered-pair deficits over fixed chords. -/
def ChordDeficit (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ B ∈ X.powersetCard 2,
    (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)

/-- The count in the original generic fan inequality. -/
def ColorFanIncidence (X : Finset α) (c : Finset α → ℝ) : ℕ :=
  ∑ a ∈ X, (((X.erase a).powersetCard 4).filter
    (fun Q => _root_.OMA.FanCount.cycC c a Q)).card

/-- The independent actual geometric incidence count. -/
def GeometricFanIncidence (X : Finset ℝ²) : ℕ :=
  ∑ a ∈ X, (((X.erase a).powersetCard 4).filter
    (fun Q => _root_.W08FanMultiplicity.FanCycle a Q)).card

/-- All primitive aggregate budgets for the same coloring. The only extra
structural input is the explicitly stated four-face completion property. -/
theorem coloring_budgets (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (no : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    (closed : ∀ Q ∈ X.powersetCard 4,
      _root_.W08Multiplicity.ThreeClosed (Q.powersetCard 3) c) :
    389277 ≤ (CleanFive X c).card + 25 * BadCount X c ∧
    AdjCount X c + ChordDeficit X c ≤ 22644 ∧
    AdjCount X c = 2 * BadCount X c + 2 * TwoTwoCount X c + 10 * AllEqualCount X c ∧
    2 * (CleanFive X c).card + 4 * AdjCount X c ≤
      279720 + _root_.W08DensePairs.Excess X c + 12 * AllEqualCount X c ∧
    2 * (CleanFive X c).card + 6 * AdjCount X c ≤
      303030 + _root_.W08DensePairs.Excess X c + 24 * AllEqualCount X c +
        4 * ColorFanIncidence X c := by
  set D := (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))) with hD
  set E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D, d⊆Y with hEdef
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have pick (Y : Finset α) (hY : Y ∈ E) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY5
    have hb := no Y yx sy
    simp only [Set.InjOn, not_forall] at hb
    obtain ⟨p, hp, q, hq, col, ne⟩ := hb
    obtain ⟨py, sp⟩ := mem_powersetCard.mp (mem_coe.mp hp)
    obtain ⟨qy, sq⟩ := mem_powersetCard.mp (mem_coe.mp hq)
    have un : p ∪ q ⊆ Y := union_subset py qy
    have u := card_union_add_card_inter p q
    have le3 : (p ∩ q).card ≤ 2 := by
      by_contra h
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (e1.symm.trans e2)
    have not2 : (p ∩ q).card ≠ 2 := by
      intro h2
      apply nod
      refine ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans yx, by omega⟩, ?_⟩, un⟩
      intro inj
      exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, sq⟩) col)
    have le5 := card_le_card un
    refine ⟨p, q, mem_powersetCard.mpr ⟨py.trans yx, sp⟩, mem_powersetCard.mpr ⟨qy.trans yx, sq⟩,
      col, by omega, eq_of_subset_of_card_le un (by omega)⟩
  choose! p q pair using pick
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have clean : ∀ Y ∈ E, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3, g ≠ h → c g = c h →
      (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY g hg h hh ne col c4 sub
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    apply nod
    refine ⟨g ∪ h, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨sub.trans (mem_powersetCard.mp hY5).1, c4⟩, ?_⟩, sub⟩
    intro inj
    exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hg).2⟩)
      (mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hh).2⟩) col)
  have valid (a : α) (ha : a ∈ X) :
      ∀ Y ∈ Ea a, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧
        c (p Y) = c (q Y) ∧ p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y := by
    intro Y hY
    obtain ⟨hYE, aI⟩ := mem_filter.mp hY
    obtain ⟨p3, q3, col, i1, un⟩ := pair Y hYE
    obtain ⟨b, hb⟩ := card_eq_one.mp i1
    rw [hb, mem_singleton] at aI
    rw [← aI] at hb
    exact ⟨p3, q3, col, hb, un⟩
  have cleanEa (a : α) :
      ∀ Y ∈ Ea a, ∀ g ∈ X.powersetCard 3, ∀ h ∈ X.powersetCard 3,
        g ≠ h → c g = c h → (g ∪ h).card = 4 → ¬ g ∪ h ⊆ Y := by
    intro Y hY
    exact clean Y (mem_filter.mp hY).1
  have vb (a : α) (ha : a ∈ X) :=
    _root_.OMA.DenseMany.vertex_bound X c hX edges ha (Ea a) p q
      (valid a ha) (cleanEa a)
  have vb4 (a : α) (ha : a ∈ X) :=
    _root_.OMA.FanCount.vertex_bound4 X c hX edges ha (Ea a) p q
      (valid a ha) (cleanEa a)
  -- summing over vertices
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = _
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y)]
    rw [card_eq_sum_ones E]
    apply sum_congr rfl
    intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := pair Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z
      simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have sumA : 2 * (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card ≤ ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card := by
    have step (a : α) : ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3) ((fun v2ₑ v3ₑ => (a ∈ v2ₑ ∧ a ∈ v3ₑ ∧ v2ₑ ≠ v3ₑ ∧ c v2ₑ = c v3ₑ ∧ (v2ₑ ∩ v3ₑ).card = 2)))]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter ((fun v3ₑ => (a ∈ g ∧ a ∈ v3ₑ ∧ g ≠ v3ₑ ∧ c g = c v3ₑ ∧ (g ∩ v3ₑ).card = 2)))).card = 0 := by
        apply sum_eq_zero
        intro g hg
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl
      intro g hg
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3) (fun a x => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2))]
    rw [card_eq_sum_ones, mul_sum]
    have hsub : (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2) ⊆
        X.powersetCard 3 ×ˢ X.powersetCard 3 := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset hsub)
    apply sum_le_sum
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, -⟩ := mem_product.mp hx
    have : X.filter (fun a => (a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)) = x.1 ∩ x.2 := by
      ext z
      simp only [mem_filter, mem_inter]
      constructor
      · intro h; exact ⟨h.2.1, h.2.2.1⟩
      · intro h
        exact ⟨(mem_powersetCard.mp h1).1 h.1, h.1, h.2, Ne.symm ne, col.symm, int⟩
    rw [this, int]
    omega
  have sumN : ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
      256410 + ∑ a ∈ X, ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
    have per (a : α) (ha : a ∈ X) :
        ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 1) ≤
        6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) := by
      calc _ ≤ ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (11 + (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
            sum_le_sum (fun g _ => by omega)
        _ = _ := by rw [sum_add_distrib, sum_const, Gv_card X hX ha, smul_eq_mul]
    calc _ ≤ ∑ a ∈ X, (6930 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)), (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12)) :=
          sum_le_sum per
      _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]
  have sumT : ∑ a ∈ X, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))).card
      ≤ 12 * (((X.powersetCard 4).filter (fun Q₀ => 6 ≤ ((((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).filter (fun x₁ => x₁.1 ∪ x₁.2 = Q₀)).card))).card := by
    refine le_trans (le_of_eq ?_) (_root_.W08RecoveryTriBound12.tri_bound12 X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2)))).card ∧ ¬ (∃ w₁ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), ∃ w₂ ∈ ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun w₀ => (a ∈ g ∧ a ∈ w₀ ∧ g ≠ w₀ ∧ c g = c w₀ ∧ (g ∩ w₀).card = 2))), w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2))]
    apply sum_congr rfl
    intro a _
    rw [filter_filter]
  have rich := congrArg Finset.card
    (_root_.W08PairAggregation.rich_foursets_eq_all_equal X c closed)
  change ((X.powersetCard 4).filter (fun Q => 6 ≤
    (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).filter
      (fun x => x.1 ∪ x.2 = Q)).card)).card = AllEqualCount X c at rich
  rw [rich] at sumT
  have total := sum_le_sum vb
  have total4 := sum_le_sum vb4
  simp only [sum_add_distrib, ← mul_sum, sum_const, hX, smul_eq_mul, sumE] at total total4
  have shadow := _root_.OMA.DenseMany.shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not
    (s := X.powersetCard 5) (fun Y => ∃ d ∈ D, d ⊆ Y)
  rw [← hEdef, card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have shadowFinal : 389277 ≤ (CleanFive X c).card + 25 * BadCount X c := by
    change 389277 ≤ E.card + 25 * D.card
    omega
  have cap : AdjCount X c + ChordDeficit X c ≤ 22644 := by
    exact _root_.OMA.DenseManyDef.adj_upper_def X c hX edges
  have badEq : ((X.powersetCard 4).filter
      (fun Q => _root_.W08Multiplicity.Bad (Q.powersetCard 3) c)).card = D.card := by
    apply congrArg Finset.card
    rw [hD]
    apply filter_transport
    · rfl
    · intro Q hQ
      rfl
  have collision := _root_.W08PairAggregation.global_count_identity X c closed
  rw [badEq] at collision
  have collisionFinal : AdjCount X c =
      2 * BadCount X c + 2 * TwoTwoCount X c + 10 * AllEqualCount X c := by
    exact collision
  have refined : 2 * E.card + 4 * AdjCount X c ≤
      279720 + _root_.W08DensePairs.Excess X c + 12 * AllEqualCount X c := by
    dsimp only [AdjCount, _root_.W08PairAggregation.SharedEdgePairs, _root_.W08DensePairs.Excess]
    omega
  have fan : 2 * E.card + 6 * AdjCount X c ≤
      303030 + _root_.W08DensePairs.Excess X c + 24 * AllEqualCount X c +
        4 * ColorFanIncidence X c := by
    dsimp only [AdjCount, _root_.W08PairAggregation.SharedEdgePairs,
      _root_.W08DensePairs.Excess, ColorFanIncidence]
    omega
  exact ⟨shadowFinal, cap, collisionFinal, refined, fan⟩

private theorem four_distinct {b₁ b₂ b₃ b₄ : ℝ²} (h : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : ℝ²) : ({x, y, z} : Finset ℝ²).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset ℝ²) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

/-- The generic fan-cycle predicate is the actual geometric one on an
external-apex four-set. Every triangle is checked to have three distinct
points inside X before the realization equivalence is used. -/
theorem color_fan_iff_geometric (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r)
    {a : ℝ²} (ha : a ∈ X) {Q : Finset ℝ²}
    (hQ : Q ∈ (X.erase a).powersetCard 4) :
    _root_.OMA.FanCount.cycC c a Q ↔ _root_.W08FanMultiplicity.FanCycle a Q := by
  classical
  obtain ⟨Qe, Q4⟩ := mem_powersetCard.mp hQ
  have QX : Q ⊆ X := Qe.trans (erase_subset a X)
  have outside : a ∉ Q := fun h => notMem_erase a X (Qe h)
  have triple (x y : ℝ²) (hx : x ∈ Q) (hy : y ∈ Q) (xy : x ≠ y) (r : ℝ) :
      c {a, x, y} = r ↔ _root_.Erdos827.OnCircleOfRadius {a, x, y} r := by
    have ax : a ≠ x := fun e => outside (by rw [e]; exact hx)
    have ay : a ≠ y := fun e => outside (by rw [e]; exact hy)
    apply realizes _ ?_ ?_ r
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ha
      · exact QX hx
      · exact QX hy
    · exact card_eq_three.mpr ⟨a, x, y, ax, ay, xy, rfl⟩
  have tracks (r : ℝ) (b₁ b₂ b₃ b₄ : ℝ²)
      (e : Q = {b₁, b₂, b₃, b₄}) :
      (c {a, b₁, b₂} = r ↔ _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r) ∧
      (c {a, b₂, b₃} = r ↔ _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r) ∧
      (c {a, b₃, b₄} = r ↔ _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r) ∧
      (c {a, b₄, b₁} = r ↔ _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r) := by
    have labels : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4 := by
      rw [← e]
      exact Q4
    obtain ⟨d12, d13, d14, d23, d24, d34⟩ := four_distinct labels
    have b1 : b₁ ∈ Q := by rw [e]; simp
    have b2 : b₂ ∈ Q := by rw [e]; simp
    have b3 : b₃ ∈ Q := by rw [e]; simp
    have b4 : b₄ ∈ Q := by rw [e]; simp
    exact ⟨triple b₁ b₂ b1 b2 d12 r, triple b₂ b₃ b2 b3 d23 r,
      triple b₃ b₄ b3 b4 d34 r, triple b₄ b₁ b4 b1 d14.symm r⟩
  constructor
  · rintro ⟨r, b₁, b₂, b₃, b₄, e, c12, c23, c34, c41⟩
    obtain ⟨t12, t23, t34, t41⟩ := tracks r b₁ b₂ b₃ b₄ e
    exact ⟨r, b₁, b₂, b₃, b₄, e, t12.mp c12, t23.mp c23, t34.mp c34, t41.mp c41⟩
  · rintro ⟨r, b₁, b₂, b₃, b₄, e, c12, c23, c34, c41⟩
    obtain ⟨t12, t23, t34, t41⟩ := tracks r b₁ b₂ b₃ b₄ e
    exact ⟨r, b₁, b₂, b₃, b₄, e, t12.mpr c12, t23.mpr c23, t34.mpr c34, t41.mpr c41⟩

/-- Equality of the full incidence counts, with external-apex membership
preserved. Radius and ordering witnesses are not counted separately. -/
theorem color_fan_incidence_eq_geometric (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    ColorFanIncidence X c = GeometricFanIncidence X := by
  classical
  unfold ColorFanIncidence GeometricFanIncidence
  apply sum_congr rfl
  intro a ha
  apply congrArg Finset.card
  apply filter_congr
  intro Q hQ
  exact color_fan_iff_geometric X c realizes ha hQ

/-- One actual radius coloring witnesses every primitive budget, the exact
geometric incidence equality, and both quantitative consequences. The input
excludes a five-set with distinct actual circumradii. -/
theorem geometric_budgets (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    ∃ c : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r,
        c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) ∧
      (∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) ∧
      (389277 ≤ (CleanFive X c).card + 25 * BadCount X c) ∧
      (AdjCount X c + ChordDeficit X c ≤ 22644) ∧
      (AdjCount X c = 2 * BadCount X c + 2 * TwoTwoCount X c + 10 * AllEqualCount X c) ∧
      (2 * (CleanFive X c).card + 4 * AdjCount X c ≤
        279720 + _root_.W08DensePairs.Excess X c + 12 * AllEqualCount X c) ∧
      (2 * (CleanFive X c).card + 6 * AdjCount X c ≤
        303030 + _root_.W08DensePairs.Excess X c + 24 * AllEqualCount X c +
          4 * GeometricFanIncidence X) ∧
      (ColorFanIncidence X c = GeometricFanIncidence X) ∧
      (GeometricFanIncidence X ≤ 33 * TwoTwoCount X c) ∧
      (23310 + 21 * ChordDeficit X c + 50 * TwoTwoCount X c + 238 * AllEqualCount X c ≤
        _root_.W08DensePairs.Excess X c) ∧
      (45288 + 19 * ChordDeficit X c + 226 * AllEqualCount X c ≤
        _root_.W08DensePairs.Excess X c + 82 * TwoTwoCount X c) ∧
      (31660 ≤ _root_.W08DensePairs.Excess X c) ∧
      (37 ≤ _root_.W08DensePairs.DensePairCount X c) := by
  classical
  obtain ⟨c, realizes, edges, closed⟩ :=
    _root_.W08GeometryBridge.radius_coloring_threeClosed X gp
  have no : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    intro Y yx sy injective
    apply noRainbow
    refine ⟨Y, yx, sy, ?_⟩
    intro T ty U uy st su ne r hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty, st⟩) (mem_powersetCard.mpr ⟨uy, su⟩)
      (((realizes T (ty.trans yx) st r).mpr hr).trans
        ((realizes U (uy.trans yx) su r).mpr hs).symm)
  obtain ⟨shadow, cap, collision, refined, fan⟩ :=
    coloring_budgets X c hX edges no closed
  have same := color_fan_incidence_eq_geometric X c realizes
  rw [same] at fan
  have cycles : GeometricFanIncidence X ≤ 33 * TwoTwoCount X c := by
    exact _root_.W08FanMultiplicity.fan_incidence_le_33_twoTwo X hX c gp realizes
  have base : 23310 + 21 * ChordDeficit X c + 50 * TwoTwoCount X c +
      238 * AllEqualCount X c ≤ _root_.W08DensePairs.Excess X c := by
    omega
  have enhanced := _root_.W08EnhancedBudget.fan_budget_from_counts
    (CleanFive X c).card (BadCount X c) (AdjCount X c) (TwoTwoCount X c)
    (AllEqualCount X c) (_root_.W08DensePairs.Excess X c) (ChordDeficit X c)
    (GeometricFanIncidence X) shadow fan collision cap cycles
  have lower := _root_.W08EnhancedBudget.excess_ge_31660
    (_root_.W08DensePairs.Excess X c) (ChordDeficit X c)
    (TwoTwoCount X c) (AllEqualCount X c) base enhanced
  have denseCap := _root_.W08DensePairs.excess_le_densePairCount X c hX edges
  have dense := _root_.W08EnhancedBudget.dense_count_ge_37
    (_root_.W08DensePairs.Excess X c) (ChordDeficit X c)
    (TwoTwoCount X c) (AllEqualCount X c) (_root_.W08DensePairs.DensePairCount X c)
    base enhanced denseCap
  exact ⟨c, realizes, edges, shadow, cap, collision, refined, fan,
    same, cycles, base, enhanced, lower, dense⟩

/-- The resulting excess threshold stated entirely in the original geometric
predicate, independently of any coloring or aggregate-count abbreviation. -/
theorem geometric_excess_ge_31660 (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    31660 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r : ℝ, _root_.Erdos827.OnCircleOfRadius T r ∧
          _root_.Erdos827.OnCircleOfRadius U r)).card - 12) := by
  obtain ⟨c, realizes, edges, shadow, cap, collision, refined, fan,
    same, cycles, base, enhanced, lower, dense⟩ := geometric_budgets X hX gp noRainbow
  rw [← _root_.W08DensePairs.excess_eq_geometric X c realizes]
  exact lower

end W08AggregateBudget

/-! Independent expanded guards. The local lets in the primitive statement
spell out every counted family; they do not reuse the candidate count
definitions or infer a specification from the candidate theorem. -/
namespace W08AggregateBudgetGuards

private theorem clean_expansion {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) :
    _root_.W08AggregateBudget.CleanFive X c =
      (X.powersetCard 5).filter (fun Y => ¬ ∃ Q ∈
        (X.powersetCard 4).filter
          (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α))), Q ⊆ Y) := by
  ext Y
  simp only [_root_.W08AggregateBudget.CleanFive,
    _root_.W08AggregateBudget.BadFoursets, mem_filter]

private theorem bad_expansion {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) :
    _root_.W08AggregateBudget.BadCount X c =
      ((X.powersetCard 4).filter
        (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))).card := by
  unfold _root_.W08AggregateBudget.BadCount _root_.W08AggregateBudget.BadFoursets
  apply congrArg Finset.card
  ext Q
  simp only [mem_filter]

private theorem adj_expansion {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) :
    _root_.W08AggregateBudget.AdjCount X c =
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card := by
  unfold _root_.W08AggregateBudget.AdjCount _root_.W08PairAggregation.SharedEdgePairs
  apply congrArg Finset.card
  ext x
  simp only [mem_filter]

private theorem twoTwo_expansion {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) :
    _root_.W08AggregateBudget.TwoTwoCount X c =
      ((X.powersetCard 4).filter
        (fun Q => ∀ T ∈ Q.powersetCard 3,
          ((Q.powersetCard 3).filter (fun U => c U = c T)).card = 2)).card := by
  unfold _root_.W08AggregateBudget.TwoTwoCount
  apply congrArg Finset.card
  ext Q
  simp only [mem_filter]
  apply and_congr Iff.rfl
  unfold _root_.W08Multiplicity.TwoTwo
  apply forall_congr'
  intro T
  apply forall_congr'
  intro hT
  apply iff_of_eq
  apply congrArg (fun n : ℕ => n = 2)
  apply congrArg Finset.card
  ext U
  simp only [mem_filter]

private theorem allEqual_expansion {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) :
    _root_.W08AggregateBudget.AllEqualCount X c =
      ((X.powersetCard 4).filter
        (fun Q => ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, c T = c U)).card := by
  unfold _root_.W08AggregateBudget.AllEqualCount
  apply congrArg Finset.card
  apply _root_.W08AggregateBudget.filter_transport
  · rfl
  · intro Q hQ
    rfl

private theorem deficit_expansion {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) :
    _root_.W08AggregateBudget.ChordDeficit X c =
      ∑ B ∈ X.powersetCard 2, (34 -
        ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter
          (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) := by
  unfold _root_.W08AggregateBudget.ChordDeficit
  apply sum_congr rfl
  intro B hB
  apply congrArg (fun n : ℕ => 34 - n)
  apply congrArg Finset.card
  ext x
  simp only [mem_filter]

private theorem excess_expansion {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) :
    _root_.W08DensePairs.Excess X c =
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun U => c U = c T)).card - 12) := by
  unfold _root_.W08DensePairs.Excess
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro T hT
  apply congrArg (fun n : ℕ => n - 12)
  apply congrArg Finset.card
  ext U
  simp only [mem_filter]

private theorem color_fan_expansion {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) :
    _root_.W08AggregateBudget.ColorFanIncidence X c =
      ∑ a ∈ X, (((X.erase a).powersetCard 4).filter
        (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α, Q = {b₁, b₂, b₃, b₄} ∧
          c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
          c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card := by
  unfold _root_.W08AggregateBudget.ColorFanIncidence
  apply sum_congr rfl
  intro a ha
  apply congrArg Finset.card
  apply _root_.W08AggregateBudget.filter_transport
  · rfl
  · intro Q hQ
    rfl

theorem primitive_budget_explicit {α : Type*} [DecidableEq α]
    (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r,
      ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2)
    (no : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    (closed : ∀ Q ∈ X.powersetCard 4,
      ∀ A ∈ Q.powersetCard 3, ∀ B ∈ Q.powersetCard 3, ∀ C ∈ Q.powersetCard 3,
        A ≠ B → A ≠ C → B ≠ C → c A = c B → c A = c C →
        ∀ D ∈ Q.powersetCard 3, c A = c D) :
    let D := (X.powersetCard 4).filter
      (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    let E := (X.powersetCard 5).filter (fun Y => ¬ ∃ Q ∈ D, Q ⊆ Y)
    let A := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card
    let deficit := ∑ B ∈ X.powersetCard 2, (34 -
      ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
        ((X.powersetCard 3).filter (B ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
    let d22 := ((X.powersetCard 4).filter
      (fun Q => ∀ T ∈ Q.powersetCard 3,
        ((Q.powersetCard 3).filter (fun U => c U = c T)).card = 2)).card
    let d4 := ((X.powersetCard 4).filter
      (fun Q => ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, c T = c U)).card
    let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 12)
    let I := ∑ a ∈ X, (((X.erase a).powersetCard 4).filter
      (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α, Q = {b₁, b₂, b₃, b₄} ∧
        c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
        c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    (389277 ≤ E.card + 25 * D.card) ∧
    (A + deficit ≤ 22644) ∧
    (A = 2 * D.card + 2 * d22 + 10 * d4) ∧
    (2 * E.card + 4 * A ≤ 279720 + EX + 12 * d4) ∧
    (2 * E.card + 6 * A ≤ 303030 + EX + 24 * d4 + 4 * I) := by
  dsimp only
  simpa only [clean_expansion, bad_expansion, adj_expansion,
    twoTwo_expansion, allEqual_expansion, deficit_expansion,
    excess_expansion, color_fan_expansion] using
    (_root_.W08AggregateBudget.coloring_budgets X c hX edges no closed)

theorem fan_equivalence_explicit (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r)
    {a : ℝ²} (ha : a ∈ X) {Q : Finset ℝ²}
    (hQ : Q ∈ (X.erase a).powersetCard 4) :
    (∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
      c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r) ↔
    (∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
      _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
      _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
      _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
      _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r) := by
  exact _root_.W08AggregateBudget.color_fan_iff_geometric X c realizes ha hQ

theorem same_coloring_thresholds_explicit (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    ∃ c : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r,
        c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) ∧
      (∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) ∧
      (31660 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 12)) ∧
      (37 ≤ ∑ a ∈ X,
        ((((X.powersetCard 3).filter (a ∈ ·)).image c).filter
          (fun r => 13 ≤ (((X.erase a).powersetCard 2).filter
            (fun B => c (insert a B) = r)).card)).card) := by
  obtain ⟨c, realizes, edges, shadow, cap, collision, refined, fan,
    same, cycles, base, enhanced, lower, dense⟩ :=
    _root_.W08AggregateBudget.geometric_budgets X hX gp noRainbow
  have dense_expansion : _root_.W08DensePairs.DensePairCount X c =
      ∑ a ∈ X, ((((X.powersetCard 3).filter (a ∈ ·)).image c).filter
        (fun r => 13 ≤ (((X.erase a).powersetCard 2).filter
          (fun B => c (insert a B) = r)).card)).card := by
    unfold _root_.W08DensePairs.DensePairCount
    apply sum_congr rfl
    intro a ha
    apply congrArg Finset.card
    ext r
    simp only [_root_.W08DensePairs.DenseRadii, mem_filter]
    apply and_congr Iff.rfl
    apply iff_of_eq
    apply congrArg (fun n : ℕ => 13 ≤ n)
    apply congrArg Finset.card
    ext B
    simp only [_root_.W08DensePairs.LinkClass, mem_filter]
  rw [excess_expansion] at lower
  rw [dense_expansion] at dense
  exact ⟨c, realizes, edges, lower, dense⟩

theorem geometric_excess_explicit (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    31660 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r : ℝ, _root_.Erdos827.OnCircleOfRadius T r ∧
          _root_.Erdos827.OnCircleOfRadius U r)).card - 12) :=
  _root_.W08AggregateBudget.geometric_excess_ge_31660 X hX gp noRainbow

end W08AggregateBudgetGuards

end

#print axioms _root_.W08AggregateBudget.coloring_budgets
#print axioms _root_.W08AggregateBudget.color_fan_iff_geometric
#print axioms _root_.W08AggregateBudget.color_fan_incidence_eq_geometric
#print axioms _root_.W08AggregateBudget.geometric_budgets
#print axioms _root_.W08AggregateBudget.geometric_excess_ge_31660
#print axioms _root_.W08AggregateBudgetGuards.primitive_budget_explicit
#print axioms _root_.W08AggregateBudgetGuards.fan_equivalence_explicit
#print axioms _root_.W08AggregateBudgetGuards.same_coloring_thresholds_explicit
#print axioms _root_.W08AggregateBudgetGuards.geometric_excess_explicit


/-!
## Stronger hyperbola-count bridge

This appended stage uses the separately frozen 29/7 hyperbola disjunction
and weighted scalar budget. Existing theorem and guard bodies above are
preserved. This stage remains uncompiled until its exact dependency versions
and all corresponding reports pass the hosted checker.
-/

noncomputable section

namespace W08AggregateBudget

/-- Number of actual four-sets supporting at least one external geometric
fan apex. Each four-set is counted once, without apex multiplicity. -/
def GeometricFanSupport (X : Finset ℝ²) : ℕ :=
  ((X.powersetCard 4).filter
    (fun Q => ∃ a ∈ X, a ∉ Q ∧ _root_.W08FanMultiplicity.FanCycle a Q)).card

/-- The strengthened source disjunction transferred to the independently
named actual geometric incidence and support counts. -/
theorem geometric_hyperbola_disjunction (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²)) :
    GeometricFanIncidence X ≤ 29 * GeometricFanSupport X ∨
    GeometricFanIncidence X ≤ 33 * min (GeometricFanSupport X) 153 +
      7 * (GeometricFanSupport X - 153) := by
  have incidence_eq :
      (∑ a ∈ X, (((X.erase a).powersetCard 4).filter
        (fun Q => _root_.OMA.FanHyperbola.cycP a Q)).card) =
      GeometricFanIncidence X := by
    unfold GeometricFanIncidence
    apply sum_congr rfl
    intro a ha
    apply congrArg Finset.card
    apply filter_transport
    · rfl
    · intro Q hQ
      rfl
  have support_eq :
      ((X.powersetCard 4).filter
        (fun Q => ∃ a ∈ X, a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)).card =
      GeometricFanSupport X := by
    unfold GeometricFanSupport
    apply congrArg Finset.card
    apply filter_transport
    · rfl
    · intro Q hQ
      rfl
  have candidate := _root_.OMA.FanHyperbola.main_ineq_29_7 X hX gp
  rw [incidence_eq, support_eq] at candidate
  exact candidate

/-- One radius coloring simultaneously satisfies the actual support bound,
the raw fan budget, the weighted 32742 bound, and the actual dense-pair
threshold. It is exactly the coloring used by the preceding primitive budgets. -/
theorem geometric_strong_budgets (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    ∃ c : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r,
        c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) ∧
      (∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) ∧
      (GeometricFanSupport X ≤ TwoTwoCount X c) ∧
      (GeometricFanIncidence X ≤ 29 * GeometricFanSupport X ∨
        GeometricFanIncidence X ≤ 33 * min (GeometricFanSupport X) 153 +
          7 * (GeometricFanSupport X - 153)) ∧
      (45288 + 19 * ChordDeficit X c + 50 * TwoTwoCount X c + 226 * AllEqualCount X c ≤
        _root_.W08DensePairs.Excess X c + 4 * GeometricFanIncidence X) ∧
      (32742 + 19 * ChordDeficit X c + 226 * AllEqualCount X c ≤
        _root_.W08DensePairs.Excess X c) ∧
      (38 ≤ _root_.W08DensePairs.DensePairCount X c) := by
  obtain ⟨c, realizes, edges, shadow, cap, collision, refined, fan,
    same, cycles, base, enhanced, lower, dense⟩ := geometric_budgets X hX gp noRainbow
  have support : GeometricFanSupport X ≤ TwoTwoCount X c := by
    exact _root_.W08FanMultiplicity.fan_support_le_twoTwo X c gp realizes
  have hyperbola := geometric_hyperbola_disjunction X hX gp
  have raw_fan : 45288 + 19 * ChordDeficit X c + 50 * TwoTwoCount X c +
      226 * AllEqualCount X c ≤
      _root_.W08DensePairs.Excess X c + 4 * GeometricFanIncidence X := by
    omega
  have weighted := _root_.W08EnhancedBudget.hyperbola_budget_weighted
    (_root_.W08DensePairs.Excess X c) (ChordDeficit X c)
    (TwoTwoCount X c) (AllEqualCount X c) (GeometricFanIncidence X)
    (GeometricFanSupport X) base raw_fan support hyperbola
  have dense_cap := _root_.W08DensePairs.excess_le_densePairCount X c hX edges
  have many := _root_.W08EnhancedBudget.hyperbola_dense_count_ge_38
    (_root_.W08DensePairs.Excess X c) (ChordDeficit X c)
    (TwoTwoCount X c) (AllEqualCount X c) (GeometricFanIncidence X)
    (GeometricFanSupport X) (_root_.W08DensePairs.DensePairCount X c)
    base raw_fan support hyperbola dense_cap
  exact ⟨c, realizes, edges, support, hyperbola, raw_fan, weighted, many⟩

/-- The stronger excess threshold in the original geometric predicates,
with no coloring or count abbreviation in the conclusion. -/
theorem geometric_excess_ge_32742 (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    32742 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r : ℝ, _root_.Erdos827.OnCircleOfRadius T r ∧
          _root_.Erdos827.OnCircleOfRadius U r)).card - 12) := by
  obtain ⟨c, realizes, edges, support, hyperbola, raw_fan, weighted, many⟩ :=
    geometric_strong_budgets X hX gp noRainbow
  have lower : 32742 ≤ _root_.W08DensePairs.Excess X c := by omega
  rw [← _root_.W08DensePairs.excess_eq_geometric X c realizes]
  exact lower

end W08AggregateBudget

namespace W08AggregateBudgetGuards

/-- Independent literal definitions of both geometric counts. -/
theorem hyperbola_disjunction_explicit (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²)) :
    let I : ℕ := ∑ a ∈ X, (((X.erase a).powersetCard 4).filter
      (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)).card
    let P : ℕ := ((X.powersetCard 4).filter
      (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
        Q = {b₁, b₂, b₃, b₄} ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)).card
    I ≤ 29 * P ∨ I ≤ 33 * min P 153 + 7 * (P - 153) := by
  dsimp only
  have incidence_eq : _root_.W08AggregateBudget.GeometricFanIncidence X =
      ∑ a ∈ X, (((X.erase a).powersetCard 4).filter
        (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
          _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
          _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
          _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
          _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)).card := by
    unfold _root_.W08AggregateBudget.GeometricFanIncidence
    apply sum_congr rfl
    intro a ha
    apply congrArg Finset.card
    apply _root_.W08AggregateBudget.filter_transport
    · rfl
    · intro Q hQ
      rfl
  have support_eq : _root_.W08AggregateBudget.GeometricFanSupport X =
      ((X.powersetCard 4).filter
        (fun Q => ∃ a ∈ X, a ∉ Q ∧ ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
          Q = {b₁, b₂, b₃, b₄} ∧
          _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
          _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
          _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
          _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)).card := by
    unfold _root_.W08AggregateBudget.GeometricFanSupport
    apply congrArg Finset.card
    apply _root_.W08AggregateBudget.filter_transport
    · rfl
    · intro Q hQ
      rfl
  have candidate := _root_.W08AggregateBudget.geometric_hyperbola_disjunction X hX gp
  rw [incidence_eq, support_eq] at candidate
  exact candidate

private theorem dense_pair_expansion_strong (X : Finset ℝ²) (c : Finset ℝ² → ℝ) :
    _root_.W08DensePairs.DensePairCount X c =
      ∑ a ∈ X, ((((X.powersetCard 3).filter (a ∈ ·)).image c).filter
        (fun r => 13 ≤ (((X.erase a).powersetCard 2).filter
          (fun B => c (insert a B) = r)).card)).card := by
  unfold _root_.W08DensePairs.DensePairCount
  apply sum_congr rfl
  intro a ha
  apply congrArg Finset.card
  ext r
  simp only [_root_.W08DensePairs.DenseRadii, mem_filter]
  apply and_congr Iff.rfl
  apply iff_of_eq
  apply congrArg (fun n : ℕ => 13 ≤ n)
  apply congrArg Finset.card
  ext B
  simp only [_root_.W08DensePairs.LinkClass, mem_filter]

/-- The actual weighted excess and dense-pair conclusions for one shared
radius coloring, with every count in the conclusion independently expanded. -/
theorem same_coloring_strong_explicit (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    ∃ c : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r,
        c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) ∧
      (∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => c (insert z B) = r)).card ≤ 2) ∧
      (32742 +
        19 * (∑ B ∈ X.powersetCard 2, (34 -
          ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
            ((X.powersetCard 3).filter (B ⊆ ·))).filter
            (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) +
        226 * ((X.powersetCard 4).filter
          (fun Q => ∀ T ∈ Q.powersetCard 3, ∀ U ∈ Q.powersetCard 3, c T = c U)).card ≤
        ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
          ((((X.powersetCard 3).filter (a ∈ ·)).filter
            (fun U => c U = c T)).card - 12)) ∧
      (38 ≤ ∑ a ∈ X,
        ((((X.powersetCard 3).filter (a ∈ ·)).image c).filter
          (fun r => 13 ≤ (((X.erase a).powersetCard 2).filter
            (fun B => c (insert a B) = r)).card)).card) := by
  obtain ⟨c, realizes, edges, support, hyperbola, raw_fan, weighted, many⟩ :=
    _root_.W08AggregateBudget.geometric_strong_budgets X hX gp noRainbow
  rw [deficit_expansion, allEqual_expansion, excess_expansion] at weighted
  rw [dense_pair_expansion_strong] at many
  exact ⟨c, realizes, edges, weighted, many⟩

theorem geometric_excess_32742_explicit (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    32742 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r : ℝ, _root_.Erdos827.OnCircleOfRadius T r ∧
          _root_.Erdos827.OnCircleOfRadius U r)).card - 12) :=
  _root_.W08AggregateBudget.geometric_excess_ge_32742 X hX gp noRainbow

end W08AggregateBudgetGuards

end

#print axioms _root_.W08AggregateBudget.geometric_hyperbola_disjunction
#print axioms _root_.W08AggregateBudget.geometric_strong_budgets
#print axioms _root_.W08AggregateBudget.geometric_excess_ge_32742
#print axioms _root_.W08AggregateBudgetGuards.hyperbola_disjunction_explicit
#print axioms _root_.W08AggregateBudgetGuards.same_coloring_strong_explicit
#print axioms _root_.W08AggregateBudgetGuards.geometric_excess_32742_explicit






