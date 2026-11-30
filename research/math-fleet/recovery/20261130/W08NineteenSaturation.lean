import Mathlib

/-!
# Saturation on nineteen points

UNCOMPILED research source until its exact hosted compiler and allowed-dependency
reports pass. The assumptions are only a nineteen-element set, an arbitrary
triangle coloring, rainbow four-sets, and no rainbow five-set.

The ordered-collision proof is the finite equality argument recorded in
W08ConicBranch-notes.md. Two elementary finite-sum helpers and the structure
of the collision-to-union count adapt OMA.DenseMany in the same fork's R3
reduction (commit 9022c04362ddea54f83818720ab39cf3251986c7, blob
c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3). Original counting credits:
@bnb9001, Marcus Buffett (#4926), and @lettucrisp (#25886).
No geometric assumption or saturation conclusion is supplied as a premise.
-/

open Finset
open scoped Classical BigOperators

noncomputable section

namespace W08NineteenSaturation

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Triangles through an apex. -/
def Triangles (X : Finset α) (a : α) : Finset (Finset α) :=
  (X.powersetCard 3).filter (a ∈ ·)

/-- A color class among triangles through one apex. -/
def TriangleClass (X : Finset α) (c : Finset α → β) (a : α) (r : β) :
    Finset (Finset α) :=
  (Triangles X a).filter (fun T => c T = r)

/-- Actual two-element edges in an apex link color class. -/
def LinkClass (X : Finset α) (c : Finset α → β) (a : α) (r : β) :
    Finset (Finset α) :=
  ((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = r)

/-- The finite palette at one apex. -/
def Palette (X : Finset α) (c : Finset α → β) (a : α) : Finset β :=
  (Triangles X a).image c

/-- Ordered equal-color pairs of distinct triangles meeting at one vertex. -/
def Collisions (X : Finset α) (c : Finset α → β) :
    Finset (Finset α × Finset α) :=
  ((X.powersetCard 3) ×ˢ (X.powersetCard 3)).filter
    (fun p => p.1 ≠ p.2 ∧ c p.1 = c p.2 ∧ (p.1 ∩ p.2).card = 1)

private theorem exchange {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (R : ι → κ → Prop) [∀ i j, Decidable (R i j)] :
    (∑ i ∈ S, (T.filter (R i)).card) =
      ∑ j ∈ T, (S.filter (fun i => R i j)).card := by
  simp only [card_filter]
  exact sum_comm

private theorem card_filter_prod {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (R : ι → κ → Prop) [∀ i j, Decidable (R i j)] :
    ((S ×ˢ T).filter (fun p => R p.1 p.2)).card =
      ∑ i ∈ S, (T.filter (R i)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

private theorem triangle_mem {X : Finset α} {a : α} {T : Finset α}
    (h : T ∈ Triangles X a) : T ⊆ X ∧ T.card = 3 ∧ a ∈ T := by
  obtain ⟨hT, ha⟩ := mem_filter.mp h
  obtain ⟨hTX, hT3⟩ := mem_powersetCard.mp hT
  exact ⟨hTX, hT3, ha⟩

/-- Distinct equally colored triangles cannot share two vertices. -/
theorem equal_color_inter_le_one (X : Finset α) (c : Finset α → β)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    {T U : Finset α} (hT : T ∈ X.powersetCard 3)
    (hU : U ∈ X.powersetCard 3) (hne : T ≠ U) (hc : c T = c U) :
    (T ∩ U).card ≤ 1 := by
  obtain ⟨hTX, hT3⟩ := mem_powersetCard.mp hT
  obtain ⟨hUX, hU3⟩ := mem_powersetCard.mp hU
  have hle3 : (T ∩ U).card ≤ 3 := hT3 ▸ card_le_card inter_subset_left
  have hne3 : (T ∩ U).card ≠ 3 := by
    intro h
    have eT := eq_of_subset_of_card_le
      (inter_subset_left (s₁ := T) (s₂ := U)) (by omega)
    have eU := eq_of_subset_of_card_le
      (inter_subset_right (s₁ := T) (s₂ := U)) (by omega)
    exact hne (eT.symm.trans eU)
  by_contra h
  have hi : (T ∩ U).card = 2 := by omega
  have hu := card_union_add_card_inter T U
  have hfour : (T ∪ U).card = 4 := by omega
  have hinj := rainbow4 (T ∪ U) (union_subset hTX hUX) hfour
  exact hne (hinj
    (mem_powersetCard.mpr ⟨subset_union_left, hT3⟩)
    (mem_powersetCard.mpr ⟨subset_union_right, hU3⟩) hc)

private theorem class_degree_le_one (X : Finset α) (c : Finset α → β)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (a b : α) (hab : a ≠ b) (r : β) :
    ((TriangleClass X c a r).filter (b ∈ ·)).card ≤ 1 := by
  apply card_le_one.mpr
  intro T hT U hU
  obtain ⟨hTc, hbT⟩ := mem_filter.mp hT
  obtain ⟨hUc, hbU⟩ := mem_filter.mp hU
  obtain ⟨hTa, hcT⟩ := mem_filter.mp hTc
  obtain ⟨hUa, hcU⟩ := mem_filter.mp hUc
  obtain ⟨hT3, haT⟩ := mem_filter.mp hTa
  obtain ⟨hU3, haU⟩ := mem_filter.mp hUa
  by_contra hne
  have small := equal_color_inter_le_one X c rainbow4 hT3 hU3 hne
    (hcT.trans hcU.symm)
  have sub : ({a, b} : Finset α) ⊆ T ∩ U := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_inter.mpr ⟨haT, haU⟩
    · rw [mem_singleton.mp hx]
      exact mem_inter.mpr ⟨hbT, hbU⟩
  have large := card_le_card sub
  rw [card_pair hab] at large
  omega

private theorem class_degree_sum (X : Finset α) (c : Finset α → β)
    (a : α) (r : β) :
    (∑ b ∈ X.erase a, ((TriangleClass X c a r).filter (b ∈ ·)).card) =
      2 * (TriangleClass X c a r).card := by
  rw [exchange]
  have each (T : Finset α) (hT : T ∈ TriangleClass X c a r) :
      ((X.erase a).filter (fun b => b ∈ T)).card = 2 := by
    obtain ⟨hTX, hT3, haT⟩ := triangle_mem (mem_filter.mp hT).1
    have eq : (X.erase a).filter (fun b => b ∈ T) = T.erase a := by
      ext b
      simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hTX h.2⟩, h.2⟩⟩
    rw [eq, card_erase_of_mem haT, hT3]
  calc
    (∑ T ∈ TriangleClass X c a r, ((X.erase a).filter (fun b => b ∈ T)).card) =
        ∑ T ∈ TriangleClass X c a r, 2 := sum_congr rfl each
    _ = 2 * (TriangleClass X c a r).card := by
      rw [sum_const, smul_eq_mul, mul_comm]

/-- The rainbow-four condition alone bounds every apex class by nine. -/
theorem triangle_class_le_nine (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    {a : α} (ha : a ∈ X) (r : β) :
    (TriangleClass X c a r).card ≤ 9 := by
  have hs := class_degree_sum X c a r
  have up : (∑ b ∈ X.erase a,
      ((TriangleClass X c a r).filter (b ∈ ·)).card) ≤
      ∑ b ∈ X.erase a, 1 := by
    apply sum_le_sum
    intro b hb
    exact class_degree_le_one X c rainbow4 a b (mem_erase.mp hb).1.symm r
  have h18 : (X.erase a).card = 18 := by rw [card_erase_of_mem ha, hX]
  rw [sum_const, smul_eq_mul, h18] at up
  omega

private theorem triangles_card (X : Finset α) (hX : X.card = 19)
    {a : α} (ha : a ∈ X) : (Triangles X a).card = 153 := by
  have eq : Triangles X a = (X.powersetCard 3).filter ({a} ⊆ ·) := by
    ext T
    simp only [Triangles, mem_filter, singleton_subset_iff]
  rw [eq, card_filter_powersetCard_subset _ _ _
    (singleton_subset_iff.mpr ha) (by simp), hX, card_singleton]
  decide

/-- Every non-rainbow five-set produces both orientations of a collision. -/
theorem collision_lower (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    23256 ≤ (Collisions X c).card := by
  have maps : ∀ p ∈ Collisions X c, p.1 ∪ p.2 ∈ X.powersetCard 5 := by
    intro p hp
    obtain ⟨hp, hne, hc, hi⟩ := mem_filter.mp hp
    obtain ⟨hT, hU⟩ := mem_product.mp hp
    obtain ⟨hTX, hT3⟩ := mem_powersetCard.mp hT
    obtain ⟨hUX, hU3⟩ := mem_powersetCard.mp hU
    have hu := card_union_add_card_inter p.1 p.2
    exact mem_powersetCard.mpr ⟨union_subset hTX hUX, by omega⟩
  have per (Y : Finset α) (hY : Y ∈ X.powersetCard 5) :
      2 ≤ ((Collisions X c).filter (fun p => p.1 ∪ p.2 = Y)).card := by
    obtain ⟨hYX, hY5⟩ := mem_powersetCard.mp hY
    have bad := no5 Y hYX hY5
    simp only [Set.InjOn, not_forall] at bad
    obtain ⟨T, hT, U, hU, hc, hne⟩ := bad
    obtain ⟨hTY, hT3⟩ := mem_powersetCard.mp (mem_coe.mp hT)
    obtain ⟨hUY, hU3⟩ := mem_powersetCard.mp (mem_coe.mp hU)
    have hTX : T ∈ X.powersetCard 3 :=
      mem_powersetCard.mpr ⟨hTY.trans hYX, hT3⟩
    have hUX : U ∈ X.powersetCard 3 :=
      mem_powersetCard.mpr ⟨hUY.trans hYX, hU3⟩
    have small := equal_color_inter_le_one X c rainbow4 hTX hUX hne hc
    have hu := card_union_add_card_inter T U
    have upper := card_le_card (union_subset hTY hUY)
    have hi : (T ∩ U).card = 1 := by omega
    have hunion : T ∪ U = Y :=
      eq_of_subset_of_card_le (union_subset hTY hUY) (by omega)
    have sub : ({(T, U), (U, T)} : Finset (Finset α × Finset α)) ⊆
        (Collisions X c).filter (fun p => p.1 ∪ p.2 = Y) := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨hTX, hUX⟩, hne, hc, hi⟩, hunion⟩
      · rw [mem_singleton.mp hp]
        exact mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨hUX, hTX⟩, (fun h => hne h.symm), hc.symm,
            by rw [inter_comm]; exact hi⟩, by rw [union_comm]; exact hunion⟩
    have two : ({(T, U), (U, T)} : Finset (Finset α × Finset α)).card = 2 :=
      card_pair (fun h => hne (Prod.mk.inj h).1)
    have hle := card_le_card sub
    omega
  calc
    23256 = ∑ Y ∈ X.powersetCard 5, 2 := by
      rw [sum_const, smul_eq_mul, card_powersetCard, hX]
      decide
    _ ≤ ∑ Y ∈ X.powersetCard 5,
        ((Collisions X c).filter (fun p => p.1 ∪ p.2 = Y)).card := sum_le_sum per
    _ = (Collisions X c).card := (card_eq_sum_card_fiberwise maps).symm

private theorem collisions_le_partner_sum (X : Finset α) (c : Finset α → β) :
    (Collisions X c).card ≤ ∑ a ∈ X, ∑ T ∈ Triangles X a,
      ((TriangleClass X c a (c T)).erase T).card := by
  have step (a : α) :
      (∑ T ∈ Triangles X a, ((TriangleClass X c a (c T)).erase T).card) =
      (((X.powersetCard 3) ×ˢ (X.powersetCard 3)).filter
        (fun p => a ∈ p.1 ∧ a ∈ p.2 ∧ p.1 ≠ p.2 ∧ c p.1 = c p.2)).card := by
    calc
      _ = ∑ T ∈ X.powersetCard 3,
          ((X.powersetCard 3).filter
            (fun U => a ∈ T ∧ a ∈ U ∧ T ≠ U ∧ c T = c U)).card := by
        rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
        have zero : (∑ T ∈ (X.powersetCard 3).filter (fun T => ¬ a ∈ T),
            ((X.powersetCard 3).filter
              (fun U => a ∈ T ∧ a ∈ U ∧ T ≠ U ∧ c T = c U)).card) = 0 := by
          apply sum_eq_zero
          intro T hT
          apply card_eq_zero.mpr
          apply filter_eq_empty_iff.mpr
          intro U hU h
          exact (mem_filter.mp hT).2 h.1
        rw [zero, add_zero]
        apply sum_congr rfl
        intro T hT
        apply congrArg Finset.card
        ext U
        simp only [TriangleClass, Triangles, mem_erase, mem_filter]
        constructor
        · rintro ⟨hne, ⟨⟨hU, haU⟩, hc⟩⟩
          exact ⟨hU, (mem_filter.mp hT).2, haU, hne.symm, hc.symm⟩
        · rintro ⟨hU, haT, haU, hne, hc⟩
          exact ⟨hne.symm, ⟨⟨hU, haU⟩, hc.symm⟩⟩
      _ = _ := by simp only [Finset.card_filter, Finset.sum_product]
  simp only [step]
  rw [exchange X ((X.powersetCard 3) ×ˢ (X.powersetCard 3))
    (fun a p => a ∈ p.1 ∧ a ∈ p.2 ∧ p.1 ≠ p.2 ∧ c p.1 = c p.2)]
  rw [card_eq_sum_ones]
  have sub : Collisions X c ⊆ (X.powersetCard 3) ×ˢ (X.powersetCard 3) :=
    filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  apply sum_le_sum
  intro p hp
  obtain ⟨hp, hne, hc, hi⟩ := mem_filter.mp hp
  obtain ⟨hT, hU⟩ := mem_product.mp hp
  have eq : X.filter
      (fun a => a ∈ p.1 ∧ a ∈ p.2 ∧ p.1 ≠ p.2 ∧ c p.1 = c p.2) =
      p.1 ∩ p.2 := by
    ext a
    simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩,
      fun h => ⟨(mem_powersetCard.mp hT).1 h.1, h.1, h.2, hne, hc⟩⟩
  rw [eq, hi]

private theorem partner_le_eight (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    {a : α} (ha : a ∈ X) {T : Finset α} (hT : T ∈ Triangles X a) :
    ((TriangleClass X c a (c T)).erase T).card ≤ 8 := by
  have up := triangle_class_le_nine X c hX rainbow4 ha (c T)
  have hmem : T ∈ TriangleClass X c a (c T) := mem_filter.mpr ⟨hT, rfl⟩
  rw [card_erase_of_mem hmem]
  omega

/-- Exact saturation of the global ordered-partner count. -/
theorem partner_sum_eq (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    (∑ a ∈ X, ∑ T ∈ Triangles X a,
      ((TriangleClass X c a (c T)).erase T).card) = 23256 := by
  have low := (collision_lower X c hX rainbow4 no5).trans
    (collisions_le_partner_sum X c)
  have up : (∑ a ∈ X, ∑ T ∈ Triangles X a,
      ((TriangleClass X c a (c T)).erase T).card) ≤ ∑ a ∈ X, 1224 := by
    apply sum_le_sum
    intro a ha
    calc
      (∑ T ∈ Triangles X a, ((TriangleClass X c a (c T)).erase T).card) ≤
          ∑ T ∈ Triangles X a, 8 :=
        sum_le_sum (fun T hT => partner_le_eight X c hX rainbow4 ha hT)
      _ = 1224 := by rw [sum_const, smul_eq_mul, triangles_card X hX ha]
  rw [sum_const, smul_eq_mul, hX] at up
  omega

/-- Every nonempty triangle color class at every apex has exactly nine members. -/
theorem triangle_class_eq_nine (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    {a : α} (ha : a ∈ X) {r : β} (hne : (TriangleClass X c a r).Nonempty) :
    (TriangleClass X c a r).card = 9 := by
  have eachA (a : α) (ha : a ∈ X) :
      (∑ T ∈ Triangles X a, ((TriangleClass X c a (c T)).erase T).card) ≤ 1224 := by
    calc
      (∑ T ∈ Triangles X a, ((TriangleClass X c a (c T)).erase T).card) ≤
          ∑ T ∈ Triangles X a, 8 :=
        sum_le_sum (fun T hT => partner_le_eight X c hX rainbow4 ha hT)
      _ = 1224 := by rw [sum_const, smul_eq_mul, triangles_card X hX ha]
  have total : (∑ a ∈ X, ∑ T ∈ Triangles X a,
      ((TriangleClass X c a (c T)).erase T).card) = ∑ a ∈ X, 1224 := by
    rw [partner_sum_eq X c hX rainbow4 no5, sum_const, smul_eq_mul, hX]
  have hlocal := (sum_eq_sum_iff_of_le eachA).mp total a ha
  have hlocal' : (∑ T ∈ Triangles X a, ((TriangleClass X c a (c T)).erase T).card) =
      ∑ T ∈ Triangles X a, 8 := by
    rw [hlocal, sum_const, smul_eq_mul, triangles_card X hX ha]
  obtain ⟨T, hT⟩ := hne
  obtain ⟨hTa, hc⟩ := mem_filter.mp hT
  have per := (sum_eq_sum_iff_of_le
    (fun U hU => partner_le_eight X c hX rainbow4 ha hU)).mp hlocal' T hTa
  rw [hc, card_erase_of_mem hT] at per
  have up := triangle_class_le_nine X c hX rainbow4 ha r
  omega

/-- Saturated triangle classes cover each non-apex vertex exactly once. -/
theorem triangle_class_perfect (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    {a : α} (ha : a ∈ X) {r : β} (hne : (TriangleClass X c a r).Nonempty)
    {b : α} (hb : b ∈ X.erase a) :
    ∃! T : Finset α, T ∈ TriangleClass X c a r ∧ b ∈ T := by
  have degree (b : α) (hb : b ∈ X.erase a) :
      ((TriangleClass X c a r).filter (b ∈ ·)).card ≤ 1 :=
    class_degree_le_one X c rainbow4 a b (mem_erase.mp hb).1.symm r
  have total : (∑ b ∈ X.erase a,
      ((TriangleClass X c a r).filter (b ∈ ·)).card) = ∑ b ∈ X.erase a, 1 := by
    rw [class_degree_sum, triangle_class_eq_nine X c hX rainbow4 no5 ha hne,
      sum_const, smul_eq_mul, card_erase_of_mem ha, hX]
  have one := (sum_eq_sum_iff_of_le degree).mp total b hb
  simpa only [mem_filter] using card_eq_one_iff_existsUnique.mp one


private theorem link_insert_mem (X : Finset α) (c : Finset α → β)
    {a : α} (ha : a ∈ X) {r : β} {B : Finset α}
    (hB : B ∈ LinkClass X c a r) :
    insert a B ∈ TriangleClass X c a r := by
  obtain ⟨hB, hc⟩ := mem_filter.mp hB
  obtain ⟨hBX, hB2⟩ := mem_powersetCard.mp hB
  have haB : a ∉ B := fun h => (mem_erase.mp (hBX h)).1 rfl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
    mem_insert_self a B⟩, hc⟩
  · exact insert_subset_iff.mpr ⟨ha, hBX.trans (erase_subset a X)⟩
  · rw [card_insert_of_notMem haB, hB2]

private theorem triangle_erase_mem (X : Finset α) (c : Finset α → β)
    {a : α} {r : β} {T : Finset α}
    (hT : T ∈ TriangleClass X c a r) :
    T.erase a ∈ LinkClass X c a r := by
  obtain ⟨hTa, hc⟩ := mem_filter.mp hT
  obtain ⟨hTX, hT3, haT⟩ := triangle_mem hTa
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro b hb
    exact mem_erase.mpr ⟨(mem_erase.mp hb).1, hTX (mem_erase.mp hb).2⟩
  · rw [card_erase_of_mem haT, hT3]
  · rw [insert_erase haT]
    exact hc

/-- Erasing or inserting the apex is an exact bijection of the two class views. -/
theorem link_class_card (X : Finset α) (c : Finset α → β)
    {a : α} (ha : a ∈ X) (r : β) :
    (LinkClass X c a r).card = (TriangleClass X c a r).card := by
  apply card_bij (fun B _ => insert a B)
  · intro B hB
    exact link_insert_mem X c ha hB
  · intro B hB C hC heq
    have haB : a ∉ B := fun h =>
      (mem_erase.mp ((mem_powersetCard.mp (mem_filter.mp hB).1).1 h)).1 rfl
    have haC : a ∉ C := fun h =>
      (mem_erase.mp ((mem_powersetCard.mp (mem_filter.mp hC).1).1 h)).1 rfl
    simpa [haB, haC] using congrArg (fun T : Finset α => T.erase a) heq
  · intro T hT
    refine ⟨T.erase a, triangle_erase_mem X c hT, ?_⟩
    exact insert_erase (triangle_mem (mem_filter.mp hT).1).2.2

/-- Every nonempty apex link color class has exactly nine edges. -/
theorem link_class_eq_nine (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    {a : α} (ha : a ∈ X) {r : β} (hne : (LinkClass X c a r).Nonempty) :
    (LinkClass X c a r).card = 9 := by
  obtain ⟨B, hB⟩ := hne
  rw [link_class_card X c ha]
  exact triangle_class_eq_nine X c hX rainbow4 no5 ha
    ⟨insert a B, link_insert_mem X c ha hB⟩

/-- Every nonempty link class is a perfect matching on all eighteen vertices. -/
theorem link_class_perfect (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    {a : α} (ha : a ∈ X) {r : β} (hne : (LinkClass X c a r).Nonempty)
    {b : α} (hb : b ∈ X.erase a) :
    ∃! B : Finset α, B ∈ LinkClass X c a r ∧ b ∈ B := by
  obtain ⟨B₀, hB₀⟩ := hne
  have ht : (TriangleClass X c a r).Nonempty :=
    ⟨insert a B₀, link_insert_mem X c ha hB₀⟩
  obtain ⟨T, hT, unique⟩ := triangle_class_perfect X c hX rainbow4 no5 ha ht hb
  refine ⟨T.erase a,
    ⟨triangle_erase_mem X c hT.1, mem_erase.mpr ⟨(mem_erase.mp hb).1, hT.2⟩⟩, ?_⟩
  intro B hB
  have heq : insert a B = T :=
    unique (insert a B) ⟨link_insert_mem X c ha hB.1, mem_insert_of_mem hB.2⟩
  have haB : a ∉ B := fun h =>
    (mem_erase.mp ((mem_powersetCard.mp (mem_filter.mp hB.1).1).1 h)).1 rfl
  simpa [haB] using congrArg (fun U : Finset α => U.erase a) heq

private theorem row_triangle_mem (X : Finset α) {a : α} (ha : a ∈ X)
    {b : α} (hb : b ∈ X.erase a) {z : α} (hz : z ∈ (X.erase a).erase b) :
    ({a, b, z} : Finset α) ∈ Triangles X a := by
  obtain ⟨hba, hbX⟩ := mem_erase.mp hb
  obtain ⟨hzb, hz'⟩ := mem_erase.mp hz
  obtain ⟨hza, hzX⟩ := mem_erase.mp hz'
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, by simp⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hbX
    · exact hzX
  · simp [hba, hba.symm, hza, hza.symm, hzb, hzb.symm]

/-- A row is injectively colored because its triangles share a fixed edge. -/
theorem row_color_injective (X : Finset α) (c : Finset α → β)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    {a : α} (ha : a ∈ X) {b : α} (hb : b ∈ X.erase a) :
    Set.InjOn (fun z => c ({a, b, z} : Finset α))
      ((X.erase a).erase b : Set α) := by
  intro u hu v hv hc
  have huT := row_triangle_mem X ha hb hu
  have hvT := row_triangle_mem X ha hb hv
  have cap := class_degree_le_one X c rainbow4 a b (mem_erase.mp hb).1.symm
    (c ({a, b, u} : Finset α))
  have huC : ({a, b, u} : Finset α) ∈
      (TriangleClass X c a (c ({a, b, u} : Finset α))).filter (b ∈ ·) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨huT, rfl⟩, by simp⟩
  have hvC : ({a, b, v} : Finset α) ∈
      (TriangleClass X c a (c ({a, b, u} : Finset α))).filter (b ∈ ·) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hvT, hc.symm⟩, by simp⟩
  have heq := card_le_one.mp cap _ huC _ hvC
  have huin : u ∈ ({a, b, v} : Finset α) := by
    rw [← heq]
    simp
  simp only [mem_insert, mem_singleton] at huin
  rcases huin with hua | hub | huv
  · exact False.elim ((mem_erase.mp (mem_erase.mp hu).2).1 hua)
  · exact False.elim ((mem_erase.mp hu).1 hub)
  · exact huv

/-- Every row at an apex has exactly the apex's finite color palette. -/
theorem row_palette_eq (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    {a : α} (ha : a ∈ X) {b : α} (hb : b ∈ X.erase a) :
    (((X.erase a).erase b).image (fun z => c ({a, b, z} : Finset α))) =
      Palette X c a := by
  ext r
  constructor
  · intro hr
    obtain ⟨z, hz, hc⟩ := mem_image.mp hr
    exact mem_image.mpr ⟨{a, b, z}, row_triangle_mem X ha hb hz, hc⟩
  · intro hr
    obtain ⟨T, hT, hcT⟩ := mem_image.mp hr
    have hTc : T ∈ TriangleClass X c a r := mem_filter.mpr ⟨hT, hcT⟩
    have hLc : (LinkClass X c a r).Nonempty :=
      ⟨T.erase a, triangle_erase_mem X c hTc⟩
    obtain ⟨B, hB, unique⟩ := link_class_perfect X c hX rainbow4 no5 ha hLc hb
    obtain ⟨hBlink, hbB⟩ := hB
    obtain ⟨hB2, hcB⟩ := mem_filter.mp hBlink
    obtain ⟨hBX, hcardB⟩ := mem_powersetCard.mp hB2
    have hone : (B.erase b).card = 1 := by
      rw [card_erase_of_mem hbB, hcardB]
    obtain ⟨z, hz⟩ := card_eq_one.mp hone
    have hzB : z ∈ B.erase b := by rw [hz]; simp
    have hpair : B = {b, z} := by
      have h := insert_erase hbB
      rw [hz] at h
      exact h.symm
    refine mem_image.mpr ⟨z,
      mem_erase.mpr ⟨(mem_erase.mp hzB).1, hBX (mem_erase.mp hzB).2⟩, ?_⟩
    rw [hpair] at hcB
    exact hcB

/-- Each apex has seventeen colors, each appearing once in every row. -/
theorem palette_card_seventeen (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    {a : α} (ha : a ∈ X) :
    (Palette X c a).card = 17 := by
  have h18 : (X.erase a).card = 18 := by rw [card_erase_of_mem ha, hX]
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (X.erase a).card by omega)
  rw [← row_palette_eq X c hX rainbow4 no5 ha hb,
    card_image_of_injOn (row_color_injective X c rainbow4 ha hb),
    card_erase_of_mem hb, h18]

/-- Any weight of the colors has the same row sum at a fixed apex. -/
theorem row_sum_eq_palette {γ : Type*} [AddCommMonoid γ]
    (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    (weight : β → γ) {a : α} (ha : a ∈ X) {b : α} (hb : b ∈ X.erase a) :
    (∑ z ∈ (X.erase a).erase b, weight (c ({a, b, z} : Finset α))) =
      ∑ r ∈ Palette X c a, weight r := by
  calc
    (∑ z ∈ (X.erase a).erase b, weight (c ({a, b, z} : Finset α))) =
        ∑ r ∈ (((X.erase a).erase b).image
          (fun z => c ({a, b, z} : Finset α))), weight r :=
      (sum_image (row_color_injective X c rainbow4 ha hb)).symm
    _ = ∑ r ∈ Palette X c a, weight r := by
      rw [row_palette_eq X c hX rainbow4 no5 ha hb]

/-- A single color-squared sum works for all eighteen rows at an apex. -/
theorem squared_row_sum_constant (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)))
    {a : α} (ha : a ∈ X) :
    ∃ C : ℝ, ∀ b ∈ X.erase a,
      (∑ z ∈ (X.erase a).erase b, (c ({a, b, z} : Finset α)) ^ 2) = C := by
  refine ⟨∑ r ∈ Palette X c a, r ^ 2, ?_⟩
  intro b hb
  exact row_sum_eq_palette X c hX rainbow4 no5 (fun r : ℝ => r ^ 2) ha hb


/-- The ordered collision count itself is also forced to saturate. -/
theorem collision_count_eq (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    (Collisions X c).card = 23256 := by
  have low := collision_lower X c hX rainbow4 no5
  have high := collisions_le_partner_sum X c
  rw [partner_sum_eq X c hX rainbow4 no5] at high
  omega

end W08NineteenSaturation

namespace W08NineteenSaturationGuards

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Independent literal specifications of the two saturated counts. -/
theorem collision_counts_explicit (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    ((((X.powersetCard 3) ×ˢ (X.powersetCard 3)).filter
      (fun p => p.1 ≠ p.2 ∧ c p.1 = c p.2 ∧ (p.1 ∩ p.2).card = 1)).card = 23256) ∧
    ((∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun U => c U = c T)).erase T).card) = 23256) := by
  constructor
  · exact _root_.W08NineteenSaturation.collision_count_eq X c hX rainbow4 no5
  · exact _root_.W08NineteenSaturation.partner_sum_eq X c hX rainbow4 no5

/-- Nonempty literal link classes have nine edges and cover each vertex once. -/
theorem link_saturation_explicit (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    ∀ a ∈ X, ∀ r : β,
      (((X.erase a).powersetCard 2).filter
        (fun B => c (insert a B) = r)).Nonempty →
      ((((X.erase a).powersetCard 2).filter
        (fun B => c (insert a B) = r)).card = 9) ∧
      (∀ b ∈ X.erase a, ∃! B : Finset α,
        B ∈ (X.erase a).powersetCard 2 ∧ c (insert a B) = r ∧ b ∈ B) := by
  intro a ha r hnonempty
  have hnamed : (_root_.W08NineteenSaturation.LinkClass X c a r).Nonempty :=
    hnonempty
  refine ⟨_root_.W08NineteenSaturation.link_class_eq_nine X c hX rainbow4 no5 ha hnamed, ?_⟩
  intro b hb
  simpa only [_root_.W08NineteenSaturation.LinkClass, mem_filter, and_assoc] using
    _root_.W08NineteenSaturation.link_class_perfect X c hX rainbow4 no5 ha hnamed hb

/-- Each of the eighteen rows bijects onto the same seventeen-color palette. -/
theorem row_palette_explicit (X : Finset α) (c : Finset α → β)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    ∀ a ∈ X, ∀ b ∈ X.erase a,
      Set.InjOn (fun z => c ({a, b, z} : Finset α))
        ((X.erase a).erase b : Set α) ∧
      ((((X.erase a).erase b).image (fun z => c ({a, b, z} : Finset α))) =
        ((X.powersetCard 3).filter (a ∈ ·)).image c) ∧
      ((((X.powersetCard 3).filter (a ∈ ·)).image c).card = 17) := by
  intro a ha b hb
  exact ⟨_root_.W08NineteenSaturation.row_color_injective X c rainbow4 ha hb,
    _root_.W08NineteenSaturation.row_palette_eq X c hX rainbow4 no5 ha hb,
    _root_.W08NineteenSaturation.palette_card_seventeen X c hX rainbow4 no5 ha⟩

/-- The row-squared sum conclusion uses no candidate count or palette definition. -/
theorem squared_row_sum_explicit (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 19)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    ∀ a ∈ X, ∃ C : ℝ, ∀ b ∈ X.erase a,
      (∑ z ∈ (X.erase a).erase b, (c ({a, b, z} : Finset α)) ^ 2) = C := by
  intro a ha
  exact _root_.W08NineteenSaturation.squared_row_sum_constant X c hX rainbow4 no5 ha

end W08NineteenSaturationGuards

end

#print axioms _root_.W08NineteenSaturation.equal_color_inter_le_one
#print axioms _root_.W08NineteenSaturation.triangle_class_le_nine
#print axioms _root_.W08NineteenSaturation.collision_lower
#print axioms _root_.W08NineteenSaturation.partner_sum_eq
#print axioms _root_.W08NineteenSaturation.triangle_class_eq_nine
#print axioms _root_.W08NineteenSaturation.triangle_class_perfect
#print axioms _root_.W08NineteenSaturation.link_class_card
#print axioms _root_.W08NineteenSaturation.link_class_eq_nine
#print axioms _root_.W08NineteenSaturation.link_class_perfect
#print axioms _root_.W08NineteenSaturation.row_color_injective
#print axioms _root_.W08NineteenSaturation.row_palette_eq
#print axioms _root_.W08NineteenSaturation.palette_card_seventeen
#print axioms _root_.W08NineteenSaturation.row_sum_eq_palette
#print axioms _root_.W08NineteenSaturation.squared_row_sum_constant
#print axioms _root_.W08NineteenSaturation.collision_count_eq
#print axioms _root_.W08NineteenSaturationGuards.collision_counts_explicit
#print axioms _root_.W08NineteenSaturationGuards.link_saturation_explicit
#print axioms _root_.W08NineteenSaturationGuards.row_palette_explicit
#print axioms _root_.W08NineteenSaturationGuards.squared_row_sum_explicit


