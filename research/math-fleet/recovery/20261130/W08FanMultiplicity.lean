import W08GeometryBridge
import W08Parallelogram

/-!
# Fan four-cycle incidence is charged only to two-two four-sets

UNCOMPILED complementary research source. The generic incidence bound is
proved below and then specialized to the actual geometric fan-cycle predicate.
It supplies a new coupling of the existing fan count with the structural
two-two count, not a catalogue theorem or a new one-dense-radius solution.

Project source is exclusively tharunekam/open-math-agents, pinned at
9022c04362ddea54f83818720ab39cf3251986c7. The reflection, four-distinct-point,
distinct-center, and fan-parallelogram arguments are faithfully extracted from
proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H2.lean
(Git blob 9cf22fba4fa993d5aef5db05692f061aa59cfe4e), credited to @bnb9001.
The parallelogram proof reuses the already imported Erdos827Fan.chord_sum
instead of copying its proof. The four-pair construction is adapted from the
same source's pointwise argument by using the exact radius realization
equivalence to replace radius witnesses with color equalities.

No whole proof module or OMA.solution declaration is imported. The only
original geometry reduction is inherited through W08GeometryBridge and
W08Parallelogram. See W08FanMultiplicity-notes.md for provenance and scope.
-/

open Finset EuclideanGeometry Erdos827
open scoped Classical EuclideanGeometry

namespace W08FanMultiplicity

/-- Exactly the geometric fan-four-cycle predicate in the pinned incidence
source. A four-set and an external apex are imposed by its surrounding count. -/
def FanCycle (a : ℝ²) (Q : Finset ℝ²) : Prop :=
  ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
    _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
    _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
    _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
    _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r

/-- Double-count an arbitrary relation between external apexes and four-sets.
This is the complete four-set sum, with zero contributions retained. -/
theorem incidence_sum_eq {α : Type*} [DecidableEq α]
    (X : Finset α) (R : α → Finset α → Prop) :
    (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => R a Q)).card) =
      ∑ Q ∈ X.powersetCard 4, (X.filter (fun a => a ∉ Q ∧ R a Q)).card := by
  classical
  have fibers : ∀ a ∈ X,
      ((X.erase a).powersetCard 4).filter (fun Q => R a Q) =
        (X.powersetCard 4).filter (fun Q => a ∉ Q ∧ R a Q) := by
    intro a ha
    ext Q
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨sub, card⟩, rel⟩
      refine ⟨⟨sub.trans (erase_subset a X), card⟩, ?_, rel⟩
      intro h
      exact notMem_erase a X (sub h)
    · rintro ⟨⟨sub, card⟩, outside, rel⟩
      refine ⟨⟨?_, card⟩, rel⟩
      intro x hx
      exact mem_erase.mpr ⟨fun eq => outside (eq ▸ hx), sub hx⟩
  calc
    _ = ∑ a ∈ X, ((X.powersetCard 4).filter (fun Q => a ∉ Q ∧ R a Q)).card :=
      sum_congr rfl (fun a ha => congrArg Finset.card (fibers a ha))
    _ = _ := by
      simp only [card_filter]
      exact sum_comm

/-- Every incident four-set lies in the specified good family; each such set
has at most X.card - 4 external apexes. No geometric assumption is hidden. -/
theorem incidence_le_support {α : Type*} [DecidableEq α]
    (X : Finset α) (R : α → Finset α → Prop) (good : Finset α → Prop)
    (supports : ∀ Q ∈ X.powersetCard 4, ∀ a ∈ X, a ∉ Q → R a Q → good Q) :
    (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => R a Q)).card) ≤
      (X.card - 4) * ((X.powersetCard 4).filter good).card := by
  classical
  rw [incidence_sum_eq]
  have per : ∀ Q ∈ X.powersetCard 4,
      (X.filter (fun a => a ∉ Q ∧ R a Q)).card ≤ if good Q then X.card - 4 else 0 := by
    intro Q hQ
    by_cases hg : good Q
    · rw [if_pos hg]
      have sub : X.filter (fun a => a ∉ Q ∧ R a Q) ⊆ X \ Q := by
        intro a ha
        obtain ⟨ha, outside, -⟩ := mem_filter.mp ha
        exact mem_sdiff.mpr ⟨ha, outside⟩
      have bound := card_le_card sub
      obtain ⟨hQX, hQ4⟩ := mem_powersetCard.mp hQ
      simpa only [card_sdiff_of_subset hQX, hQ4] using bound
    · rw [if_neg hg]
      have empty : X.filter (fun a => a ∉ Q ∧ R a Q) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨ha, outside, rel⟩ := mem_filter.mp ha
        exact hg (supports Q hQ a ha outside rel)
      simp only [empty, card_empty, le_refl]
  calc
    _ ≤ ∑ Q ∈ X.powersetCard 4, (if good Q then X.card - 4 else 0) :=
      sum_le_sum per
    _ = _ := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

private theorem reflect_circle (p q : ℝ²) {S S' : Finset ℝ²} (hS : ∀ y ∈ S', p + q - y ∈ S) (s : ℝ) :
    _root_.Erdos827.OnCircleOfRadius S s → OnCircleOfRadius S' s := by
  rintro ⟨o, ho⟩
  refine ⟨p + q - o, fun y hy => ?_⟩
  have := ho _ (hS y hy)
  rw [← this, dist_eq_norm, dist_eq_norm, ← norm_neg]
  congr 1
  abel

private theorem distinct4 {b₁ b₂ b₃ b₄ : ℝ²} (h : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4) :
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

private theorem centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

private theorem fan_parallelogram {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    b₁ + b₃ = b₂ + b₄ := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  -- o₁ (a b₁ b₂) vs o₂ (a b₄ b₁): points a b₂ b₁ b₄
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  -- o₁ (a b₁ b₂) vs o₃ (a b₂ b₃)
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  -- o₂ (a b₄ b₁) vs o₄ (a b₃ b₄)
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  -- o₃ (a b₂ b₃) vs o₄ (a b₃ b₄)
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := _root_.Erdos827Fan.chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp))
    (k₂ b₁ (by simp))
  have hc := _root_.Erdos827Fan.chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp))
    (k₃ b₂ (by simp))
  have hd := _root_.Erdos827Fan.chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp))
    (k₄ b₄ (by simp))
  have he := _root_.Erdos827Fan.chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp))
    (k₄ b₃ (by simp))
  have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by
    rw [hb, hc, hd, he]; abel
  have k := congrArg (fun z => z - (a + a)) this
  have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
  have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
  change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
  rw [l, m] at k
  exact k

/-- Central reflection of a parallelogram supplies two distinct equal-color
face pairs, hence four ordered pairs. The realization hypothesis is exact. -/
private theorem parallelogram_four_pairs (X : Finset ℝ²) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r,
      c T = r ↔ _root_.Erdos827.OnCircleOfRadius T r)
    (b₁ b₂ b₃ b₄ : ℝ²)
    (QX : ({b₁, b₂, b₃, b₄} : Finset ℝ²) ⊆ X)
    (d12 : b₁ ≠ b₂) (d13 : b₁ ≠ b₃) (d14 : b₁ ≠ b₄)
    (d23 : b₂ ≠ b₃) (d24 : b₂ ≠ b₄) (d34 : b₃ ≠ b₄)
    (par : b₁ + b₃ = b₂ + b₄) :
    4 ≤ _root_.W08Multiplicity.OrderedPairCount
      (({b₁, b₂, b₃, b₄} : Finset ℝ²).powersetCard 3) c := by
  classical
  obtain ⟨F1, hF1⟩ : ∃ F : Finset ℝ², F = {b₁, b₂, b₃} := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : Finset ℝ², F = {b₂, b₃, b₄} := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F : Finset ℝ², F = {b₃, b₄, b₁} := ⟨_, rfl⟩
  obtain ⟨F4, hF4⟩ : ∃ F : Finset ℝ², F = {b₄, b₁, b₂} := ⟨_, rfl⟩
  have face (F : Finset ℝ²) (x y z : ℝ²) (hF : F = {x, y, z}) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) (hx : x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²))
      (hy : y ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²)) (hz : z ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²)) :
      F ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²).powersetCard 3 ∧ OnCircleOfRadius F (c F) := by
    have sub : F ⊆ {b₁, b₂, b₃, b₄} := by
      rw [hF]; intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have c3 : F.card = 3 := by rw [hF]; exact card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩
    exact ⟨mem_powersetCard.mpr ⟨sub, c3⟩, (track F (sub.trans QX) c3 (c F)).mp rfl⟩
  obtain ⟨m1, o1⟩ := face F1 b₁ b₂ b₃ hF1 d12 d13 d23 (by simp) (by simp) (by simp)
  obtain ⟨m2, o2⟩ := face F2 b₂ b₃ b₄ hF2 d23 d24 d34 (by simp) (by simp) (by simp)
  obtain ⟨m3, -⟩ := face F3 b₃ b₄ b₁ hF3 d34 d13.symm d14.symm (by simp) (by simp) (by simp)
  obtain ⟨m4, -⟩ := face F4 b₄ b₁ b₂ hF4 d14.symm d24.symm d12 (by simp) (by simp) (by simp)
  have e2 : b₁ + b₃ - b₂ = b₄ := by rw [par]; abel
  have e4 : b₁ + b₃ - b₄ = b₂ := by rw [par]; abel
  have e1 : b₁ + b₃ - b₁ = b₃ := by abel
  have e3 : b₁ + b₃ - b₃ = b₁ := by abel
  have o3 : OnCircleOfRadius F3 (c F1) := by
    apply reflect_circle b₁ b₃ _ _ o1
    intro y hy
    rw [hF3] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [e3]; simp [hF1]
    · rw [e4]; simp [hF1]
    · rw [e1]; simp [hF1]
  have o4 : OnCircleOfRadius F4 (c F2) := by
    apply reflect_circle b₁ b₃ _ _ o2
    intro y hy
    rw [hF4] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [e4]; simp [hF2]
    · rw [e1]; simp [hF2]
    · rw [e2]; simp [hF2]
  have n12 : F1 ≠ F2 := fun e => by
    have : b₁ ∈ F2 := by rw [← e, hF1]; simp
    rw [hF2] at this; simp only [mem_insert, mem_singleton] at this; tauto
  have n13 : F1 ≠ F3 := fun e => by
    have : b₂ ∈ F3 := by rw [← e, hF1]; simp
    rw [hF3] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d23 h
    · exact d24 h
    · exact d12 h.symm
  have n14 : F1 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e, hF1]; simp
    rw [hF4] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d34 h
    · exact d13 h.symm
    · exact d23 h.symm
  have n23 : F2 ≠ F3 := fun e => by
    have : b₂ ∈ F3 := by rw [← e, hF2]; simp
    rw [hF3] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d23 h
    · exact d24 h
    · exact d12 h.symm
  have n24 : F2 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e, hF2]; simp
    rw [hF4] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d34 h
    · exact d13 h.symm
    · exact d23 h.symm
  have n34 : F3 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e, hF3]; simp
    rw [hF4] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact d34 h
    · exact d13 h.symm
    · exact d23 h.symm
  have color13 : c F3 = c F1 :=
    (track F3 ((mem_powersetCard.mp m3).1.trans QX)
      (mem_powersetCard.mp m3).2 (c F1)).mpr o3
  have color24 : c F4 = c F2 :=
    (track F4 ((mem_powersetCard.mp m4).1.trans QX)
      (mem_powersetCard.mp m4).2 (c F2)).mpr o4
  have sub : ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} : Finset (Finset ℝ² × Finset ℝ²)) ⊆
      ((({b₁, b₂, b₃, b₄} : Finset ℝ²).powersetCard 3 ×ˢ
        ({b₁, b₂, b₃, b₄} : Finset ℝ²).powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m1, m3⟩, n13.symm, color13⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m3, m1⟩, n13, color13.symm⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m2, m4⟩, n24.symm, color24⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m4, m2⟩, n24, color24.symm⟩
  have c4 : ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} : Finset (Finset ℝ² × Finset ℝ²)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · intro h; exact n24 (Prod.ext_iff.mp h).1
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
      exact ⟨fun h => n23 h.1.symm, fun h => n34 h.1⟩
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
      exact ⟨fun h => n13 h.1, fun h => n12 h.1, fun h => n14 h.1⟩
  calc
    4 = ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} :
        Finset (Finset ℝ² × Finset ℝ²)).card := c4.symm
    _ ≤ _ := card_le_card sub

/-- Every actual fan-cycle four-set has precisely the structural two-two type.
The geometric no-all-equal result excludes the other >=4-pair case. -/
theorem fanCycle_twoTwo (X : Finset ℝ²) (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r)
    {Q : Finset ℝ²} (hQ : Q ∈ X.powersetCard 4)
    {a : ℝ²} (ha : a ∈ X) (outside : a ∉ Q) (cycle : FanCycle a Q) :
    _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color := by
  classical
  obtain ⟨r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := cycle
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun eq => outside (by rw [eq]; simp)
  have a2 : a ≠ b₂ := fun eq => outside (by rw [eq]; simp)
  have a3 : a ≠ b₃ := fun eq => outside (by rw [eq]; simp)
  have a4 : a ≠ b₄ := fun eq => outside (by rw [eq]; simp)
  have par := fan_parallelogram gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4
    ⟨d12, d13, d14, d23, d24, d34⟩ c12 c23 c34 c41
  have closed := _root_.W08GeometryBridge.threeClosed_of_radius_realization
    X {b₁, b₂, b₃, b₄} color gp Q4 QX realizes
  have many := parallelogram_four_pairs X color realizes b₁ b₂ b₃ b₄ QX
    d12 d13 d14 d23 d24 d34 par
  exact _root_.W08Parallelogram.parallelogram_twoTwo
    X color gp b₁ b₂ b₃ b₄ QX d12 d13 d14 d23 d24 d34 par realizes closed many

/-- The supported four-set count in the existing geometric incidence theorem
is bounded by the structural two-two count, with no incidence multiplicity. -/
theorem fan_support_le_twoTwo (X : Finset ℝ²) (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    ((X.powersetCard 4).filter
      (fun Q => ∃ a ∈ X, a ∉ Q ∧ FanCycle a Q)).card ≤
      ((X.powersetCard 4).filter
        (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color)).card := by
  classical
  apply card_le_card
  intro Q hQ
  obtain ⟨hQ, a, ha, outside, cycle⟩ := mem_filter.mp hQ
  exact mem_filter.mpr ⟨hQ, fanCycle_twoTwo X color gp realizes hQ ha outside cycle⟩

/-- General finite-cardinality incidence bound with the actual geometric input. -/
theorem fan_incidence_le_twoTwo (X : Finset ℝ²) (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => FanCycle a Q)).card) ≤
      (X.card - 4) * ((X.powersetCard 4).filter
        (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color)).card := by
  classical
  apply incidence_le_support X FanCycle
    (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color)
  intro Q hQ a ha outside cycle
  exact fanCycle_twoTwo X color gp realizes hQ ha outside cycle

/-- For 37 points, every two-two four-set has at most 33 external apexes. -/
theorem fan_incidence_le_33_twoTwo (X : Finset ℝ²) (hX : X.card = 37)
    (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => FanCycle a Q)).card) ≤
      33 * ((X.powersetCard 4).filter
        (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color)).card := by
  classical
  simpa only [hX, show (37 : ℕ) - 4 = 33 from rfl] using
    (fan_incidence_le_twoTwo X color gp realizes)

/-- The original radius coloring supplies all inputs of the new incidence
bound, together with the unchanged fixed-edge cap. -/
theorem exists_radius_coloring_fan_bound (X : Finset ℝ²) (hX : X.card = 37)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²)) :
    ∃ color : Finset ℝ² → ℝ,
      (∀ T ⊆ X, T.card = 3 → ∀ r,
        color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) ∧
      (∀ B ⊆ X, B.card = 2 → ∀ r,
        ((X \ B).filter (fun z => color (insert z B) = r)).card ≤ 2) ∧
      ((∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => FanCycle a Q)).card) ≤
        33 * ((X.powersetCard 4).filter
          (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color)).card) := by
  classical
  obtain ⟨color, realizes, edges⟩ := _root_.Erdos827Fan.radius_coloring X gp
  exact ⟨color, realizes, edges, fan_incidence_le_33_twoTwo X hX color gp realizes⟩

end W08FanMultiplicity

namespace W08FanMultiplicityGuards

/-- Retain both exact filter decisions before unfolding the fan predicate. -/
private theorem filter_transport {β : Type*} (s t : Finset β)
    (p q : β → Prop) (dp : DecidablePred p) (dq : DecidablePred q)
    (sets : s = t) (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter β p dp s = @Finset.filter β q dq t := by
  subst t
  exact @_root_.Finset.filter_congr β p q dp dq s h

/-- Expanded support hypothesis and conclusion for the generic incidence bound. -/
theorem support_bound_explicit {α : Type*} [DecidableEq α]
    (X : Finset α) (R : α → Finset α → Prop) (good : Finset α → Prop)
    (supports : ∀ Q ∈ X.powersetCard 4, ∀ a ∈ X, a ∉ Q → R a Q → good Q) :
    (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => R a Q)).card) ≤
      (X.card - 4) * ((X.powersetCard 4).filter good).card := by
  classical
  exact _root_.W08FanMultiplicity.incidence_le_support X R good supports

/-- Exact original fan predicate and independent structural two-two count.
Filter extensionality handles the distinct decidability implementations. -/
theorem fan_bound_explicit (X : Finset ℝ²) (hX : X.card = 37)
    (color : Finset ℝ² → ℝ)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (realizes : ∀ T ⊆ X, T.card = 3 → ∀ r,
      color T = r ↔ _root_.Erdos827.OnCircleOfRadius T r) :
    (∑ a ∈ X, (((X.erase a).powersetCard 4).filter
      (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)).card) ≤
      33 * ((X.powersetCard 4).filter
        (fun Q => ∀ A ∈ Q.powersetCard 3,
          ((Q.powersetCard 3).filter (fun B => color B = color A)).card = 2)).card := by
  classical
  calc
    _ = ∑ a ∈ X, (((X.erase a).powersetCard 4).filter
        (fun Q => _root_.W08FanMultiplicity.FanCycle a Q)).card := by
      apply sum_congr rfl
      intro a ha
      apply congrArg Finset.card
      apply filter_transport
      · rfl
      · intro Q hQ
        rfl
    _ ≤ 33 * ((X.powersetCard 4).filter
        (fun Q => _root_.W08Multiplicity.TwoTwo (Q.powersetCard 3) color)).card :=
      _root_.W08FanMultiplicity.fan_incidence_le_33_twoTwo X hX color gp realizes
    _ = _ := by
      apply congrArg (fun n : ℕ => 33 * n)
      apply congrArg Finset.card
      ext Q
      simp only [mem_filter]
      apply and_congr Iff.rfl
      unfold _root_.W08Multiplicity.TwoTwo
      apply forall_congr'
      intro A
      apply forall_congr'
      intro hA
      apply iff_of_eq
      apply congrArg (fun n : ℕ => n = 2)
      apply congrArg Finset.card
      ext B
      simp only [mem_filter]

end W08FanMultiplicityGuards

#print axioms _root_.W08FanMultiplicity.incidence_sum_eq
#print axioms _root_.W08FanMultiplicity.incidence_le_support
#print axioms _root_.W08FanMultiplicity.fanCycle_twoTwo
#print axioms _root_.W08FanMultiplicity.fan_support_le_twoTwo
#print axioms _root_.W08FanMultiplicity.fan_incidence_le_twoTwo
#print axioms _root_.W08FanMultiplicity.fan_incidence_le_33_twoTwo
#print axioms _root_.W08FanMultiplicity.exists_radius_coloring_fan_bound
#print axioms _root_.W08FanMultiplicityGuards.support_bound_explicit
#print axioms _root_.W08FanMultiplicityGuards.fan_bound_explicit

