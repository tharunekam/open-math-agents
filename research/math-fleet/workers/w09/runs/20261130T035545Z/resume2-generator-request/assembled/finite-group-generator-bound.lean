import Mathlib

/-!
Elementary generator bounds from an upper bound on finite group order.

Status: complete candidate source, not compiled or kernel-checked in this
session.  This file is an independent helper and does not declare the H2
target.  It does not change either earlier frozen counting helper.

The proof uses a greedy closure chain and an explicit two-coset injection.
It needs no maximal-subgroup, quotient-index, or generator-rank API.
-/

namespace FiniteGroupGeneratorBound

section Tuples

variable {G : Type*} [Group G]

/-- Prepend one element to an indexed generating tuple. -/
def prepend {t : ℕ} (g : G) (x : Fin t → G) : Fin (t + 1) → G :=
  Fin.cases g x

theorem mem_closure_prepend {t : ℕ} (g : G) (x : Fin t → G) :
    g ∈ Subgroup.closure (Set.range (prepend g x)) := by
  exact Subgroup.subset_closure ⟨0, by simp [prepend]⟩

theorem closure_le_closure_prepend {t : ℕ} (g : G) (x : Fin t → G) :
    Subgroup.closure (Set.range x) ≤
      Subgroup.closure (Set.range (prepend g x)) := by
  apply Subgroup.closure_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Subgroup.subset_closure ⟨i.succ, by simp [prepend]⟩

theorem closure_prepend_le {t : ℕ} (H : Subgroup G) (g : G) (x : Fin t → G)
    (hg : g ∈ H) (hx : Subgroup.closure (Set.range x) ≤ H) :
    Subgroup.closure (Set.range (prepend g x)) ≤ H := by
  apply Subgroup.closure_le.mpr
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ ?_ i
  · simpa [prepend] using hg
  · intro j
    simpa [prepend] using hx (Subgroup.subset_closure ⟨j, rfl⟩)

/-- Adding an identity gives an exact longer tuple with the same closure. -/
theorem closure_prepend_one_eq {t : ℕ} (x : Fin t → G) :
    Subgroup.closure (Set.range (prepend 1 x)) =
      Subgroup.closure (Set.range x) := by
  apply le_antisymm
  · exact closure_prepend_le _ 1 x
      (Subgroup.closure (Set.range x)).one_mem le_rfl
  · exact closure_le_closure_prepend 1 x

/-- At-most-length tuples can be padded to the prescribed exact length. -/
theorem exists_padding {j t : ℕ} (hjt : j ≤ t) (x : Fin j → G) :
    ∃ y : Fin t → G,
      Subgroup.closure (Set.range y) = Subgroup.closure (Set.range x) := by
  induction t, hjt using Nat.le_induction with
  | base => exact ⟨x, rfl⟩
  | succ k hk ih =>
      obtain ⟨y, hy⟩ := ih
      exact ⟨prepend 1 y, (closure_prepend_one_eq y).trans hy⟩

private theorem exists_mem_not_mem_of_ne (K H : Subgroup G)
    (hKH : K ≤ H) (hne : K ≠ H) : ∃ g ∈ H, g ∉ K := by
  classical
  by_contra h
  apply hne
  apply le_antisymm hKH
  intro g hg
  by_contra hgK
  exact h ⟨g, hg, hgK⟩

end Tuples

section Finite

variable {G : Type*} [Group G] [Finite G]

private theorem one_le_card_subgroup (H : Subgroup G) : 1 ≤ Nat.card H := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  have hpos : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
  have hpos' : 0 < Nat.card H := by
    simpa only [Nat.card_eq_fintype_card] using hpos
  omega

/-- A proper subgroup and one of its distinct left cosets give two disjoint
copies of it inside any subgroup containing both. -/
theorem two_mul_card_le_of_mem_not_mem (K L : Subgroup G) (hKL : K ≤ L)
    (g : G) (hgL : g ∈ L) (hgK : g ∉ K) :
    2 * Nat.card K ≤ Nat.card L := by
  classical
  let code : Fin 2 × K → L := fun p =>
    if p.1 = 0 then
      ⟨(p.2 : G), hKL p.2.2⟩
    else
      ⟨g * (p.2 : G), L.mul_mem hgL (hKL p.2.2)⟩
  have hcode : Function.Injective code := by
    rintro ⟨i, a⟩ ⟨j, b⟩ heq
    have hvalue := congrArg (fun z : L => (z : G)) heq
    fin_cases i <;> fin_cases j
    · have hab : a = b := Subtype.ext (by simpa [code] using hvalue)
      cases hab
      rfl
    · have hab : (a : G) = g * (b : G) := by
        simpa [code] using hvalue
      exfalso
      apply hgK
      have hmem : (a : G) * (b : G)⁻¹ ∈ K :=
        K.mul_mem a.2 (K.inv_mem b.2)
      rw [hab] at hmem
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using hmem
    · have hab : g * (a : G) = (b : G) := by
        simpa [code] using hvalue
      exfalso
      apply hgK
      have hmem : (b : G) * (a : G)⁻¹ ∈ K :=
        K.mul_mem b.2 (K.inv_mem a.2)
      rw [← hab] at hmem
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using hmem
    · have hab : g * (a : G) = g * (b : G) := by
        simpa [code] using hvalue
      have hab' : a = b := Subtype.ext (mul_left_cancel hab)
      cases hab'
      rfl
  simpa only [Nat.card_prod, Nat.card_fin] using
    (Nat.card_le_card_of_injective code hcode)

/-- After `t` greedy choices, either the tuple already generates `H`, or
its generated subgroup has order at least `2^t`.  Once generation is
complete, further choices are identities. -/
theorem exists_tuple_with_order_growth (H : Subgroup G) (t : ℕ) :
    ∃ x : Fin t → G, Subgroup.closure (Set.range x) ≤ H ∧
      (Subgroup.closure (Set.range x) = H ∨
        2 ^ t ≤ Nat.card (Subgroup.closure (Set.range x))) := by
  classical
  induction t with
  | zero =>
      let x : Fin 0 → G := Fin.elim0
      refine ⟨x, ?_, Or.inr ?_⟩
      · apply Subgroup.closure_le.mpr
        rintro _ ⟨i, rfl⟩
        exact Fin.elim0 i
      · simpa only [pow_zero] using
          one_le_card_subgroup (Subgroup.closure (Set.range x))
  | succ t ih =>
      obtain ⟨x, hxle, hxgrowth⟩ := ih
      let K : Subgroup G := Subgroup.closure (Set.range x)
      have hKH : K ≤ H := hxle
      by_cases hKH_eq : K = H
      · refine ⟨prepend 1 x, ?_, Or.inl ?_⟩
        · exact closure_prepend_le H 1 x H.one_mem hxle
        · exact (closure_prepend_one_eq x).trans hKH_eq
      · obtain ⟨g, hgH, hgK⟩ := exists_mem_not_mem_of_ne K H hKH hKH_eq
        have hsize : 2 ^ t ≤ Nat.card K := hxgrowth.resolve_left hKH_eq
        let y : Fin (t + 1) → G := prepend g x
        let L : Subgroup G := Subgroup.closure (Set.range y)
        have hKL : K ≤ L := closure_le_closure_prepend g x
        have hgL : g ∈ L := mem_closure_prepend g x
        refine ⟨y, ?_, Or.inr ?_⟩
        · exact closure_prepend_le H g x hgH hxle
        · calc
            2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
            _ ≤ 2 * Nat.card K := Nat.mul_le_mul_left 2 hsize
            _ ≤ Nat.card L := two_mul_card_le_of_mem_not_mem K L hKL g hgL hgK

/-- The sharper subgroup-specific form of the order-to-generators bound. -/
theorem subgroup_exists_generating_tuple_of_card_le (H : Subgroup G) (t : ℕ)
    (hcard : Nat.card H ≤ 2 ^ t) :
    ∃ x : Fin t → G, Subgroup.closure (Set.range x) = H := by
  classical
  obtain ⟨x, hxle, hxgrowth⟩ := exists_tuple_with_order_growth H t
  by_cases hgen : Subgroup.closure (Set.range x) = H
  · exact ⟨x, hgen⟩
  · have hsize : 2 ^ t ≤ Nat.card (Subgroup.closure (Set.range x)) :=
      hxgrowth.resolve_left hgen
    obtain ⟨g, hgH, hgK⟩ :=
      exists_mem_not_mem_of_ne (Subgroup.closure (Set.range x)) H hxle hgen
    have hdouble : 2 * Nat.card (Subgroup.closure (Set.range x)) ≤ Nat.card H :=
      two_mul_card_le_of_mem_not_mem _ H hxle g hgH hgK
    have hgrowth : 2 * 2 ^ t ≤ Nat.card H :=
      (Nat.mul_le_mul_left 2 hsize).trans hdouble
    have hpositive : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    exfalso
    omega

/-- An order bound for `G` gives an exact-length generating tuple for every
subgroup of `G`, including the trivial group and `t = 0`. -/
theorem every_subgroup_generated_by_tuple (t : ℕ) (hG : Nat.card G ≤ 2 ^ t) :
    ∀ H : Subgroup G, ∃ x : Fin t → G,
      Subgroup.closure (Set.range x) = H := by
  intro H
  apply subgroup_exists_generating_tuple_of_card_le H t
  have hH : Nat.card H ≤ Nat.card G :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact hH.trans hG

/-- Count subgroups by the exact-length tuples generating them. -/
theorem card_subgroup_le_pow_of_card_le (t : ℕ) (hG : Nat.card G ≤ 2 ^ t) :
    Nat.card (Subgroup G) ≤ (Nat.card G) ^ t := by
  let generate : (Fin t → G) → Subgroup G :=
    fun x => Subgroup.closure (Set.range x)
  have hgenerate : Function.Surjective generate := by
    intro H
    exact every_subgroup_generated_by_tuple t hG H
  simpa only [Nat.card_fun, Nat.card_fin] using
    (Nat.card_le_card_of_surjective generate hgenerate)

end Finite

end FiniteGroupGeneratorBound


/-!
Explicit expected types for all ten public finite-group generator theorems.
The adapter appends this fragment to the exact reviewed source.  Each
declaration spells out its group and finiteness assumptions.  All source
references, including the public definition `prepend`, are root-qualified.
This fragment has not been compiled or kernel-checked in this session.
-/

namespace OMA.Research.FiniteGroupGeneratorBound.Guards

theorem mem_closure_prepend {G : Type*} [Group G] {t : ℕ}
    (g : G) (x : Fin t → G) :
    g ∈ Subgroup.closure
      (Set.range (_root_.FiniteGroupGeneratorBound.prepend g x)) :=
  _root_.FiniteGroupGeneratorBound.mem_closure_prepend (G := G) g x

theorem closure_le_closure_prepend {G : Type*} [Group G] {t : ℕ}
    (g : G) (x : Fin t → G) :
    Subgroup.closure (Set.range x) ≤
      Subgroup.closure
        (Set.range (_root_.FiniteGroupGeneratorBound.prepend g x)) :=
  _root_.FiniteGroupGeneratorBound.closure_le_closure_prepend (G := G) g x

theorem closure_prepend_le {G : Type*} [Group G] {t : ℕ}
    (H : Subgroup G) (g : G) (x : Fin t → G)
    (hg : g ∈ H) (hx : Subgroup.closure (Set.range x) ≤ H) :
    Subgroup.closure
      (Set.range (_root_.FiniteGroupGeneratorBound.prepend g x)) ≤ H :=
  _root_.FiniteGroupGeneratorBound.closure_prepend_le (G := G) H g x hg hx

theorem closure_prepend_one_eq {G : Type*} [Group G] {t : ℕ}
    (x : Fin t → G) :
    Subgroup.closure
      (Set.range (_root_.FiniteGroupGeneratorBound.prepend 1 x)) =
      Subgroup.closure (Set.range x) :=
  _root_.FiniteGroupGeneratorBound.closure_prepend_one_eq (G := G) x

theorem exists_padding {G : Type*} [Group G] {j t : ℕ}
    (hjt : j ≤ t) (x : Fin j → G) :
    ∃ y : Fin t → G,
      Subgroup.closure (Set.range y) = Subgroup.closure (Set.range x) :=
  _root_.FiniteGroupGeneratorBound.exists_padding (G := G) hjt x

theorem two_mul_card_le_of_mem_not_mem {G : Type*} [Group G] [Finite G]
    (K L : Subgroup G) (hKL : K ≤ L)
    (g : G) (hgL : g ∈ L) (hgK : g ∉ K) :
    2 * Nat.card K ≤ Nat.card L :=
  _root_.FiniteGroupGeneratorBound.two_mul_card_le_of_mem_not_mem
    (G := G) K L hKL g hgL hgK

theorem exists_tuple_with_order_growth {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (t : ℕ) :
    ∃ x : Fin t → G, Subgroup.closure (Set.range x) ≤ H ∧
      (Subgroup.closure (Set.range x) = H ∨
        2 ^ t ≤ Nat.card (Subgroup.closure (Set.range x))) :=
  _root_.FiniteGroupGeneratorBound.exists_tuple_with_order_growth (G := G) H t

theorem subgroup_exists_generating_tuple_of_card_le
    {G : Type*} [Group G] [Finite G] (H : Subgroup G) (t : ℕ)
    (hcard : Nat.card H ≤ 2 ^ t) :
    ∃ x : Fin t → G, Subgroup.closure (Set.range x) = H :=
  _root_.FiniteGroupGeneratorBound.subgroup_exists_generating_tuple_of_card_le
    (G := G) H t hcard

theorem every_subgroup_generated_by_tuple
    {G : Type*} [Group G] [Finite G] (t : ℕ) (hG : Nat.card G ≤ 2 ^ t) :
    ∀ H : Subgroup G, ∃ x : Fin t → G,
      Subgroup.closure (Set.range x) = H :=
  _root_.FiniteGroupGeneratorBound.every_subgroup_generated_by_tuple (G := G) t hG

theorem card_subgroup_le_pow_of_card_le
    {G : Type*} [Group G] [Finite G] (t : ℕ) (hG : Nat.card G ≤ 2 ^ t) :
    Nat.card (Subgroup G) ≤ (Nat.card G) ^ t :=
  _root_.FiniteGroupGeneratorBound.card_subgroup_le_pow_of_card_le (G := G) t hG

end OMA.Research.FiniteGroupGeneratorBound.Guards


#print axioms _root_.FiniteGroupGeneratorBound.mem_closure_prepend
#print axioms _root_.OMA.Research.FiniteGroupGeneratorBound.Guards.mem_closure_prepend
#print axioms _root_.FiniteGroupGeneratorBound.closure_le_closure_prepend
#print axioms _root_.OMA.Research.FiniteGroupGeneratorBound.Guards.closure_le_closure_prepend
#print axioms _root_.FiniteGroupGeneratorBound.closure_prepend_le
#print axioms _root_.OMA.Research.FiniteGroupGeneratorBound.Guards.closure_prepend_le
#print axioms _root_.FiniteGroupGeneratorBound.closure_prepend_one_eq
#print axioms _root_.OMA.Research.FiniteGroupGeneratorBound.Guards.closure_prepend_one_eq
#print axioms _root_.FiniteGroupGeneratorBound.exists_padding
#print axioms _root_.OMA.Research.FiniteGroupGeneratorBound.Guards.exists_padding
#print axioms _root_.FiniteGroupGeneratorBound.two_mul_card_le_of_mem_not_mem
#print axioms _root_.OMA.Research.FiniteGroupGeneratorBound.Guards.two_mul_card_le_of_mem_not_mem
#print axioms _root_.FiniteGroupGeneratorBound.exists_tuple_with_order_growth
#print axioms _root_.OMA.Research.FiniteGroupGeneratorBound.Guards.exists_tuple_with_order_growth
#print axioms _root_.FiniteGroupGeneratorBound.subgroup_exists_generating_tuple_of_card_le
#print axioms _root_.OMA.Research.FiniteGroupGeneratorBound.Guards.subgroup_exists_generating_tuple_of_card_le
#print axioms _root_.FiniteGroupGeneratorBound.every_subgroup_generated_by_tuple
#print axioms _root_.OMA.Research.FiniteGroupGeneratorBound.Guards.every_subgroup_generated_by_tuple
#print axioms _root_.FiniteGroupGeneratorBound.card_subgroup_le_pow_of_card_le
#print axioms _root_.OMA.Research.FiniteGroupGeneratorBound.Guards.card_subgroup_le_pow_of_card_le
