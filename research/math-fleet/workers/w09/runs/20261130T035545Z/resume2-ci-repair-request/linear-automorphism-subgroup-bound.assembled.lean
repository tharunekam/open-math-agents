import Mathlib

/-!
# Finite linear automorphism subgroup count

Self-contained source candidate assembled from exact dependency bodies.
No compilation or kernel acceptance is claimed. See DEVELOPMENT.md.
-/

/- Begin exact body: FiniteGroupGeneratorBound.lean; SHA-256 13e71b206a61a0b0d03f27dccdfd3c49a6d23d474a94db0993bf716f1f2442a9. -/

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
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  exact Subgroup.subset_closure ⟨i.succ, by simp [prepend]⟩

theorem closure_prepend_le {t : ℕ} (H : Subgroup G) (g : G) (x : Fin t → G)
    (hg : g ∈ H) (hx : Subgroup.closure (Set.range x) ≤ H) :
    Subgroup.closure (Set.range (prepend g x)) ≤ H := by
  apply (Subgroup.closure_le _).mpr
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
      · apply (Subgroup.closure_le _).mpr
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

/- End exact body: FiniteGroupGeneratorBound.lean. -/

/- Begin exact body: CoarseContainerArithmetic.lean; SHA-256 bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652. -/

/-!
Elementary natural-number arithmetic for the coarse-container argument.

Status: candidate source only. This file has not been compiled or checked by
a Lean kernel in this session. It is not a proof of the catalogue H2 target.
It uses no real logarithms and introduces no external theorem assumptions.
-/

namespace CoarseContainerArithmetic

/-- Above six, the fourth power grows by a factor at most two per step. -/
theorem fourth_succ_le_twice (m : ℕ) (hm : 6 ≤ m) :
    (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
  let u := m - 6
  have hm_eq : m = u + 6 := by
    dsimp [u]
    omega
  rw [hm_eq]
  calc
    (u + 6 + 1) ^ 4 ≤ (u + 6 + 1) ^ 4 +
        (u ^ 4 + 20 * u ^ 3 + 138 * u ^ 2 + 356 * u + 191) :=
      Nat.le_add_right _ _
    _ = 2 * (u + 6) ^ 4 := by ring

/-- The discrete estimate used to count subgroups of an affine factor. -/
theorem fourth_le_64_mul_two_pow_pred (m : ℕ) (hm : 1 ≤ m) :
    m ^ 4 ≤ 64 * 2 ^ (m - 1) := by
  revert hm
  induction m with
  | zero =>
      intro hm
      omega
  | succ m ih =>
      intro hm
      change (m + 1) ^ 4 ≤ 64 * 2 ^ m
      by_cases hsmall : m ≤ 5
      · interval_cases m <;> decide +kernel
      · have hm6 : 6 ≤ m := by omega
        have hprev : m ^ 4 ≤ 64 * 2 ^ (m - 1) := ih (by omega)
        calc
          (m + 1) ^ 4 ≤ 2 * m ^ 4 := fourth_succ_le_twice m hm6
          _ ≤ 2 * (64 * 2 ^ (m - 1)) := Nat.mul_le_mul_left 2 hprev
          _ = 64 * 2 ^ ((m - 1) + 1) := by
            rw [pow_succ]
            ring
          _ = 64 * 2 ^ m := by
            rw [show m - 1 + 1 = m by omega]

/-- Two integers at least two have sum at most their product. -/
theorem add_le_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b := by
  let u := a - 2
  let v := b - 2
  have ha_eq : a = u + 2 := by
    dsimp [u]
    omega
  have hb_eq : b = v + 2 := by
    dsimp [v]
    omega
  rw [ha_eq, hb_eq]
  calc
    (u + 2) + (v + 2) ≤ (u + 2) + (v + 2) + (u * v + u + v) :=
      Nat.le_add_right _ _
    _ = (u + 2) * (v + 2) := by ring

/-- A degree chain has sum at most product. The empty chain is included. -/
theorem list_sum_le_prod_of_two_le (l : List ℕ)
    (hl : ∀ a ∈ l, 2 ≤ a) : l.sum ≤ l.prod := by
  revert hl
  induction l with
  | nil =>
      intro hl
      simp
  | cons a l ih =>
      intro hl
      have ha : 2 ≤ a := hl a (by simp)
      have htail : ∀ b ∈ l, 2 ≤ b := by
        intro b hb
        exact hl b (by simp only [List.mem_cons]; exact Or.inr hb)
      have ihl : l.sum ≤ l.prod := ih htail
      cases l with
      | nil => simp
      | cons b t =>
          have hb : 2 ≤ b := htail b (by simp)
          have hsum : 2 ≤ (b :: t).sum := by
            simp only [List.sum_cons]
            omega
          have hprod : 2 ≤ (b :: t).prod := hsum.trans ihl
          calc
            (a :: b :: t).sum = a + (b :: t).sum := by
              simp only [List.sum_cons]
            _ ≤ a + (b :: t).prod := Nat.add_le_add_left ihl a
            _ ≤ a * (b :: t).prod := add_le_mul_of_two_le a _ ha hprod
            _ = (a :: b :: t).prod := by
              simp only [List.prod_cons]

/-- The purely natural exponent chain after bounding the fourth power. -/
theorem pow_sq_le_two_pow_of_fourth_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hfourth : m ^ 4 ≤ 64 * q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) := by
  calc
    M ^ (m ^ 2) ≤ (2 ^ (m ^ 2)) ^ (m ^ 2) :=
      Nat.pow_le_pow_left hM _
    _ = 2 ^ (m ^ 4) := by
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ 2 ^ (64 * q) := Nat.pow_le_pow_right (by omega) hfourth

/-- The affine-factor counting estimate from a dyadic lower bound for q. -/
theorem pow_sq_le_two_pow_of_dyadic_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hm : 1 ≤ m)
    (hq : 2 ^ (m - 1) ≤ q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) := by
  apply pow_sq_le_two_pow_of_fourth_bound M m q hM
  exact (fourth_le_64_mul_two_pow_pred m hm).trans
    (Nat.mul_le_mul_left 64 hq)

end CoarseContainerArithmetic

/- End exact body: CoarseContainerArithmetic.lean. -/

/- Begin exact body: LinearAutomorphismCardinality.lean; SHA-256 f90aa43de639418ce8dedf5e0d85865c090302c07246caf3398d4452806b53a1. -/

/-!
# Finite linear automorphism cardinality

Standalone source candidate. No compilation or kernel acceptance is claimed.
The cardinality APIs follow the same-repository H3 proof identified in
DEVELOPMENT.md. All finite hypotheses are explicit.
-/

namespace LinearAutomorphismCardinality

universe u v

variable {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V]

/-- Forgetting linear structure embeds the automorphism type into all functions.
This bound only needs the underlying vector space to be a finite type. -/
theorem card_linearEquiv_le_card_fun [Finite V] :
    Nat.card (V ≃ₗ[F] V) ≤ (Nat.card V) ^ (Nat.card V) := by
  have h : Nat.card (V ≃ₗ[F] V) ≤ Nat.card (V → V) :=
    Nat.card_le_card_of_injective DFunLike.coe DFunLike.coe_injective
  simpa only [Nat.card_fun] using h

/-- The two field elements zero and one give the required cardinal lower bound. -/
theorem two_le_card_field [Finite F] : 2 ≤ Nat.card F := by
  let pair : Bool → F := fun b => if b then 1 else 0
  have hpair : Function.Injective pair := by
    intro a b h
    cases a <;> cases b <;> simp_all [pair]
  have h : Nat.card Bool ≤ Nat.card F :=
    Nat.card_le_card_of_injective pair hpair
  have htwo : Nat.card Bool = 2 := by
    norm_num [Nat.card_eq_fintype_card]
  simpa only [htwo] using h

section FiniteField

variable [Finite F] [Finite V] [FiniteDimensional F V]

/-- A linear endomorphism is specified by a square matrix in any basis. -/
theorem card_linearMap_eq_pow_finrank_sq :
    Nat.card (V →ₗ[F] V) =
      (Nat.card F) ^ (Module.finrank F V * Module.finrank F V) := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype V := Fintype.ofFinite V
  letI : Finite (V →ₗ[F] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI : Fintype (V →ₗ[F] V) := Fintype.ofFinite _
  have h : Fintype.card (V →ₗ[F] V) =
      (Fintype.card F) ^ Module.finrank F (V →ₗ[F] V) :=
    Module.card_eq_pow_finrank
  rw [Module.finrank_linearMap] at h
  simpa only [Nat.card_eq_fintype_card] using h

/-- The invertible linear maps inject into all linear maps. -/
theorem card_linearEquiv_le_pow_finrank_sq :
    Nat.card (V ≃ₗ[F] V) ≤
      (Nat.card F) ^ (Module.finrank F V * Module.finrank F V) := by
  letI : Finite (V →ₗ[F] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let forget : (V ≃ₗ[F] V) → (V →ₗ[F] V) := fun e => e.toLinearMap
  have hforget : Function.Injective forget := by
    intro e f h
    apply DFunLike.coe_injective
    funext x
    exact congrArg (fun L : V →ₗ[F] V => L x) h
  exact (Nat.card_le_card_of_injective forget hforget).trans
    (le_of_eq (card_linearMap_eq_pow_finrank_sq (F := F) (V := V)))

end FiniteField

/-- An upper dyadic bound for `p^d`, with `p` at least two, bounds `d`. -/
theorem exponent_le_of_pow_le_two_pow (p d m : ℕ)
    (hp : 2 ≤ p) (hupper : p ^ d ≤ 2 ^ m) : d ≤ m := by
  by_contra hnot
  have hmd : m + 1 ≤ d := by omega
  have hbad : 2 ^ (m + 1) ≤ 2 ^ m :=
    (Nat.pow_le_pow_right (by omega) hmd).trans
      ((Nat.pow_le_pow_left hp d).trans hupper)
  have hpositive : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ] at hbad
  omega

/-- Every positive natural number has a dyadic bracket with a positive index.
The choice `m = 1` also covers `q = 1`. -/
theorem exists_dyadic_bracket (q : ℕ) (hq : 1 ≤ q) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 ^ (m - 1) ≤ q ∧ q ≤ 2 ^ m := by
  have hsucc : ∀ k : ℕ,
      ∃ m : ℕ, 1 ≤ m ∧ 2 ^ (m - 1) ≤ k + 1 ∧ k + 1 ≤ 2 ^ m := by
    intro k
    induction k with
    | zero =>
        refine ⟨1, by omega, ?_, ?_⟩ <;> norm_num
    | succ k ih =>
        obtain ⟨m, hm, hlower, hupper⟩ := ih
        by_cases hnext : k + 1 + 1 ≤ 2 ^ m
        · refine ⟨m, hm, ?_, ?_⟩ <;> omega
        · have heq : k + 1 = 2 ^ m := by omega
          refine ⟨m + 1, by omega, ?_, ?_⟩
          · have hexponent : m + 1 - 1 = m := by omega
            rw [hexponent]
            omega
          · rw [pow_succ]
            have hpositive : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            omega
  obtain ⟨m, hm, hlower, hupper⟩ := hsucc (q - 1)
  exact ⟨m, hm, by omega, by omega⟩

/-- The square-matrix bound in the dyadic form used by subgroup counting.
The field cardinal and the dimension are supplied as exact equalities. -/
theorem card_linearEquiv_le_two_pow_sq
    [Finite F] [Finite V] [FiniteDimensional F V]
    (p d m : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d)
    (hp : 2 ≤ p) (hupper : p ^ d ≤ 2 ^ m) :
    Nat.card (V ≃ₗ[F] V) ≤ 2 ^ (m ^ 2) := by
  have hdm : d ≤ m := exponent_le_of_pow_le_two_pow p d m hp hupper
  calc
    Nat.card (V ≃ₗ[F] V) ≤ p ^ (d * d) := by
      simpa only [hF, hd] using
        (card_linearEquiv_le_pow_finrank_sq (F := F) (V := V))
    _ = (p ^ d) ^ d := by rw [pow_mul]
    _ ≤ (2 ^ m) ^ d := Nat.pow_le_pow_left hupper d
    _ = 2 ^ (m * d) := by rw [pow_mul]
    _ ≤ 2 ^ (m * m) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left m hdm)
    _ = 2 ^ (m ^ 2) := by rw [pow_two]

end LinearAutomorphismCardinality

/- End exact body: LinearAutomorphismCardinality.lean. -/

namespace LinearAutomorphismSubgroupBound

universe u v

variable {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V]
variable [Finite F] [Finite V] [FiniteDimensional F V]

/-- Compose the matrix, tuple-counting, and quartic estimates with an explicit
dyadic bracket. No subgroup-counting inequality is a premise. -/
theorem card_subgroup_linearEquiv_le_of_dyadic
    (p d m : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d)
    (hm : 1 ≤ m) (hlower : 2 ^ (m - 1) ≤ p ^ d)
    (hupper : p ^ d ≤ 2 ^ m) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2 ^ (64 * p ^ d) := by
  letI : Finite (V ≃ₗ[F] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hp : 2 ≤ p := by
    simpa only [hF] using
      (LinearAutomorphismCardinality.two_le_card_field (F := F))
  have horder : Nat.card (V ≃ₗ[F] V) ≤ 2 ^ (m ^ 2) :=
    LinearAutomorphismCardinality.card_linearEquiv_le_two_pow_sq
      (F := F) (V := V) p d m hF hd hp hupper
  have hsubgroups : Nat.card (Subgroup (V ≃ₗ[F] V)) ≤
      (Nat.card (V ≃ₗ[F] V)) ^ (m ^ 2) :=
    FiniteGroupGeneratorBound.card_subgroup_le_pow_of_card_le
      (G := V ≃ₗ[F] V) (m ^ 2) horder
  exact hsubgroups.trans
    (CoarseContainerArithmetic.pow_sq_le_two_pow_of_dyadic_bound
      (Nat.card (V ≃ₗ[F] V)) m (p ^ d) horder hm hlower)

/-- The elementary `2^(64*p^d)` bound under exact field-cardinality and
dimension premises. This includes dimension zero. -/
theorem card_subgroup_linearEquiv_le_of_card_eq
    (p d : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2 ^ (64 * p ^ d) := by
  have hp : 2 ≤ p := by
    simpa only [hF] using
      (LinearAutomorphismCardinality.two_le_card_field (F := F))
  have hpositive : 0 < p ^ d := pow_pos (by omega) d
  obtain ⟨m, hm, hlower, hupper⟩ :=
    LinearAutomorphismCardinality.exists_dyadic_bracket (p ^ d) (by omega)
  exact card_subgroup_linearEquiv_le_of_dyadic
    (F := F) (V := V) p d m hF hd hm hlower hupper

/-- The same bound with the field cardinal and dimension written canonically. -/
theorem card_subgroup_linearEquiv_le :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤
      2 ^ (64 * (Nat.card F) ^ (Module.finrank F V)) := by
  exact card_subgroup_linearEquiv_le_of_card_eq
    (F := F) (V := V) (Nat.card F) (Module.finrank F V) rfl rfl

end LinearAutomorphismSubgroupBound


/-!
Explicit expected types for all twenty-six public declarations in the exact
linear-automorphism subgroup bundle: ten group-generator, six arithmetic,
seven linear-cardinality, and three composition declarations. Every theorem
spells out its complete section hypotheses. All custom definition and theorem
references are root-qualified. No compilation or axiom report is claimed.
-/

namespace OMA.Research.LinearAutomorphismSubgroupBound.Guards

universe u v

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

theorem fourth_succ_le_twice (m : ℕ) (hm : 6 ≤ m) :
    (m + 1) ^ 4 ≤ 2 * m ^ 4 :=
  _root_.CoarseContainerArithmetic.fourth_succ_le_twice m hm

theorem fourth_le_64_mul_two_pow_pred (m : ℕ) (hm : 1 ≤ m) :
    m ^ 4 ≤ 64 * 2 ^ (m - 1) :=
  _root_.CoarseContainerArithmetic.fourth_le_64_mul_two_pow_pred m hm

theorem add_le_mul_of_two_le (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b :=
  _root_.CoarseContainerArithmetic.add_le_mul_of_two_le a b ha hb

theorem list_sum_le_prod_of_two_le (l : List ℕ)
    (hl : ∀ a ∈ l, 2 ≤ a) : l.sum ≤ l.prod :=
  _root_.CoarseContainerArithmetic.list_sum_le_prod_of_two_le l hl

theorem pow_sq_le_two_pow_of_fourth_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hfourth : m ^ 4 ≤ 64 * q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) :=
  _root_.CoarseContainerArithmetic.pow_sq_le_two_pow_of_fourth_bound
    M m q hM hfourth

theorem pow_sq_le_two_pow_of_dyadic_bound (M m q : ℕ)
    (hM : M ≤ 2 ^ (m ^ 2)) (hm : 1 ≤ m)
    (hq : 2 ^ (m - 1) ≤ q) :
    M ^ (m ^ 2) ≤ 2 ^ (64 * q) :=
  _root_.CoarseContainerArithmetic.pow_sq_le_two_pow_of_dyadic_bound M m q hM hm hq


theorem card_linearEquiv_le_card_fun
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V] [Finite V] :
    Nat.card (V ≃ₗ[F] V) ≤ (Nat.card V) ^ (Nat.card V) :=
  _root_.LinearAutomorphismCardinality.card_linearEquiv_le_card_fun
    (F := F) (V := V)

theorem two_le_card_field {F : Type u} [Field F] [Finite F] :
    2 ≤ Nat.card F :=
  _root_.LinearAutomorphismCardinality.two_le_card_field (F := F)

theorem card_linearMap_eq_pow_finrank_sq
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V] :
    Nat.card (V →ₗ[F] V) =
      (Nat.card F) ^ (Module.finrank F V * Module.finrank F V) :=
  _root_.LinearAutomorphismCardinality.card_linearMap_eq_pow_finrank_sq
    (F := F) (V := V)

theorem card_linearEquiv_le_pow_finrank_sq
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V] :
    Nat.card (V ≃ₗ[F] V) ≤
      (Nat.card F) ^ (Module.finrank F V * Module.finrank F V) :=
  _root_.LinearAutomorphismCardinality.card_linearEquiv_le_pow_finrank_sq
    (F := F) (V := V)

theorem exponent_le_of_pow_le_two_pow (p d m : ℕ)
    (hp : 2 ≤ p) (hupper : p ^ d ≤ 2 ^ m) : d ≤ m :=
  _root_.LinearAutomorphismCardinality.exponent_le_of_pow_le_two_pow
    p d m hp hupper

theorem exists_dyadic_bracket (q : ℕ) (hq : 1 ≤ q) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 ^ (m - 1) ≤ q ∧ q ≤ 2 ^ m :=
  _root_.LinearAutomorphismCardinality.exists_dyadic_bracket q hq

theorem card_linearEquiv_le_two_pow_sq
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V]
    (p d m : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d)
    (hp : 2 ≤ p) (hupper : p ^ d ≤ 2 ^ m) :
    Nat.card (V ≃ₗ[F] V) ≤ 2 ^ (m ^ 2) :=
  _root_.LinearAutomorphismCardinality.card_linearEquiv_le_two_pow_sq
    (F := F) (V := V) p d m hF hd hp hupper

theorem card_subgroup_linearEquiv_le_of_dyadic
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V]
    (p d m : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d)
    (hm : 1 ≤ m) (hlower : 2 ^ (m - 1) ≤ p ^ d)
    (hupper : p ^ d ≤ 2 ^ m) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2 ^ (64 * p ^ d) :=
  _root_.LinearAutomorphismSubgroupBound.card_subgroup_linearEquiv_le_of_dyadic
    (F := F) (V := V) p d m hF hd hm hlower hupper

theorem card_subgroup_linearEquiv_le_of_card_eq
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V]
    (p d : ℕ) (hF : Nat.card F = p) (hd : Module.finrank F V = d) :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤ 2 ^ (64 * p ^ d) :=
  _root_.LinearAutomorphismSubgroupBound.card_subgroup_linearEquiv_le_of_card_eq
    (F := F) (V := V) p d hF hd

theorem card_subgroup_linearEquiv_le
    {F : Type u} {V : Type v}
    [Field F] [AddCommGroup V] [Module F V]
    [Finite F] [Finite V] [FiniteDimensional F V] :
    Nat.card (Subgroup (V ≃ₗ[F] V)) ≤
      2 ^ (64 * (Nat.card F) ^ (Module.finrank F V)) :=
  _root_.LinearAutomorphismSubgroupBound.card_subgroup_linearEquiv_le
    (F := F) (V := V)

end OMA.Research.LinearAutomorphismSubgroupBound.Guards


#print axioms _root_.FiniteGroupGeneratorBound.mem_closure_prepend
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.mem_closure_prepend
#print axioms _root_.FiniteGroupGeneratorBound.closure_le_closure_prepend
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.closure_le_closure_prepend
#print axioms _root_.FiniteGroupGeneratorBound.closure_prepend_le
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.closure_prepend_le
#print axioms _root_.FiniteGroupGeneratorBound.closure_prepend_one_eq
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.closure_prepend_one_eq
#print axioms _root_.FiniteGroupGeneratorBound.exists_padding
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.exists_padding
#print axioms _root_.FiniteGroupGeneratorBound.two_mul_card_le_of_mem_not_mem
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.two_mul_card_le_of_mem_not_mem
#print axioms _root_.FiniteGroupGeneratorBound.exists_tuple_with_order_growth
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.exists_tuple_with_order_growth
#print axioms _root_.FiniteGroupGeneratorBound.subgroup_exists_generating_tuple_of_card_le
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.subgroup_exists_generating_tuple_of_card_le
#print axioms _root_.FiniteGroupGeneratorBound.every_subgroup_generated_by_tuple
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.every_subgroup_generated_by_tuple
#print axioms _root_.FiniteGroupGeneratorBound.card_subgroup_le_pow_of_card_le
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.card_subgroup_le_pow_of_card_le
#print axioms _root_.CoarseContainerArithmetic.fourth_succ_le_twice
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.fourth_succ_le_twice
#print axioms _root_.CoarseContainerArithmetic.fourth_le_64_mul_two_pow_pred
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.fourth_le_64_mul_two_pow_pred
#print axioms _root_.CoarseContainerArithmetic.add_le_mul_of_two_le
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.add_le_mul_of_two_le
#print axioms _root_.CoarseContainerArithmetic.list_sum_le_prod_of_two_le
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.list_sum_le_prod_of_two_le
#print axioms _root_.CoarseContainerArithmetic.pow_sq_le_two_pow_of_fourth_bound
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.pow_sq_le_two_pow_of_fourth_bound
#print axioms _root_.CoarseContainerArithmetic.pow_sq_le_two_pow_of_dyadic_bound
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.pow_sq_le_two_pow_of_dyadic_bound
#print axioms _root_.LinearAutomorphismCardinality.card_linearEquiv_le_card_fun
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.card_linearEquiv_le_card_fun
#print axioms _root_.LinearAutomorphismCardinality.two_le_card_field
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.two_le_card_field
#print axioms _root_.LinearAutomorphismCardinality.card_linearMap_eq_pow_finrank_sq
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.card_linearMap_eq_pow_finrank_sq
#print axioms _root_.LinearAutomorphismCardinality.card_linearEquiv_le_pow_finrank_sq
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.card_linearEquiv_le_pow_finrank_sq
#print axioms _root_.LinearAutomorphismCardinality.exponent_le_of_pow_le_two_pow
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.exponent_le_of_pow_le_two_pow
#print axioms _root_.LinearAutomorphismCardinality.exists_dyadic_bracket
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.exists_dyadic_bracket
#print axioms _root_.LinearAutomorphismCardinality.card_linearEquiv_le_two_pow_sq
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.card_linearEquiv_le_two_pow_sq
#print axioms _root_.LinearAutomorphismSubgroupBound.card_subgroup_linearEquiv_le_of_dyadic
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.card_subgroup_linearEquiv_le_of_dyadic
#print axioms _root_.LinearAutomorphismSubgroupBound.card_subgroup_linearEquiv_le_of_card_eq
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.card_subgroup_linearEquiv_le_of_card_eq
#print axioms _root_.LinearAutomorphismSubgroupBound.card_subgroup_linearEquiv_le
#print axioms _root_.OMA.Research.LinearAutomorphismSubgroupBound.Guards.card_subgroup_linearEquiv_le
