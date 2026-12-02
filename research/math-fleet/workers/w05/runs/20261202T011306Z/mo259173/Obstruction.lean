import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

namespace MO259173

open scoped BigOperators

theorem sum_zeroTest_eq_choose (x : Fin 16 → ZMod 6) (j : ℕ) :
    (∑ t ∈ (Finset.univ : Finset (Fin 16)).powersetCard j,
      (if ∀ i ∈ t, x i ≠ 0 then (1 : ZMod 6) else 0)) =
      ((Finset.univ.filter (fun i => x i ≠ 0)).card.choose j : ZMod 6) := by
  classical
  have hfilter :
      ((Finset.univ : Finset (Fin 16)).powersetCard j).filter
          (fun t => ∀ i ∈ t, x i ≠ 0) =
        (Finset.univ.filter (fun i => x i ≠ 0)).powersetCard j := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
    simp only [Finset.mem_univ, true_and]
    simp [and_comm]
  rw [← Finset.sum_filter]
  rw [hfilter]
  simp

abbrev Point := Fin 16 → ZMod 6
abbrev RFun := Point → ZMod 6

/-- The indicator of all coordinates from `s` being nonzero. -/
def mon (s : Finset (Fin 16)) : RFun :=
  fun x => if ∀ i ∈ s, x i ≠ 0 then 1 else 0

/-- The elementary symmetric function of the sixteen nonzero indicators. -/
def elem (j : ℕ) : RFun :=
  ∑ s ∈ (Finset.univ : Finset (Fin 16)).powersetCard j, mon s

/-- Coefficients are written as repeated sums, so the obstruction needs only
max-subadditivity for addition and the coordinate-support bound. -/
def witness : RFun :=
  elem 1 + elem 1 + elem 1 + elem 2 + elem 2 + elem 2 + elem 3

theorem witnessDegree (d : RFun → ℕ)
    (hadd : ∀ f g, d (f + g) ≤ max (d f) (d g))
    (hsupp : ∀ (f : RFun) (s : Finset (Fin 16)),
      (∀ x y : Point, (∀ i ∈ s, x i = y i) → f x = f y) → d f ≤ 5 * s.card) :
    d witness ≤ 15 := by
  have hzero : d 0 ≤ 0 := by
    simpa using hsupp 0 ∅ (by intros; rfl)
  have hmon (s : Finset (Fin 16)) : d (mon s) ≤ 5 * s.card := by
    apply hsupp
    intro x y hxy
    have heq : (∀ i ∈ s, x i ≠ 0) ↔ (∀ i ∈ s, y i ≠ 0) := by
      constructor
      · intro hx i hi
        simpa only [← hxy i hi] using hx i hi
      · intro hy i hi
        simpa only [hxy i hi] using hy i hi
    simp only [mon, heq]
  have hsum (u : Finset (Finset (Fin 16))) (k : ℕ)
      (bound : ∀ s ∈ u, d (mon s) ≤ k) : d (∑ s ∈ u, mon s) ≤ k := by
    induction u using Finset.induction_on with
    | empty => simpa using hzero.trans (Nat.zero_le k)
    | @insert s u hs ih =>
      rw [Finset.sum_insert hs]
      apply (hadd _ _).trans
      apply max_le
      · exact bound s (Finset.mem_insert_self ..)
      · apply ih
        exact fun t ht => bound t (Finset.mem_insert_of_mem ht)
  have hele (j : ℕ) : d (elem j) ≤ 5 * j := by
    apply hsum
    intro s hs
    rw [← (Finset.mem_powersetCard.mp hs).2]
    exact hmon s
  have h1 : d (elem 1) ≤ 15 := (hele 1).trans (by decide)
  have h2 : d (elem 2) ≤ 15 := (hele 2).trans (by decide)
  have h3 : d (elem 3) ≤ 15 := hele 3
  unfold witness
  have add15 {f g : RFun} (hf : d f ≤ 15) (hg : d g ≤ 15) : d (f + g) ≤ 15 :=
    (hadd _ _).trans (max_le hf hg)
  exact add15 (add15 (add15 (add15 (add15 (add15 h1 h1) h1) h2) h2) h2) h3

/-- Weight is the entire information required to evaluate the witness. -/
def weight (x : Point) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

private theorem weight_zero_iff (x : Point) : weight x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hempty : (Finset.univ.filter fun i => x i ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp hx
    funext i
    by_contra h
    have hi : i ∈ Finset.univ.filter (fun j => x j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    simp [hempty] at hi
  · rintro rfl
    simp [weight]

/-- This check has 17 scalar cases. The input vectors are never enumerated. -/
private theorem weight_test : ∀ h : Fin 17,
    3 * (h.val.choose 1 : ZMod 6) + 3 * (h.val.choose 2 : ZMod 6) +
        (h.val.choose 3 : ZMod 6) = 0 ↔ h.val = 0 := by decide

theorem uniqueZero :
    ∃! x : Point, witness x = 0 := by
  have heval (x : Point) (j : ℕ) : elem j x = ((weight x).choose j : ZMod 6) := by
    simpa [elem, Finset.sum_apply, mon, weight] using sum_zeroTest_eq_choose x j
  have hiff (x : Point) : witness x = 0 ↔ x = 0 := by
    have hBound : weight x ≤ 16 := by
      simpa [weight] using (Finset.card_le_univ (Finset.univ.filter fun i => x i ≠ 0))
    have hvalue : witness x = 3 * ((weight x).choose 1 : ZMod 6) +
        3 * ((weight x).choose 2 : ZMod 6) + ((weight x).choose 3 : ZMod 6) := by
      simp only [witness, Pi.add_apply, heval]
      ring
    rw [hvalue, ← weight_zero_iff]
    exact weight_test ⟨weight x, by omega⟩
  exact ⟨0, (hiff 0).2 rfl, fun x hx => (hiff x).1 hx⟩

/-- The additive, locality and Chevalley conditions alone are incompatible. -/
theorem no_local_degree :
    ¬ ∃ d : RFun → ℕ,
      (∀ f g, d (f + g) ≤ max (d f) (d g)) ∧
      (∀ (f : RFun) (s : Finset (Fin 16)),
        (∀ x y : Point, (∀ i ∈ s, x i = y i) → f x = f y) → d f ≤ 5 * s.card) ∧
      (∀ (k : ℕ) (fs : Fin k → RFun), (∑ i, d (fs i)) < 16 →
        ¬ ∃! x : Point, ∀ i, fs i x = 0) := by
  rintro ⟨d, hadd, hsupp, hzero⟩
  have hdeg := witnessDegree d hadd hsupp
  have hlt : (∑ _i : Fin 1, d witness) < 16 := by simpa using Nat.lt_succ_of_le hdeg
  apply hzero 1 (fun _ => witness) hlt
  simpa using uniqueZero

/-- All the proposed ideal properties from the source, in arity sixteen modulo
six. The support bound includes the global bound by taking `s = univ`. -/
def IdealDegree (d : RFun → ℕ) : Prop :=
  (∀ p : MvPolynomial (Fin 16) (ZMod 6),
    d (fun x => MvPolynomial.eval x p) ≤ p.totalDegree) ∧
  (∀ f g, d (f * g) ≤ d f + d g) ∧
  (∀ f g, d (f + g) ≤ max (d f) (d g)) ∧
  (∀ (f : RFun) (s : Finset (Fin 16)),
    (∀ x y : Point, (∀ i ∈ s, x i = y i) → f x = f y) → d f ≤ 5 * s.card) ∧
  (∀ (k : ℕ) (fs : Fin k → RFun), (∑ i, d (fs i)) < 16 →
    ¬ ∃! x : Point, ∀ i, fs i x = 0)

/-- A single square-free modulus and arity refute the unrestricted existence
of a degree satisfying all the desiderata, even though the polynomial-only
prime-square statement has a positive answer. -/
theorem no_ideal_degree : ¬ ∃ d : RFun → ℕ, IdealDegree d := by
  rintro ⟨d, _, _, hadd, hsupp, hcw⟩
  exact no_local_degree ⟨d, hadd, hsupp, hcw⟩

end MO259173

