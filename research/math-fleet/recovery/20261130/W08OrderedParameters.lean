import Mathlib

/-!
# Enumerate a finite real set by nondecreasing squared magnitude

UNCOMPILED: this source requires its own actual hosted kernel check.
The genuine ordering is the lexicographic order on (x^2, x). Its second
coordinate retains distinct values with the same square, including x and
-x. Neither injectivity of squaring nor nonzero parameters is assumed.
-/

namespace W08OrderedParameters
open Finset
open scoped Classical

/-- A finite real set has an injective complete enumeration with monotone
squared values. Ties are resolved by the original real value. -/
theorem exists_ordered_parameters (S : Finset ℝ) {n : ℕ} (hS : S.card = n) :
    ∃ t : Fin n → ℝ, Function.Injective t ∧
      Finset.univ.image t = S ∧ Monotone (fun i => t i ^ 2) := by
  let key : ℝ → ℝ ×ₗ ℝ := fun x => toLex (x ^ 2, x)
  have key_inj : Function.Injective key := by
    intro x y h
    exact congrArg (fun z : ℝ ×ₗ ℝ => (ofLex z).2) h
  let K : Finset (ℝ ×ₗ ℝ) := S.image key
  have hK : K.card = n := (card_image_of_injective S key_inj).trans hS
  let k : Fin n ↪o (ℝ ×ₗ ℝ) := K.orderEmbOfFin hK
  let t : Fin n → ℝ := fun i => (ofLex (k i)).2
  have key_t (i : Fin n) : key (t i) = k i := by
    have hki : k i ∈ S.image key := orderEmbOfFin_mem K hK i
    obtain ⟨x, hx, heq⟩ := mem_image.mp hki
    change key ((ofLex (k i)).2) = k i
    rw [← heq]
    rfl
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i j hij
    apply k.injective
    calc
      k i = key (t i) := (key_t i).symm
      _ = key (t j) := congrArg key hij
      _ = k j := key_t j
  · have image_keys : Finset.univ.image k = K := image_orderEmbOfFin_univ K hK
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hki : k i ∈ K := orderEmbOfFin_mem K hK i
      have hti : key (t i) ∈ K := (key_t i).symm ▸ hki
      obtain ⟨y, hy, hyt⟩ := mem_image.mp hti
      exact key_inj hyt ▸ hy
    · intro hx
      have hxK : key x ∈ K := mem_image.mpr ⟨x, hx, rfl⟩
      rw [← image_keys] at hxK
      obtain ⟨i, hi, hix⟩ := mem_image.mp hxK
      exact mem_image.mpr ⟨i, hi, key_inj ((key_t i).trans hix)⟩
  · intro i j hij
    have hle := Prod.Lex.monotone_fst (k i) (k j) (k.monotone hij)
    rw [← key_t i, ← key_t j] at hle
    exact hle

theorem exists_nineteen (S : Finset ℝ) (hS : S.card = 19) :
    ∃ t : Fin 19 → ℝ, Function.Injective t ∧
      Finset.univ.image t = S ∧ Monotone (fun i => t i ^ 2) :=
  exists_ordered_parameters S hS

end W08OrderedParameters

namespace W08OrderedParametersGuards
open Finset
open scoped Classical

/-- Independent pointwise injectivity, exact range, and weak square ordering.
The ordering permits equal squares at different indices. -/
theorem nineteen_explicit (S : Finset ℝ) (hS : S.card = 19) :
    ∃ t : Fin 19 → ℝ,
      (∀ i j : Fin 19, t i = t j → i = j) ∧
      (∀ x : ℝ, x ∈ S ↔ ∃ i : Fin 19, t i = x) ∧
      (∀ i j : Fin 19, i ≤ j → t i ^ 2 ≤ t j ^ 2) := by
  obtain ⟨t, hinj, himage, hmono⟩ :=
    _root_.W08OrderedParameters.exists_nineteen S hS
  refine ⟨t, hinj, ?_, hmono⟩
  intro x
  rw [← himage]
  simp only [mem_image, mem_univ, true_and]

end W08OrderedParametersGuards

#print axioms _root_.W08OrderedParameters.exists_ordered_parameters
#print axioms _root_.W08OrderedParameters.exists_nineteen
#print axioms _root_.W08OrderedParametersGuards.nineteen_explicit
