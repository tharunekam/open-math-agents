import W08ConicRows
import W08NineteenSaturation

/-!
# Composing nineteen-point saturation with the quartic obstruction

UNCOMPILED until the exact hosted source and all expected dependency reports
pass. This module composes the two displayed local imports. It does not assert
that an arbitrary geometric configuration admits the parameter map below.
The injectivity, nonzero values, and full squared-color formula are explicit
hypotheses; constructing them from an actual conic remains a separate task.
-/

open Finset
open scoped Classical BigOperators

noncomputable section

namespace W08ConicObstruction

variable {α : Type*} [DecidableEq α]

private theorem image_erase_of_injOn (S : Finset α) (f : α → ℝ)
    (hf : Set.InjOn f (S : Set α)) {b : α} (hb : b ∈ S) :
    (S.erase b).image f = (S.image f).erase (f b) := by
  ext u
  constructor
  · intro hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    exact mem_erase.mpr
      ⟨fun h => (mem_erase.mp hz).1 (hf (mem_of_mem_erase hz) hb h),
        mem_image.mpr ⟨z, mem_of_mem_erase hz, rfl⟩⟩
  · intro hu
    obtain ⟨hne, hu⟩ := mem_erase.mp hu
    obtain ⟨z, hz, heq⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨z, mem_erase.mpr ⟨?_, hz⟩, heq⟩
    intro hzb
    subst z
    exact hne heq.symm

private theorem row_sum_transport (S : Finset α) (f : α → ℝ)
    (hf : Set.InjOn f (S : Set α)) (A K : ℝ) {b : α} (hb : b ∈ S) :
    (∑ v ∈ (S.image f).erase (f b), W08ConicRows.RadiusSquare A K (f b) v) =
      ∑ z ∈ S.erase b, W08ConicRows.RadiusSquare A K (f b) (f z) := by
  rw [← image_erase_of_injOn S f hf hb]
  apply Finset.sum_image
  intro z hz w hw heq
  exact hf (mem_of_mem_erase hz) (mem_of_mem_erase hw) heq

/-- Nineteen rainbow-four points cannot have both the full radius formula and
no rainbow five-set. The parameter map may be squared conic coordinates, but
that interpretation is not used or silently assumed. -/
theorem no_nineteen_model (X : Finset α) (c : Finset α → ℝ)
    (f : α → ℝ) (K : ℝ) (hX : X.card = 19)
    (hf : Set.InjOn f (X : Set α)) (hK : K ≠ 0)
    (nonzero : ∀ a ∈ X, f a ≠ 0)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (realizes : ∀ a ∈ X, ∀ b ∈ X.erase a, ∀ z ∈ (X.erase a).erase b,
      (c ({a, b, z} : Finset α)) ^ 2 =
        W08ConicRows.RadiusSquare (f a) K (f b) (f z))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) : False := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  let S := X.erase a
  have hfS : Set.InjOn f (S : Set α) := by
    intro u hu v hv heq
    exact hf (mem_of_mem_erase hu) (mem_of_mem_erase hv) heq
  have hS : S.card = 18 := by
    dsimp [S]
    rw [card_erase_of_mem ha, hX]
  have himage : (S.image f).card = 18 := by
    rw [card_image_of_injOn hfS, hS]
  have image_nonzero : ∀ u ∈ S.image f, u ≠ 0 := by
    intro u hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hu
    exact nonzero b (mem_of_mem_erase hb)
  obtain ⟨C, rows⟩ := W08NineteenSaturation.squared_row_sum_constant
    X c hX rainbow4 no5 ha
  apply W08ConicRows.no_uniform_rows_eighteen (S.image f) (f a) K
    himage (nonzero a ha) hK image_nonzero
  refine ⟨C, ?_⟩
  intro u hu
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hu
  calc
    (∑ v ∈ (S.image f).erase (f b), W08ConicRows.RadiusSquare (f a) K (f b) v) =
        ∑ z ∈ S.erase b, W08ConicRows.RadiusSquare (f a) K (f b) (f z) :=
      row_sum_transport S f hfS (f a) K hb
    _ = ∑ z ∈ (X.erase a).erase b, (c ({a, b, z} : Finset α)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro z hz
      exact (realizes a ha b hb z hz).symm
    _ = C := rows b hb

/-- A concrete rainbow-five conclusion from the explicit parameter model. -/
theorem exists_rainbow_five (X : Finset α) (c : Finset α → ℝ)
    (f : α → ℝ) (K : ℝ) (hX : X.card = 19)
    (hf : Set.InjOn f (X : Set α)) (hK : K ≠ 0)
    (nonzero : ∀ a ∈ X, f a ≠ 0)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (realizes : ∀ a ∈ X, ∀ b ∈ X.erase a, ∀ z ∈ (X.erase a).erase b,
      (c ({a, b, z} : Finset α)) ^ 2 =
        W08ConicRows.RadiusSquare (f a) K (f b) (f z)) :
    ∃ Y ⊆ X, Y.card = 5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  by_contra h
  apply no_nineteen_model X c f K hX hf hK nonzero rainbow4 realizes
  intro Y hYX hY hinj
  exact h ⟨Y, hYX, hY, hinj⟩

end W08ConicObstruction

namespace W08ConicObstructionGuards

variable {α : Type*} [DecidableEq α]

/-- The complete rational formula is expanded independently of RadiusSquare. -/
theorem impossibility_explicit (X : Finset α) (c : Finset α → ℝ)
    (f : α → ℝ) (K : ℝ) (hX : X.card = 19)
    (hf : Set.InjOn f (X : Set α)) (hK : K ≠ 0)
    (nonzero : ∀ a ∈ X, f a ≠ 0)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (realizes : ∀ a ∈ X, ∀ b ∈ X.erase a, ∀ z ∈ (X.erase a).erase b,
      (c ({a, b, z} : Finset α)) ^ 2 =
        ((f a * f b + K) * (f a * f z + K) * (f b * f z + K)) /
          (4 * K * f a * f b * f z))
    (no5 : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) : False :=
  _root_.W08ConicObstruction.no_nineteen_model
    X c f K hX hf hK nonzero rainbow4 realizes no5

theorem rainbow_five_explicit (X : Finset α) (c : Finset α → ℝ)
    (f : α → ℝ) (K : ℝ) (hX : X.card = 19)
    (hf : Set.InjOn f (X : Set α)) (hK : K ≠ 0)
    (nonzero : ∀ a ∈ X, f a ≠ 0)
    (rainbow4 : ∀ Q ⊆ X, Q.card = 4 →
      Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
    (realizes : ∀ a ∈ X, ∀ b ∈ X.erase a, ∀ z ∈ (X.erase a).erase b,
      (c ({a, b, z} : Finset α)) ^ 2 =
        ((f a * f b + K) * (f a * f z + K) * (f b * f z + K)) /
          (4 * K * f a * f b * f z)) :
    ∃ Y ⊆ X, Y.card = 5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) :=
  _root_.W08ConicObstruction.exists_rainbow_five
    X c f K hX hf hK nonzero rainbow4 realizes

end W08ConicObstructionGuards

end

#print axioms _root_.W08ConicObstruction.no_nineteen_model
#print axioms _root_.W08ConicObstruction.exists_rainbow_five
#print axioms _root_.W08ConicObstructionGuards.impossibility_explicit
#print axioms _root_.W08ConicObstructionGuards.rainbow_five_explicit
