import W08ConicCap

/-!
# Four-cycle support and incidence caps from the actual conic theorem

UNCOMPILED: this source and its exact dependencies require a hosted check.
Only the actual supported four-set and its actual external apexes are
normalized. No whole-configuration conic or fan-cover premise is added.
The statements hold for any finite X in the original general position;
there is no assumption that X has cardinality thirty-seven.
-/

namespace W08ConicFanCap
open Finset EuclideanGeometry
open scoped Classical BigOperators

/-- The four vertices and every actual external apex lie on the same
normalized conic supplied by the original fan-support theorem. -/
theorem supported_union_card_le_eighteen (X Q : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hQ : Q ∈ X.powersetCard 4)
    (supported : ∃ a ∈ X, a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    (Q ∪ X.filter (fun a => a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)).card ≤ 18 := by
  let S := Q ∪ X.filter (fun a => a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)
  have QX : Q ⊆ X := (mem_powersetCard.mp hQ).1
  have SX : S ⊆ X := by
    intro x hx
    rcases mem_union.mp hx with hxQ | hxA
    · exact QX hxQ
    · exact (mem_filter.mp hxA).1
  obtain ⟨e, κ, hk, normalized⟩ :=
    _root_.W08ConicNormalization.normalize_fan_support X Q gp hQ supported
  apply _root_.W08ConicCap.normalized_card_le_eighteen X S gp SX e κ hk
  · intro x hx
    apply normalized x
    rcases mem_union.mp hx with hxQ | hxA
    · exact Or.inl hxQ
    · exact Or.inr (mem_filter.mp hxA)
  · rintro ⟨Y, hYS, hY5, rainbow⟩
    exact noRainbow ⟨Y, hYS.trans SX, hY5, rainbow⟩

/-- Every actual four-subset has at most fourteen external fan apexes.
An unsupported four-subset has zero such apexes. -/
theorem external_apices_le_fourteen (X Q : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (hQ : Q ∈ X.powersetCard 4)
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    (X.filter (fun a => a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)).card ≤ 14 := by
  let A := X.filter (fun a => a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)
  change A.card ≤ 14
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨haX, haQ, fan⟩ := mem_filter.mp ha
    have cap : (Q ∪ A).card ≤ 18 :=
      supported_union_card_le_eighteen X Q gp hQ ⟨a, haX, haQ, fan⟩ noRainbow
    have disjoint : Disjoint Q A := by
      apply Finset.disjoint_left.mpr
      intro x hxQ hxA
      exact (mem_filter.mp hxA).2.1 hxQ
    have Q4 : Q.card = 4 := (mem_powersetCard.mp hQ).2
    rw [card_union_of_disjoint disjoint, Q4] at cap
    omega
  · have zero : A.card = 0 := by
      by_contra hn
      have pos : 0 < A.card := by omega
      exact hA (card_pos.mp pos)
    omega

/-- Count the same actual incidences by their supporting four-subsets.
The original swap identity needs no fixed ambient cardinality. -/
theorem fan_incidence_le_fourteen_support (X : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    (∑ a ∈ X, (((X.erase a).powersetCard 4).filter
      (fun Q => _root_.OMA.FanHyperbola.cycP a Q)).card) ≤
      14 * ((X.powersetCard 4).filter
        (fun Q => ∃ a ∈ X, a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)).card := by
  rw [_root_.OMA.FanHyperbola.swap_sum X]
  calc
    _ ≤ ∑ Q ∈ (X.powersetCard 4).filter
        (fun Q => ∃ a ∈ X, a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q), (14 : ℕ) := by
      apply sum_le_sum
      intro Q hQ
      exact external_apices_le_fourteen X Q gp (mem_filter.mp hQ).1 noRainbow
    _ = 14 * ((X.powersetCard 4).filter
        (fun Q => ∃ a ∈ X, a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)).card := by
      rw [sum_const, smul_eq_mul, Nat.mul_comm]

end W08ConicFanCap

namespace W08ConicFanCapGuards
open Finset EuclideanGeometry
open scoped Classical BigOperators

/-- Preserve both exact filter decisions when expanding the original fan predicate. -/
private theorem filter_transport {β : Type*} (s t : Finset β)
    (p q : β → Prop) (dp : DecidablePred p) (dq : DecidablePred q)
    (sets : s = t) (h : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter β p dp s = @Finset.filter β q dq t := by
  subst t
  exact @_root_.Finset.filter_congr β p q dp dq s h

theorem supported_union_explicit (X Q : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (QX : Q ⊆ X) (Q4 : Q.card = 4)
    (supported : ∃ a ∈ X, a ∉ Q ∧
      ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    (Q ∪ X.filter (fun a => a ∉ Q ∧
      ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)).card ≤ 18 := by
  calc
    _ = (Q ∪ X.filter (fun a => a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)).card := by
      apply congrArg Finset.card
      apply congrArg (fun A : Finset ℝ² => Q ∪ A)
      apply filter_transport
      · rfl
      · intro a ha
        rfl
    _ ≤ 18 := _root_.W08ConicFanCap.supported_union_card_le_eighteen
      X Q gp (mem_powersetCard.mpr ⟨QX, Q4⟩) supported noRainbow

theorem external_apices_explicit (X Q : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (QX : Q ⊆ X) (Q4 : Q.card = 4)
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    (X.filter (fun a => a ∉ Q ∧
      ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)).card ≤ 14 := by
  calc
    _ = (X.filter (fun a => a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)).card := by
      apply congrArg Finset.card
      apply filter_transport
      · rfl
      · intro a ha
        rfl
    _ ≤ 14 := _root_.W08ConicFanCap.external_apices_le_fourteen
      X Q gp (mem_powersetCard.mpr ⟨QX, Q4⟩) noRainbow

/-- Both actual counts are independently expanded, retaining erased-apex
membership, the external-apex condition, and the same original circles. -/
theorem incidence_explicit (X : Finset ℝ²)
    (gp : _root_.EuclideanGeometry.InGeneralPosition (X : Set ℝ²))
    (noRainbow : ¬ ∃ Y ⊆ X, Y.card = 5 ∧ _root_.Erdos827.HasDistinctCircumradii Y) :
    (∑ a ∈ X, (((X.erase a).powersetCard 4).filter
      (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
        _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)).card) ≤
      14 * ((X.powersetCard 4).filter
        (fun Q => ∃ a ∈ X, a ∉ Q ∧
          ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧
            _root_.Erdos827.OnCircleOfRadius {a, b₁, b₂} r ∧
            _root_.Erdos827.OnCircleOfRadius {a, b₂, b₃} r ∧
            _root_.Erdos827.OnCircleOfRadius {a, b₃, b₄} r ∧
            _root_.Erdos827.OnCircleOfRadius {a, b₄, b₁} r)).card := by
  calc
    _ = ∑ a ∈ X, (((X.erase a).powersetCard 4).filter
        (fun Q => _root_.OMA.FanHyperbola.cycP a Q)).card := by
      apply sum_congr rfl
      intro a ha
      apply congrArg Finset.card
      apply filter_transport
      · rfl
      · intro Q hQ
        rfl
    _ ≤ 14 * ((X.powersetCard 4).filter
        (fun Q => ∃ a ∈ X, a ∉ Q ∧ _root_.OMA.FanHyperbola.cycP a Q)).card :=
      _root_.W08ConicFanCap.fan_incidence_le_fourteen_support X gp noRainbow
    _ = _ := by
      apply congrArg (fun n : ℕ => 14 * n)
      apply congrArg Finset.card
      apply filter_transport
      · rfl
      · intro Q hQ
        rfl

end W08ConicFanCapGuards

#print axioms _root_.W08ConicNormalization.normalize_fan_support
#print axioms _root_.W08ConicCap.normalized_card_le_eighteen
#print axioms _root_.OMA.FanHyperbola.swap_sum
#print axioms _root_.W08ConicFanCap.supported_union_card_le_eighteen
#print axioms _root_.W08ConicFanCap.external_apices_le_fourteen
#print axioms _root_.W08ConicFanCap.fan_incidence_le_fourteen_support
#print axioms _root_.W08ConicFanCapGuards.supported_union_explicit
#print axioms _root_.W08ConicFanCapGuards.external_apices_explicit
#print axioms _root_.W08ConicFanCapGuards.incidence_explicit
