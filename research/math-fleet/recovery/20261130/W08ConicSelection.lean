import Mathlib

/-!
# Direct or reciprocal seven-parameter selection

UNCOMPILED: these exact bytes and all eight reports require a hosted kernel
check. This is a scalar selection lemma, with no geometric conclusion.

The surrounding conic strategy is credited to the same-fork continuation
SEVEN_ON_A_HYPERBOLA.md at project commit
4a70269a65ca7e854b93d099f917d0bc956a30c7, blob
cb0f83081cbb4777e828a545c96b1a740669f117. The present finite sorting adapter,
explicit eleven-parameter alternatives, and ten-parameter boundary are a
new isolated implementation for that strategy.

Both direct and reciprocal exclusions are explicit in the ten-parameter
boundary. No reciprocal invariance of a geometric or scalar coloring is
assumed or proved here. The four-product predicate covers every ordering
of four distinct labels, not only increasing quadruples.
-/

namespace W08ConicSelection

/-- Every four distinct labels have product strictly greater than one. -/
def FourAbove (σ : Fin 7 → ℝ) : Prop :=
  ∀ a b c d : Fin 7,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    1 < σ a * σ b * σ c * σ d

/-- The entire input required of a selected positive ordered family. -/
def GoodSeven (σ : Fin 7 → ℝ) : Prop :=
  (∀ i, 0 < σ i) ∧ StrictMono σ ∧ FourAbove σ

private def sortFour (a b c d : Fin 7) : Fin 4 → Fin 7 :=
  ![min (min a b) (min c d),
    min (max (min a b) (min c d)) (min (max a b) (max c d)),
    max (max (min a b) (min c d)) (min (max a b) (max c d)),
    max (max a b) (max c d)]

/-- A closed finite certificate for the fixed four-input sorting network. -/
private theorem sortFour_certificate (a b c d : Fin 7)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (0 : Fin 7) ≤ sortFour a b c d 0 ∧
      (1 : Fin 7) ≤ sortFour a b c d 1 ∧
      (2 : Fin 7) ≤ sortFour a b c d 2 ∧
      (3 : Fin 7) ≤ sortFour a b c d 3 ∧
      [a, b, c, d].Perm
        [sortFour a b c d 0, sortFour a b c d 1,
         sortFour a b c d 2, sortFour a b c d 3] := by
  have all : ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (0 : Fin 7) ≤ sortFour a b c d 0 ∧
        (1 : Fin 7) ≤ sortFour a b c d 1 ∧
        (2 : Fin 7) ≤ sortFour a b c d 2 ∧
        (3 : Fin 7) ≤ sortFour a b c d 3 ∧
        [a, b, c, d].Perm
          [sortFour a b c d 0, sortFour a b c d 1,
           sortFour a b c d 2, sortFour a b c d 3] := by decide
  exact all a b c d hab hac had hbc hbd hcd

private theorem four_product_lower (σ : Fin 7 → ℝ)
    (hpos : ∀ i, 0 < σ i) (hmono : Monotone σ)
    (a b c d : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    σ 0 * σ 1 * σ 2 * σ 3 ≤ σ a * σ b * σ c * σ d := by
  obtain ⟨h0, h1, h2, h3, hp⟩ :=
    sortFour_certificate a b c d hab hac had hbc hbd hcd
  have prod_eq : σ a * σ b * σ c * σ d =
      σ (sortFour a b c d 0) * σ (sortFour a b c d 1) *
        σ (sortFour a b c d 2) * σ (sortFour a b c d 3) := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, mul_assoc] using (hp.map σ).prod_eq
  have h01 := mul_le_mul (hmono h0) (hmono h1) (hpos 1).le
    (hpos (sortFour a b c d 0)).le
  have h012 := mul_le_mul h01 (hmono h2) (hpos 2).le
    (mul_nonneg (hpos (sortFour a b c d 0)).le
      (hpos (sortFour a b c d 1)).le)
  have h0123 := mul_le_mul h012 (hmono h3) (hpos 3).le
    (mul_nonneg
      (mul_nonneg (hpos (sortFour a b c d 0)).le
        (hpos (sortFour a b c d 1)).le)
      (hpos (sortFour a b c d 2)).le)
  exact h0123.trans_eq prod_eq.symm

/-- The unordered four-label condition is exactly the first-four threshold
for any positive weakly increasing seven-parameter family. -/
theorem four_threshold_iff (σ : Fin 7 → ℝ)
    (hpos : ∀ i, 0 < σ i) (hmono : Monotone σ) :
    FourAbove σ ↔ 1 < σ 0 * σ 1 * σ 2 * σ 3 := by
  constructor
  · intro h
    exact h 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · intro h a b c d hab hac had hbc hbd hcd
    exact lt_of_lt_of_le h
      (four_product_lower σ hpos hmono a b c d hab hac had hbc hbd hcd)

def topEleven (i : Fin 7) : Fin 11 :=
  ⟨i.val + 4, by have hi := i.isLt; omega⟩

def bottomElevenRev (i : Fin 7) : Fin 11 :=
  ⟨6 - i.val, by omega⟩

def topTen (i : Fin 7) : Fin 10 :=
  ⟨i.val + 3, by have hi := i.isLt; omega⟩

def bottomTenRev (i : Fin 7) : Fin 10 :=
  ⟨6 - i.val, by omega⟩

private theorem topEleven_strictMono : StrictMono topEleven := by
  intro i j hij
  change i.val + 4 < j.val + 4
  change i.val < j.val at hij
  omega

private theorem bottomElevenRev_strictAnti : StrictAnti bottomElevenRev := by
  intro i j hij
  change 6 - j.val < 6 - i.val
  change i.val < j.val at hij
  have hj := j.isLt
  omega

private theorem topTen_strictMono : StrictMono topTen := by
  intro i j hij
  change i.val + 3 < j.val + 3
  change i.val < j.val at hij
  omega

private theorem bottomTenRev_strictAnti : StrictAnti bottomTenRev := by
  intro i j hij
  change 6 - j.val < 6 - i.val
  change i.val < j.val at hij
  have hj := j.isLt
  omega

private theorem inverse_four (a b c d : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    d⁻¹ * c⁻¹ * b⁻¹ * a⁻¹ = (a * b * c * d)⁻¹ := by
  field_simp [ha, hb, hc, hd] <;> ring

/-- Eleven positive increasing parameters supply one of two explicit
seven-label families with all four-distinct products above one. -/
theorem eleven_selection (ρ : Fin 11 → ℝ)
    (hpos : ∀ i, 0 < ρ i) (hinc : StrictMono ρ) :
    GoodSeven (fun i => ρ (topEleven i)) ∨
      GoodSeven (fun i => (ρ (bottomElevenRev i))⁻¹) := by
  have topPos : ∀ i, 0 < ρ (topEleven i) := fun i => hpos _
  have topInc : StrictMono (fun i => ρ (topEleven i)) := by
    intro i j hij
    exact hinc (topEleven_strictMono hij)
  have revPos : ∀ i, 0 < (ρ (bottomElevenRev i))⁻¹ :=
    fun i => inv_pos.mpr (hpos _)
  have revInc : StrictMono (fun i => (ρ (bottomElevenRev i))⁻¹) := by
    intro i j hij
    exact (inv_lt_inv₀ (hpos _) (hpos _)).mpr
      (hinc (bottomElevenRev_strictAnti hij))
  by_cases hU : 1 < ρ 4 * ρ 5 * ρ 6 * ρ 7
  · left
    refine ⟨topPos, topInc, ?_⟩
    apply (four_threshold_iff _ topPos topInc.monotone).mpr
    change 1 < ρ 4 * ρ 5 * ρ 6 * ρ 7
    exact hU
  · right
    have commonPos : 0 < ρ 4 * ρ 5 * ρ 6 :=
      mul_pos (mul_pos (hpos 4) (hpos 5)) (hpos 6)
    have hLU : ρ 3 * ρ 4 * ρ 5 * ρ 6 < ρ 4 * ρ 5 * ρ 6 * ρ 7 := by
      calc
        ρ 3 * ρ 4 * ρ 5 * ρ 6 = ρ 3 * (ρ 4 * ρ 5 * ρ 6) := by ring
        _ < ρ 7 * (ρ 4 * ρ 5 * ρ 6) :=
          mul_lt_mul_of_pos_right (hinc (by decide : (3 : Fin 11) < 7)) commonPos
        _ = ρ 4 * ρ 5 * ρ 6 * ρ 7 := by ring
    have hL : ρ 3 * ρ 4 * ρ 5 * ρ 6 < 1 :=
      lt_of_lt_of_le hLU (le_of_not_gt hU)
    have hLpos : 0 < ρ 3 * ρ 4 * ρ 5 * ρ 6 :=
      mul_pos (mul_pos (mul_pos (hpos 3) (hpos 4)) (hpos 5)) (hpos 6)
    refine ⟨revPos, revInc, ?_⟩
    apply (four_threshold_iff _ revPos revInc.monotone).mpr
    change 1 < (ρ 6)⁻¹ * (ρ 5)⁻¹ * (ρ 4)⁻¹ * (ρ 3)⁻¹
    rw [inverse_four (ρ 3) (ρ 4) (ρ 5) (ρ 6)
      (hpos 3).ne' (hpos 4).ne' (hpos 5).ne' (hpos 6).ne']
    exact (one_lt_inv₀ hLpos).mpr hL

/-- Failure of both fixed seven-parameter thresholds for ten increasing
positive values forces the shared middle-four product to equal one. -/
theorem ten_middle_product (ρ : Fin 10 → ℝ)
    (hpos : ∀ i, 0 < ρ i) (hinc : StrictMono ρ)
    (noTop : ¬ FourAbove (fun i => ρ (topTen i)))
    (noRev : ¬ FourAbove (fun i => (ρ (bottomTenRev i))⁻¹)) :
    ρ 3 * ρ 4 * ρ 5 * ρ 6 = 1 := by
  have topPos : ∀ i, 0 < ρ (topTen i) := fun i => hpos _
  have topInc : StrictMono (fun i => ρ (topTen i)) := by
    intro i j hij
    exact hinc (topTen_strictMono hij)
  have revPos : ∀ i, 0 < (ρ (bottomTenRev i))⁻¹ :=
    fun i => inv_pos.mpr (hpos _)
  have revInc : StrictMono (fun i => (ρ (bottomTenRev i))⁻¹) := by
    intro i j hij
    exact (inv_lt_inv₀ (hpos _) (hpos _)).mpr
      (hinc (bottomTenRev_strictAnti hij))
  have hMpos : 0 < ρ 3 * ρ 4 * ρ 5 * ρ 6 :=
    mul_pos (mul_pos (mul_pos (hpos 3) (hpos 4)) (hpos 5)) (hpos 6)
  have upper : ρ 3 * ρ 4 * ρ 5 * ρ 6 ≤ 1 := by
    apply le_of_not_gt
    intro h
    apply noTop
    apply (four_threshold_iff _ topPos topInc.monotone).mpr
    change 1 < ρ 3 * ρ 4 * ρ 5 * ρ 6
    exact h
  have invUpper : (ρ 3 * ρ 4 * ρ 5 * ρ 6)⁻¹ ≤ 1 := by
    apply le_of_not_gt
    intro h
    apply noRev
    apply (four_threshold_iff _ revPos revInc.monotone).mpr
    change 1 < (ρ 6)⁻¹ * (ρ 5)⁻¹ * (ρ 4)⁻¹ * (ρ 3)⁻¹
    rw [inverse_four (ρ 3) (ρ 4) (ρ 5) (ρ 6)
      (hpos 3).ne' (hpos 4).ne' (hpos 5).ne' (hpos 6).ne']
    exact h
  exact le_antisymm upper ((inv_le_one₀ hMpos).mp invUpper)

/-- The same boundary follows from exclusions on all injective seven-label
selections, provided the reciprocal exclusion is separately supplied. -/
theorem ten_middle_of_no_seven (ρ : Fin 10 → ℝ)
    (hpos : ∀ i, 0 < ρ i) (hinc : StrictMono ρ)
    (noDirect : ∀ ι : Fin 7 → Fin 10, Function.Injective ι →
      ¬ FourAbove (fun i => ρ (ι i)))
    (noReciprocal : ∀ ι : Fin 7 → Fin 10, Function.Injective ι →
      ¬ FourAbove (fun i => (ρ (ι i))⁻¹)) :
    ρ 3 * ρ 4 * ρ 5 * ρ 6 = 1 := by
  exact ten_middle_product ρ hpos hinc
    (noDirect topTen topTen_strictMono.injective)
    (noReciprocal bottomTenRev bottomTenRev_strictAnti.injective)

end W08ConicSelection

namespace W08ConicSelectionGuards

theorem four_threshold_explicit (σ : Fin 7 → ℝ)
    (hpos : ∀ i, 0 < σ i) (hmono : Monotone σ) :
    (∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 < σ a * σ b * σ c * σ d) ↔
      1 < σ 0 * σ 1 * σ 2 * σ 3 :=
  _root_.W08ConicSelection.four_threshold_iff σ hpos hmono

theorem eleven_selection_explicit (ρ : Fin 11 → ℝ)
    (hpos : ∀ i, 0 < ρ i) (hinc : StrictMono ρ) :
    (let σ : Fin 7 → ℝ :=
      fun i => ρ ⟨i.val + 4, by have hi := i.isLt; omega⟩
     (∀ i, 0 < σ i) ∧ StrictMono σ ∧
       ∀ a b c d : Fin 7,
         a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
         1 < σ a * σ b * σ c * σ d) ∨
    (let σ : Fin 7 → ℝ := fun i => (ρ ⟨6 - i.val, by omega⟩)⁻¹
     (∀ i, 0 < σ i) ∧ StrictMono σ ∧
       ∀ a b c d : Fin 7,
         a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
         1 < σ a * σ b * σ c * σ d) := by
  simpa only [_root_.W08ConicSelection.GoodSeven,
    _root_.W08ConicSelection.FourAbove,
    _root_.W08ConicSelection.topEleven,
    _root_.W08ConicSelection.bottomElevenRev] using
      _root_.W08ConicSelection.eleven_selection ρ hpos hinc

theorem ten_boundary_explicit (ρ : Fin 10 → ℝ)
    (hpos : ∀ i, 0 < ρ i) (hinc : StrictMono ρ) :
    let direct : Fin 7 → ℝ :=
      fun i => ρ ⟨i.val + 3, by have hi := i.isLt; omega⟩
    let reciprocal : Fin 7 → ℝ := fun i => (ρ ⟨6 - i.val, by omega⟩)⁻¹
    (¬ ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 < direct a * direct b * direct c * direct d) →
    (¬ ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 < reciprocal a * reciprocal b * reciprocal c * reciprocal d) →
      ρ 3 * ρ 4 * ρ 5 * ρ 6 = 1 := by
  dsimp only
  intro noDirect noReciprocal
  exact _root_.W08ConicSelection.ten_middle_product ρ hpos hinc noDirect noReciprocal

theorem ten_no_selection_explicit (ρ : Fin 10 → ℝ)
    (hpos : ∀ i, 0 < ρ i) (hinc : StrictMono ρ)
    (noDirect : ∀ ι : Fin 7 → Fin 10, Function.Injective ι →
      ¬ ∀ a b c d : Fin 7,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        1 < ρ (ι a) * ρ (ι b) * ρ (ι c) * ρ (ι d))
    (noReciprocal : ∀ ι : Fin 7 → Fin 10, Function.Injective ι →
      ¬ ∀ a b c d : Fin 7,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        1 < (ρ (ι a))⁻¹ * (ρ (ι b))⁻¹ * (ρ (ι c))⁻¹ * (ρ (ι d))⁻¹) :
    ρ 3 * ρ 4 * ρ 5 * ρ 6 = 1 :=
  _root_.W08ConicSelection.ten_middle_of_no_seven ρ hpos hinc noDirect noReciprocal

end W08ConicSelectionGuards

#print axioms _root_.W08ConicSelection.four_threshold_iff
#print axioms _root_.W08ConicSelection.eleven_selection
#print axioms _root_.W08ConicSelection.ten_middle_product
#print axioms _root_.W08ConicSelection.ten_middle_of_no_seven
#print axioms _root_.W08ConicSelectionGuards.four_threshold_explicit
#print axioms _root_.W08ConicSelectionGuards.eleven_selection_explicit
#print axioms _root_.W08ConicSelectionGuards.ten_boundary_explicit
#print axioms _root_.W08ConicSelectionGuards.ten_no_selection_explicit
