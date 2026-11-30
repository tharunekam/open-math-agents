import Mathlib
import W08ConicSelection

/-!
# Seven scalar parameters selected from nineteen signed parameters

UNCOMPILED: the exact source and all six reports require a hosted kernel
check. The only local input is W08ConicSelection. No circle, coloring, or
geometric cardinality conclusion is asserted here.

This isolated implementation follows the same-fork conic continuation
SEVEN_ON_A_HYPERBOLA.md at project commit
4a70269a65ca7e854b93d099f917d0bc956a30c7, blob
cb0f83081cbb4777e828a545c96b1a740669f117, and the recovery discussion's
even-index and antipodal-replacement argument.

The scale is retained explicitly: a normalized four-product equal to one
forces the corresponding raw product to be either k squared or its negative.
Only the positive alternative is excluded by the supplied four-label premise.
-/

namespace W08ConicNineteenSelection
open W08ConicSelection

def evenTen (i : Fin 10) : Fin 19 :=
  ⟨2 * i.val, by have hi := i.isLt; omega⟩

private def insertedEleven : Fin 11 → Fin 19 :=
  ![0, 2, 4, 6, 7, 8, 10, 12, 14, 16, 18]

private theorem opposite_of_equal_squares (t : Fin 19 → ℝ)
    (hinj : Function.Injective t) (i j : Fin 19)
    (hij : i ≠ j) (hsq : t i ^ 2 = t j ^ 2) : t i = -(t j) := by
  have hfactor : (t i - t j) * (t i + t j) = 0 := by nlinarith [hsq]
  rcases mul_eq_zero.mp hfactor with hdiff | hsum
  · exact False.elim (hij (hinj (sub_eq_zero.mp hdiff)))
  · linarith

/-- Three distinct raw parameters cannot have the same square. A gap of
two positions therefore makes weakly ordered squares strictly increase. -/
private theorem square_lt_of_gap (t : Fin 19 → ℝ)
    (hinj : Function.Injective t) (hmono : Monotone (fun i => t i ^ 2))
    (i j : Fin 19) (gap : i.val + 2 ≤ j.val) : t i ^ 2 < t j ^ 2 := by
  have hij : i < j := by change i.val < j.val; omega
  let m : Fin 19 := ⟨i.val + 1, by have hj := j.isLt; omega⟩
  have him : i < m := by change i.val < i.val + 1; omega
  have hmj : m < j := by change i.val + 1 < j.val; omega
  by_contra hnot
  have heq : t i ^ 2 = t j ^ 2 :=
    le_antisymm (hmono hij.le) (le_of_not_gt hnot)
  have hmi : t m ^ 2 = t i ^ 2 := by
    apply le_antisymm
    · exact (hmono hmj.le).trans_eq heq.symm
    · exact hmono him.le
  have hnegM := opposite_of_equal_squares t hinj m i him.ne' hmi
  have hnegJ := opposite_of_equal_squares t hinj j i hij.ne' heq.symm
  exact hmj.ne (hinj (hnegM.trans hnegJ.symm))

/-- The ten even-indexed normalized squares are strictly increasing. -/
theorem even_normalized_strictMono (κ : ℝ) (t : Fin 19 → ℝ)
    (hk : κ ≠ 0) (hinj : Function.Injective t)
    (hmono : Monotone (fun i => t i ^ 2)) :
    StrictMono (fun i : Fin 10 => t (evenTen i) ^ 2 / |κ|) := by
  intro i j hij
  apply div_lt_div_of_pos_right _ (abs_pos.mpr hk)
  apply square_lt_of_gap t hinj hmono (evenTen i) (evenTen j)
  change 2 * i.val + 2 ≤ 2 * j.val
  change i.val < j.val at hij
  omega

private theorem raw_product_alternatives (κ a b c d : ℝ) (hk : κ ≠ 0)
    (hscaled : (a ^ 2 / |κ|) * (b ^ 2 / |κ|) *
      (c ^ 2 / |κ|) * (d ^ 2 / |κ|) = 1) :
    a * b * c * d = κ ^ 2 ∨ a * b * c * d = -(κ ^ 2) := by
  have habs : |κ| ≠ 0 := ne_of_gt (abs_pos.mpr hk)
  have hquot : (a * b * c * d) ^ 2 / |κ| ^ 4 = 1 := by
    calc
      _ = (a ^ 2 / |κ|) * (b ^ 2 / |κ|) *
          (c ^ 2 / |κ|) * (d ^ 2 / |κ|) := by
        field_simp [habs] <;> ring
      _ = 1 := hscaled
  have hcleared := (div_eq_iff (pow_ne_zero 4 habs)).mp hquot
  have hsq : (a * b * c * d) ^ 2 = (κ ^ 2) ^ 2 := by
    calc
      _ = 1 * |κ| ^ 4 := hcleared
      _ = (|κ| ^ 2) ^ 2 := by ring
      _ = (κ ^ 2) ^ 2 := by rw [sq_abs]
  have hfactor : (a * b * c * d - κ ^ 2) *
      (a * b * c * d + κ ^ 2) = 0 := by
    calc
      _ = (a * b * c * d) ^ 2 - (κ ^ 2) ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp hfactor with hdiff | hsum
  · exact Or.inl (sub_eq_zero.mp hdiff)
  · right
    linarith

/-- The ten-parameter boundary opens both gaps around raw index seven.
Each contrary equality would supply an antipodal replacement with forbidden
positive raw four-product. -/
theorem middle_boundary_gap (κ : ℝ) (t : Fin 19 → ℝ)
    (hk : κ ≠ 0) (hinj : Function.Injective t)
    (hmono : Monotone (fun i => t i ^ 2))
    (noProduct : ∀ a b c d : Fin 19,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      t a * t b * t c * t d ≠ κ ^ 2)
    (middle : (t 6 ^ 2 / |κ|) * (t 8 ^ 2 / |κ|) *
      (t 10 ^ 2 / |κ|) * (t 12 ^ 2 / |κ|) = 1) :
    t 6 ^ 2 < t 7 ^ 2 ∧ t 7 ^ 2 < t 8 ^ 2 := by
  have hnegative : t 6 * t 8 * t 10 * t 12 = -(κ ^ 2) := by
    rcases raw_product_alternatives κ (t 6) (t 8) (t 10) (t 12) hk middle with hp | hn
    · exact False.elim (noProduct 6 8 10 12 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hp)
    · exact hn
  constructor
  · by_contra hnot
    have heq : t 7 ^ 2 = t 6 ^ 2 :=
      le_antisymm (le_of_not_gt hnot) (hmono (by decide : (6 : Fin 19) ≤ 7))
    have hop := opposite_of_equal_squares t hinj 7 6 (by decide) heq
    have hpositive : t 7 * t 8 * t 10 * t 12 = κ ^ 2 := by
      calc
        _ = -(t 6 * t 8 * t 10 * t 12) := by rw [hop]; ring
        _ = κ ^ 2 := by rw [hnegative]; ring
    exact noProduct 7 8 10 12 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpositive
  · by_contra hnot
    have heq : t 7 ^ 2 = t 8 ^ 2 :=
      le_antisymm (hmono (by decide : (7 : Fin 19) ≤ 8)) (le_of_not_gt hnot)
    have hop := opposite_of_equal_squares t hinj 7 8 (by decide) heq
    have hpositive : t 6 * t 7 * t 10 * t 12 = κ ^ 2 := by
      calc
        _ = -(t 6 * t 8 * t 10 * t 12) := by rw [hop]; ring
        _ = κ ^ 2 := by rw [hnegative]; ring
    exact noProduct 6 7 10 12 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpositive

private theorem inserted_gap (i j : Fin 11) (hij : i < j) :
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨
      (insertedEleven i).val + 2 ≤ (insertedEleven j).val := by
  have all : ∀ i j : Fin 11, i < j →
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨
        (insertedEleven i).val + 2 ≤ (insertedEleven j).val := by decide
  exact all i j hij

/-- Nineteen injective nonzero signed parameters with weakly increasing
squares supply a seven-label direct or reciprocal family satisfying the
complete positive strict-order and four-product threshold specification. -/
theorem seven_selection (κ : ℝ) (t : Fin 19 → ℝ)
    (hk : κ ≠ 0) (hinj : Function.Injective t) (hnz : ∀ i, t i ≠ 0)
    (hmono : Monotone (fun i => t i ^ 2))
    (noProduct : ∀ a b c d : Fin 19,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      t a * t b * t c * t d ≠ κ ^ 2) :
    ∃ f : Fin 7 → Fin 19, Function.Injective f ∧
      (GoodSeven (fun i => t (f i) ^ 2 / |κ|) ∨
        GoodSeven (fun i => (t (f i) ^ 2 / |κ|)⁻¹)) := by
  let q : Fin 19 → ℝ := fun i => t i ^ 2 / |κ|
  let ρ : Fin 10 → ℝ := fun i => q (evenTen i)
  have qPos : ∀ i, 0 < q i :=
    fun i => div_pos (sq_pos_of_ne_zero (hnz i)) (abs_pos.mpr hk)
  have rhoPos : ∀ i, 0 < ρ i := fun i => qPos _
  have rhoInc : StrictMono ρ := even_normalized_strictMono κ t hk hinj hmono
  have topIndex : StrictMono _root_.W08ConicSelection.topTen := by decide
  have revIndex : StrictAnti _root_.W08ConicSelection.bottomTenRev := by decide
  have topInc : StrictMono (fun i => ρ (_root_.W08ConicSelection.topTen i)) := by
    intro i j hij
    exact rhoInc (topIndex hij)
  have revInc : StrictMono (fun i => (ρ (_root_.W08ConicSelection.bottomTenRev i))⁻¹) := by
    intro i j hij
    exact (inv_lt_inv₀ (rhoPos _) (rhoPos _)).mpr (rhoInc (revIndex hij))
  by_cases htop : FourAbove (fun i => ρ (_root_.W08ConicSelection.topTen i))
  · refine ⟨fun i => evenTen (_root_.W08ConicSelection.topTen i), ?_, Or.inl ?_⟩
    · intro i j heq
      apply topInc.injective
      exact congrArg q heq
    · exact ⟨fun i => rhoPos _, topInc, htop⟩
  · by_cases hrev : FourAbove (fun i => (ρ (_root_.W08ConicSelection.bottomTenRev i))⁻¹)
    · refine ⟨fun i => evenTen (_root_.W08ConicSelection.bottomTenRev i), ?_, Or.inr ?_⟩
      · intro i j heq
        apply revInc.injective
        exact congrArg (fun x => (q x)⁻¹) heq
      · exact ⟨fun i => inv_pos.mpr (rhoPos _), revInc, hrev⟩
    · have middle := _root_.W08ConicSelection.ten_middle_product ρ rhoPos rhoInc htop hrev
      change (t 6 ^ 2 / |κ|) * (t 8 ^ 2 / |κ|) *
        (t 10 ^ 2 / |κ|) * (t 12 ^ 2 / |κ|) = 1 at middle
      have gap := middle_boundary_gap κ t hk hinj hmono noProduct middle
      let σ : Fin 11 → ℝ := fun i => q (insertedEleven i)
      have sigmaPos : ∀ i, 0 < σ i := fun i => qPos _
      have sigmaInc : StrictMono σ := by
        intro i j hij
        rcases inserted_gap i j hij with hleft | hright | hgap
        · rcases hleft with ⟨rfl, rfl⟩
          exact div_lt_div_of_pos_right gap.1 (abs_pos.mpr hk)
        · rcases hright with ⟨rfl, rfl⟩
          exact div_lt_div_of_pos_right gap.2 (abs_pos.mpr hk)
        · exact div_lt_div_of_pos_right
            (square_lt_of_gap t hinj hmono (insertedEleven i) (insertedEleven j) hgap)
            (abs_pos.mpr hk)
      rcases _root_.W08ConicSelection.eleven_selection σ sigmaPos sigmaInc with h | h
      · refine ⟨fun i => insertedEleven (_root_.W08ConicSelection.topEleven i), ?_, Or.inl h⟩
        intro i j heq
        apply h.2.1.injective
        exact congrArg q heq
      · refine ⟨fun i => insertedEleven (_root_.W08ConicSelection.bottomElevenRev i), ?_, Or.inr h⟩
        intro i j heq
        apply h.2.1.injective
        exact congrArg (fun x => (q x)⁻¹) heq

end W08ConicNineteenSelection

namespace W08ConicNineteenSelectionGuards

theorem even_order_explicit (κ : ℝ) (t : Fin 19 → ℝ)
    (hk : κ ≠ 0) (hinj : Function.Injective t)
    (hmono : Monotone (fun i => t i ^ 2)) :
    ∀ i j : Fin 10, i < j →
      t ⟨2 * i.val, by have hi := i.isLt; omega⟩ ^ 2 / |κ| <
        t ⟨2 * j.val, by have hj := j.isLt; omega⟩ ^ 2 / |κ| := by
  intro i j hij
  exact _root_.W08ConicNineteenSelection.even_normalized_strictMono κ t hk hinj hmono hij

theorem middle_gap_explicit (κ : ℝ) (t : Fin 19 → ℝ)
    (hk : κ ≠ 0) (hinj : Function.Injective t)
    (hmono : Monotone (fun i => t i ^ 2))
    (noProduct : ∀ a b c d : Fin 19,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      t a * t b * t c * t d ≠ κ ^ 2)
    (middle : (t 6 ^ 2 / |κ|) * (t 8 ^ 2 / |κ|) *
      (t 10 ^ 2 / |κ|) * (t 12 ^ 2 / |κ|) = 1) :
    t 6 ^ 2 < t 7 ^ 2 ∧ t 7 ^ 2 < t 8 ^ 2 :=
  _root_.W08ConicNineteenSelection.middle_boundary_gap κ t hk hinj hmono noProduct middle

theorem seven_selection_explicit (κ : ℝ) (t : Fin 19 → ℝ)
    (hk : κ ≠ 0) (hinj : Function.Injective t) (hnz : ∀ i, t i ≠ 0)
    (hmono : Monotone (fun i => t i ^ 2))
    (noProduct : ∀ a b c d : Fin 19,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      t a * t b * t c * t d ≠ κ ^ 2) :
    ∃ f : Fin 7 → Fin 19, Function.Injective f ∧
      (let σ : Fin 7 → ℝ := fun i => t (f i) ^ 2 / |κ|
       ((∀ i, 0 < σ i) ∧ StrictMono σ ∧
         ∀ a b c d : Fin 7,
           a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
           1 < σ a * σ b * σ c * σ d) ∨
       ((∀ i, 0 < (σ i)⁻¹) ∧ StrictMono (fun i => (σ i)⁻¹) ∧
         ∀ a b c d : Fin 7,
           a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
           1 < (σ a)⁻¹ * (σ b)⁻¹ * (σ c)⁻¹ * (σ d)⁻¹)) := by
  simpa only [_root_.W08ConicSelection.GoodSeven, _root_.W08ConicSelection.FourAbove] using
    _root_.W08ConicNineteenSelection.seven_selection κ t hk hinj hnz hmono noProduct

end W08ConicNineteenSelectionGuards

#print axioms _root_.W08ConicNineteenSelection.even_normalized_strictMono
#print axioms _root_.W08ConicNineteenSelection.middle_boundary_gap
#print axioms _root_.W08ConicNineteenSelection.seven_selection
#print axioms _root_.W08ConicNineteenSelectionGuards.even_order_explicit
#print axioms _root_.W08ConicNineteenSelectionGuards.middle_gap_explicit
#print axioms _root_.W08ConicNineteenSelectionGuards.seven_selection_explicit
