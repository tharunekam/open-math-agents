import Mathlib
import W08ConicOrder
import W08SevenOrder

/-!
# Seven positive parameters and five distinct scalar triangle values

UNCOMPILED until these exact bytes and all eight required reports pass the
hosted kernel check. This module composes the rational order identities with
the finite seven-label certificate. It asserts no geometric realization.

The same-fork source is SEVEN_ON_A_HYPERBOLA.md at project commit
4a70269a65ca7e854b93d099f917d0bc956a30c7, blob
cb0f83081cbb4777e828a545c96b1a740669f117. The certificate is credited through
W08SevenOrder, pinned JSON blob 11d0c09dd327603335807f32e00eafa9f565abf7.
The scalar order source and finite replay are independently imported.

Equal-coordinate steps use reflexivity. Every strict coordinate step changes
the largest remaining coordinate first, so its product threshold involves
four distinct labels. The final five-element subset is displayed explicitly,
with all ten scalar triple values listed in increasing-label order.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace W08ConicSeven

/-- The seven labels actually selected by a natural-number bit mask. -/
def Selected (n : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter (fun i => n.testBit i.val = true)

/-- A scalar value defined on every mask, with no chosen triple decoder. -/
def MaskValue (ρ : Fin 7 → ℝ) (n : ℕ) : ℝ :=
  (∏ i ∈ Selected n, ρ i) + 1 / (∏ i ∈ Selected n, ρ i) +
    ∑ i ∈ Selected n, (ρ i + 1 / ρ i)

/-- Ordinary finite computation identifies every mask with three distinct
labels. The statement quantifies over all labels before computation. -/
theorem selected_triple (a b c : Fin 7)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Selected (2 ^ a.val + 2 ^ b.val + 2 ^ c.val) = {a, b, c} := by
  have all : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      Selected (2 ^ a.val + 2 ^ b.val + 2 ^ c.val) = {a, b, c} := by decide
  exact all a b c hab hac hbc

/-- On a genuine triple, the bit-mask scalar is exactly the explicit Phi
expression. No positivity or ordering is needed for this equality. -/
theorem mask_value_eq_phi (ρ : Fin 7 → ℝ) (a b c : Fin 7)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    _root_.W08SevenOrder.Value (MaskValue ρ) a b c =
      _root_.W08ConicOrder.Phi (ρ a) (ρ b) (ρ c) := by
  unfold _root_.W08SevenOrder.Value MaskValue
  rw [selected_triple a b c hab hac hbc]
  simp [_root_.W08ConicOrder.Phi, hab, hac, hbc, add_assoc, mul_assoc]

private theorem phi_swap_last (U V W : ℝ) :
    _root_.W08ConicOrder.Phi U V W = _root_.W08ConicOrder.Phi U W V := by
  unfold _root_.W08ConicOrder.Phi
  rw [show U * V * W = U * W * V by ring]
  ring

private theorem phi_rotate (U V W : ℝ) :
    _root_.W08ConicOrder.Phi U V W = _root_.W08ConicOrder.Phi W U V := by
  unfold _root_.W08ConicOrder.Phi
  rw [show U * V * W = W * U * V by ring]
  ring

private theorem third_step (ρ : Fin 7 → ℝ)
    (hpos : ∀ a, 0 < ρ a) (hinc : StrictMono ρ)
    (hfour : ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 < ρ a * ρ b * ρ c * ρ d)
    (p q x y : Fin 7) (hpq : p ≠ q) (hpx : p ≠ x) (hpy : p ≠ y)
    (hqx : q ≠ x) (hqy : q ≠ y) (hxy : x ≤ y) :
    _root_.W08ConicOrder.Phi (ρ p) (ρ q) (ρ x) ≤
        _root_.W08ConicOrder.Phi (ρ p) (ρ q) (ρ y) ∧
      (x < y → _root_.W08ConicOrder.Phi (ρ p) (ρ q) (ρ x) <
        _root_.W08ConicOrder.Phi (ρ p) (ρ q) (ρ y)) := by
  by_cases heq : x = y
  · subst y
    exact ⟨le_rfl, fun h => False.elim ((lt_irrefl x) h)⟩
  · have hlt : x < y := by omega
    have hs := _root_.W08ConicOrder.variable_strict_mono
      (ρ p) (ρ q) (ρ x) (ρ y) (hpos p) (hpos q) (hpos x) (hpos y)
      (hfour p q x y hpq hpx hpy hqx hqy heq) (hinc hlt)
    exact ⟨le_of_lt hs, fun _ => hs⟩

/-- The scalar hypotheses imply the certificate's entire coordinate-order
premise, including triples sharing one or two labels. -/
theorem coordinate_order (ρ : Fin 7 → ℝ)
    (hpos : ∀ a, 0 < ρ a) (hinc : StrictMono ρ)
    (hfour : ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 < ρ a * ρ b * ρ c * ρ d) :
    _root_.W08SevenOrder.CoordinateOrder (MaskValue ρ) := by
  intro a b c d e f hab hbc hde hef had hbe hcf hstrict
  have hac : a < c := lt_trans hab hbc
  have hbf : b < f := lt_of_lt_of_le hbc hcf
  have haf : a < f := lt_trans hab hbf
  have hae : a < e := lt_of_lt_of_le hab hbe
  have hdf : d < f := lt_trans hde hef
  rw [mask_value_eq_phi ρ a b c hab.ne hac.ne hbc.ne,
    mask_value_eq_phi ρ d e f hde.ne hdf.ne hef.ne]
  have stepC := third_step ρ hpos hinc hfour a b c f
    hab.ne hac.ne haf.ne hbc.ne hbf.ne hcf
  have stepB := third_step ρ hpos hinc hfour a f b e
    haf.ne hab.ne hae.ne hbf.ne' hef.ne' hbe
  rw [phi_swap_last (ρ a) (ρ f) (ρ b),
    phi_swap_last (ρ a) (ρ f) (ρ e)] at stepB
  have stepA := third_step ρ hpos hinc hfour e f a d
    hef.ne hae.ne' hde.ne' haf.ne' hdf.ne' had
  rw [phi_rotate (ρ e) (ρ f) (ρ a),
    phi_rotate (ρ e) (ρ f) (ρ d)] at stepA
  rcases hstrict with ha | hb | hc
  · exact lt_of_le_of_lt (le_trans stepC.1 stepB.1) (stepA.2 ha)
  · exact lt_of_lt_of_le (lt_of_le_of_lt stepC.1 (stepB.2 hb)) stepA.1
  · exact lt_of_lt_of_le (stepC.2 hc) (le_trans stepB.1 stepA.1)

/-- The selected-equality crossing rule is derived from actual scalar
parameters. Its threshold uses exactly apex, i, j, and k. -/
theorem single_crossing (ρ : Fin 7 → ℝ)
    (hpos : ∀ a, 0 < ρ a) (hinc : StrictMono ρ)
    (hfour : ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 < ρ a * ρ b * ρ c * ρ d) :
    _root_.W08SevenOrder.SingleCrossing (MaskValue ρ) := by
  intro a b i j k l hij hjk hkl hai haj hak hal hbi hbj hbk hbl heq
  have hik : i < k := lt_trans hij hjk
  have hil : i < l := lt_trans hik hkl
  rw [mask_value_eq_phi ρ a i l hai hal hil.ne,
    mask_value_eq_phi ρ a j k haj hak hjk.ne] at heq
  have h := _root_.W08ConicOrder.single_crossing
    (ρ a) (ρ b) (ρ i) (ρ j) (ρ k) (ρ l)
    (hpos a) (hpos b) (hpos i) (hpos j) (hpos k) (hpos l)
    (hinc hij) (hinc hjk) (hinc hkl)
    (hfour a i j k hai haj hak hij.ne hik.ne hjk.ne) heq
  constructor
  · intro hba
    rw [mask_value_eq_phi ρ b j k hbj hbk hjk.ne,
      mask_value_eq_phi ρ b i l hbi hbl hil.ne]
    exact h.2.1 (hinc hba)
  · intro hab
    rw [mask_value_eq_phi ρ b i l hbi hbl hil.ne,
      mask_value_eq_phi ρ b j k hbj hbk hjk.ne]
    exact h.2.2 (hinc hab)

/-- Five ordered labels form an actual five-element subset, and its ten
explicit Phi values are pairwise distinct. The scalar premises alone suffice. -/
theorem exists_five_phi_nodup (ρ : Fin 7 → ℝ)
    (hpos : ∀ a, 0 < ρ a) (hinc : StrictMono ρ)
    (hfour : ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 < ρ a * ρ b * ρ c * ρ d) :
    ∃ a b c d e : Fin 7, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      ({a, b, c, d, e} : Finset (Fin 7)).card = 5 ∧
      [_root_.W08ConicOrder.Phi (ρ a) (ρ b) (ρ c),
       _root_.W08ConicOrder.Phi (ρ a) (ρ b) (ρ d),
       _root_.W08ConicOrder.Phi (ρ a) (ρ b) (ρ e),
       _root_.W08ConicOrder.Phi (ρ a) (ρ c) (ρ d),
       _root_.W08ConicOrder.Phi (ρ a) (ρ c) (ρ e),
       _root_.W08ConicOrder.Phi (ρ a) (ρ d) (ρ e),
       _root_.W08ConicOrder.Phi (ρ b) (ρ c) (ρ d),
       _root_.W08ConicOrder.Phi (ρ b) (ρ c) (ρ e),
       _root_.W08ConicOrder.Phi (ρ b) (ρ d) (ρ e),
       _root_.W08ConicOrder.Phi (ρ c) (ρ d) (ρ e)].Nodup := by
  obtain ⟨a, b, c, d, e, hab, hbc, hcd, hde, hn⟩ :=
    _root_.W08SevenOrder.exists_five_nodup (MaskValue ρ)
      (coordinate_order ρ hpos hinc hfour) (single_crossing ρ hpos hinc hfour)
  have hac := lt_trans hab hbc
  have hbd := lt_trans hbc hcd
  have hce := lt_trans hcd hde
  have had := lt_trans hac hcd
  have hbe := lt_trans hbd hde
  have hae := lt_trans had hde
  refine ⟨a, b, c, d, e, hab, hbc, hcd, hde, ?_, ?_⟩
  · simp [hab.ne, hac.ne, had.ne, hae.ne, hbc.ne, hbd.ne, hbe.ne,
      hcd.ne, hce.ne, hde.ne]
  · unfold _root_.W08SevenOrder.TenValues at hn
    simpa only [mask_value_eq_phi ρ a b c hab.ne hac.ne hbc.ne,
      mask_value_eq_phi ρ a b d hab.ne had.ne hbd.ne,
      mask_value_eq_phi ρ a b e hab.ne hae.ne hbe.ne,
      mask_value_eq_phi ρ a c d hac.ne had.ne hcd.ne,
      mask_value_eq_phi ρ a c e hac.ne hae.ne hce.ne,
      mask_value_eq_phi ρ a d e had.ne hae.ne hde.ne,
      mask_value_eq_phi ρ b c d hbc.ne hbd.ne hcd.ne,
      mask_value_eq_phi ρ b c e hbc.ne hbe.ne hce.ne,
      mask_value_eq_phi ρ b d e hbd.ne hbe.ne hde.ne,
      mask_value_eq_phi ρ c d e hcd.ne hce.ne hde.ne] using hn

end W08ConicSeven

namespace W08ConicSevenGuards

theorem coordinate_order_explicit (ρ : Fin 7 → ℝ)
    (hpos : ∀ a, 0 < ρ a) (hinc : ∀ a b, a < b → ρ a < ρ b)
    (hfour : ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 < ρ a * ρ b * ρ c * ρ d)
    (a b c d e f : Fin 7)
    (hab : a < b) (hbc : b < c) (hde : d < e) (hef : e < f)
    (had : a ≤ d) (hbe : b ≤ e) (hcf : c ≤ f)
    (hstrict : a < d ∨ b < e ∨ c < f) :
    ρ a * ρ b * ρ c + 1 / (ρ a * ρ b * ρ c) +
        ρ a + 1 / ρ a + ρ b + 1 / ρ b + ρ c + 1 / ρ c <
      ρ d * ρ e * ρ f + 1 / (ρ d * ρ e * ρ f) +
        ρ d + 1 / ρ d + ρ e + 1 / ρ e + ρ f + 1 / ρ f := by
  have h := _root_.W08ConicSeven.coordinate_order ρ hpos
    (fun {a b} hab => hinc a b hab) hfour a b c d e f
    hab hbc hde hef had hbe hcf hstrict
  rw [_root_.W08ConicSeven.mask_value_eq_phi ρ a b c hab.ne (lt_trans hab hbc).ne hbc.ne,
    _root_.W08ConicSeven.mask_value_eq_phi ρ d e f hde.ne (lt_trans hde hef).ne hef.ne] at h
  exact h

theorem single_crossing_explicit (ρ : Fin 7 → ℝ)
    (hpos : ∀ a, 0 < ρ a) (hinc : ∀ a b, a < b → ρ a < ρ b)
    (hfour : ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 < ρ a * ρ b * ρ c * ρ d)
    (a b i j k l : Fin 7)
    (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hai : a ≠ i) (haj : a ≠ j) (hak : a ≠ k) (hal : a ≠ l)
    (hbi : b ≠ i) (hbj : b ≠ j) (hbk : b ≠ k) (hbl : b ≠ l)
    (heq : ρ a * ρ i * ρ l + 1 / (ρ a * ρ i * ρ l) +
        ρ a + 1 / ρ a + ρ i + 1 / ρ i + ρ l + 1 / ρ l =
      ρ a * ρ j * ρ k + 1 / (ρ a * ρ j * ρ k) +
        ρ a + 1 / ρ a + ρ j + 1 / ρ j + ρ k + 1 / ρ k) :
    (b < a →
      ρ b * ρ j * ρ k + 1 / (ρ b * ρ j * ρ k) +
          ρ b + 1 / ρ b + ρ j + 1 / ρ j + ρ k + 1 / ρ k <
        ρ b * ρ i * ρ l + 1 / (ρ b * ρ i * ρ l) +
          ρ b + 1 / ρ b + ρ i + 1 / ρ i + ρ l + 1 / ρ l) ∧
    (a < b →
      ρ b * ρ i * ρ l + 1 / (ρ b * ρ i * ρ l) +
          ρ b + 1 / ρ b + ρ i + 1 / ρ i + ρ l + 1 / ρ l <
        ρ b * ρ j * ρ k + 1 / (ρ b * ρ j * ρ k) +
          ρ b + 1 / ρ b + ρ j + 1 / ρ j + ρ k + 1 / ρ k) := by
  have hil : i < l := lt_trans (lt_trans hij hjk) hkl
  have heq' : _root_.W08SevenOrder.Value (_root_.W08ConicSeven.MaskValue ρ) a i l =
      _root_.W08SevenOrder.Value (_root_.W08ConicSeven.MaskValue ρ) a j k := by
    rw [_root_.W08ConicSeven.mask_value_eq_phi ρ a i l hai hal hil.ne,
      _root_.W08ConicSeven.mask_value_eq_phi ρ a j k haj hak hjk.ne]
    exact heq
  have h := _root_.W08ConicSeven.single_crossing ρ hpos
    (fun {a b} hab => hinc a b hab) hfour a b i j k l hij hjk hkl
    hai haj hak hal hbi hbj hbk hbl heq'
  rw [_root_.W08ConicSeven.mask_value_eq_phi ρ b j k hbj hbk hjk.ne,
    _root_.W08ConicSeven.mask_value_eq_phi ρ b i l hbi hbl hil.ne] at h
  exact h

theorem exists_five_explicit (ρ : Fin 7 → ℝ)
    (hpos : ∀ a, 0 < ρ a) (hinc : ∀ a b, a < b → ρ a < ρ b)
    (hfour : ∀ a b c d : Fin 7,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 < ρ a * ρ b * ρ c * ρ d) :
    ∃ a b c d e : Fin 7, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      ({a, b, c, d, e} : Finset (Fin 7)).card = 5 ∧
      [ρ a * ρ b * ρ c + 1 / (ρ a * ρ b * ρ c) +
         ρ a + 1 / ρ a + ρ b + 1 / ρ b + ρ c + 1 / ρ c,
       ρ a * ρ b * ρ d + 1 / (ρ a * ρ b * ρ d) +
         ρ a + 1 / ρ a + ρ b + 1 / ρ b + ρ d + 1 / ρ d,
       ρ a * ρ b * ρ e + 1 / (ρ a * ρ b * ρ e) +
         ρ a + 1 / ρ a + ρ b + 1 / ρ b + ρ e + 1 / ρ e,
       ρ a * ρ c * ρ d + 1 / (ρ a * ρ c * ρ d) +
         ρ a + 1 / ρ a + ρ c + 1 / ρ c + ρ d + 1 / ρ d,
       ρ a * ρ c * ρ e + 1 / (ρ a * ρ c * ρ e) +
         ρ a + 1 / ρ a + ρ c + 1 / ρ c + ρ e + 1 / ρ e,
       ρ a * ρ d * ρ e + 1 / (ρ a * ρ d * ρ e) +
         ρ a + 1 / ρ a + ρ d + 1 / ρ d + ρ e + 1 / ρ e,
       ρ b * ρ c * ρ d + 1 / (ρ b * ρ c * ρ d) +
         ρ b + 1 / ρ b + ρ c + 1 / ρ c + ρ d + 1 / ρ d,
       ρ b * ρ c * ρ e + 1 / (ρ b * ρ c * ρ e) +
         ρ b + 1 / ρ b + ρ c + 1 / ρ c + ρ e + 1 / ρ e,
       ρ b * ρ d * ρ e + 1 / (ρ b * ρ d * ρ e) +
         ρ b + 1 / ρ b + ρ d + 1 / ρ d + ρ e + 1 / ρ e,
       ρ c * ρ d * ρ e + 1 / (ρ c * ρ d * ρ e) +
         ρ c + 1 / ρ c + ρ d + 1 / ρ d + ρ e + 1 / ρ e].Nodup := by
  exact _root_.W08ConicSeven.exists_five_phi_nodup ρ hpos
    (fun {a b} hab => hinc a b hab) hfour

end W08ConicSevenGuards

#print axioms _root_.W08ConicSeven.selected_triple
#print axioms _root_.W08ConicSeven.mask_value_eq_phi
#print axioms _root_.W08ConicSeven.coordinate_order
#print axioms _root_.W08ConicSeven.single_crossing
#print axioms _root_.W08ConicSeven.exists_five_phi_nodup
#print axioms _root_.W08ConicSevenGuards.coordinate_order_explicit
#print axioms _root_.W08ConicSevenGuards.single_crossing_explicit
#print axioms _root_.W08ConicSevenGuards.exists_five_explicit
