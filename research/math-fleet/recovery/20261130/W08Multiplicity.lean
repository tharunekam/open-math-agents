import Mathlib

/-!
# Four-face color multiplicities under three-face closure

Complementary W08 research source. Revised after four failed hosted compiler
passes; the revised bytes have NOT passed compilation or a kernel check.
No catalogue theorem, geometric configuration, or unconditional Erdős 827
result is claimed.

The closure hypothesis is explicit: three distinct elements of the four-face
set with one color force every element of that set to have that color. The
two-two predicate means every color fiber has size two; it is not defined by
the ordered-pair count that the theorem is intended to compute.

Pinned dependency inspected: Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The source uses only Mathlib. It does not import or modify a worker reduction.
-/

open Finset
open scoped Classical

namespace W08Multiplicity

variable {α κ : Type*} [DecidableEq α] [DecidableEq κ]

def OrderedPairCount (F : Finset α) (color : α → κ) : ℕ :=
  ((F ×ˢ F).filter (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1)).card

def Bad (F : Finset α) (color : α → κ) : Prop :=
  ¬ Set.InjOn color (F : Set α)

def TwoTwo (F : Finset α) (color : α → κ) : Prop :=
  ∀ x ∈ F, (F.filter (fun y => color y = color x)).card = 2

def AllEqual (F : Finset α) (color : α → κ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, color x = color y

def ThreeClosed (F : Finset α) (color : α → κ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
    a ≠ b → a ≠ c → b ≠ c →
    color a = color b → color a = color c →
    ∀ d ∈ F, color a = color d

/- Apply card_filter once, outside the recursive classification simplifier.
After this conversion the finite computation uses filtered rows directly. -/
private theorem orderedPairCount_rows (F : Finset α) (color : α → κ) :
    OrderedPairCount F color =
      ∑ a ∈ F, (F.filter (fun b => b ≠ a ∧ color b = color a)).card := by
  unfold OrderedPairCount
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]

-- The third hosted pass exhausted the default 200000 heartbeats in this finite
-- theorem after the recursion cycles were removed. Keep the increased budget local.
set_option maxHeartbeats 1000000 in
/-- The only possible multiplicities are 1+1+1+1, 2+1+1, 2+2, and 4.
This is a universal equality-case proof, not a numerical sample. -/
theorem four_color_cases (F : Finset α) (color : α → κ)
    (hF : F.card = 4) (closed : ThreeClosed F color) :
    (OrderedPairCount F color = 0 ∧ ¬ Bad F color ∧
      ¬ TwoTwo F color ∧ ¬ AllEqual F color) ∨
    (OrderedPairCount F color = 2 ∧ Bad F color ∧
      ¬ TwoTwo F color ∧ ¬ AllEqual F color) ∨
    (OrderedPairCount F color = 4 ∧ Bad F color ∧
      TwoTwo F color ∧ ¬ AllEqual F color) ∨
    (OrderedPairCount F color = 12 ∧ Bad F color ∧
      ¬ TwoTwo F color ∧ AllEqual F color) := by
  classical
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ :=
    Finset.card_eq_four.mp hF
  have cabc : color a = color b → color a = color c → color a = color d := by
    intro h₁ h₂
    exact closed a (by simp) b (by simp) c (by simp) hab hac hbc h₁ h₂ d (by simp)
  have cabd : color a = color b → color a = color d → color a = color c := by
    intro h₁ h₂
    exact closed a (by simp) b (by simp) d (by simp) hab had hbd h₁ h₂ c (by simp)
  have cacd : color a = color c → color a = color d → color a = color b := by
    intro h₁ h₂
    exact closed a (by simp) c (by simp) d (by simp) hac had hcd h₁ h₂ b (by simp)
  have cbcd : color b = color c → color b = color d → color b = color a := by
    intro h₁ h₂
    exact closed b (by simp) c (by simp) d (by simp) hbc hbd hcd h₁ h₂ a (by simp)
  -- Do not let the universal closure premise become a conditional simp rule.
  clear closed
  by_cases eab : color a = color b <;>
    by_cases eac : color a = color c <;>
    by_cases ead : color a = color d <;>
    by_cases ebc : color b = color c <;>
    by_cases ebd : color b = color d <;>
    by_cases ecd : color c = color d
  all_goals
    first
    | exact False.elim (ead (cabc eab eac))
    | exact False.elim (eac (cabd eab ead))
    | exact False.elim (eab (cacd eac ead))
    | exact False.elim (eab (cbcd ebc ebd).symm)
    | skip
  all_goals
    -- The remaining context has only vertex/color equalities and disequalities.
    clear cabc cabd cacd cbcd
    -- Reject inconsistent equality cases before expanding any finite counts.
    simp_all only [eq_comm]
  all_goals
    simp_all [orderedPairCount_rows, Bad, TwoTwo, AllEqual, Set.InjOn,
      Finset.filter_insert, Finset.filter_singleton, eq_comm]
  all_goals
    -- Remaining positive structural predicates quantify over these four points.
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;> try simp_all [eq_comm]
  all_goals
    -- Only the all-equal case still quantifies over a second point.
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp_all [eq_comm]

/-- Exact local multiplicity identity with independent structural predicates. -/
theorem local_count_identity (F : Finset α) (color : α → κ)
    (hF : F.card = 4) (closed : ThreeClosed F color) :
    OrderedPairCount F color =
      2 * (if Bad F color then 1 else 0) +
      2 * (if TwoTwo F color then 1 else 0) +
      10 * (if AllEqual F color then 1 else 0) := by
  classical
  rcases four_color_cases F color hF closed with h | h | h | h <;>
    rcases h with ⟨hc, hb, h22, hall⟩ <;> simp_all

/-- Six ordered equal-color pairs occur exactly in the all-four case. -/
theorem six_le_iff_all_equal (F : Finset α) (color : α → κ)
    (hF : F.card = 4) (closed : ThreeClosed F color) :
    6 ≤ OrderedPairCount F color ↔ AllEqual F color := by
  classical
  rcases four_color_cases F color hF closed with h | h | h | h <;>
    rcases h with ⟨hc, hb, h22, hall⟩ <;> simp_all

theorem count_eq_four_iff_two_two (F : Finset α) (color : α → κ)
    (hF : F.card = 4) (closed : ThreeClosed F color) :
    OrderedPairCount F color = 4 ↔ TwoTwo F color := by
  classical
  rcases four_color_cases F color hF closed with h | h | h | h <;>
    rcases h with ⟨hc, hb, h22, hall⟩ <;> simp_all

theorem count_values (F : Finset α) (color : α → κ)
    (hF : F.card = 4) (closed : ThreeClosed F color) :
    OrderedPairCount F color = 0 ∨ OrderedPairCount F color = 2 ∨
      OrderedPairCount F color = 4 ∨ OrderedPairCount F color = 12 := by
  rcases four_color_cases F color hF closed with h | h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inr (Or.inr h.1))

/-- Sum the local identity over any indexed family of four-face sets.
For the geometric application the index set is `X.powersetCard 4`, and the
face set at `Q` is `Q.powersetCard 3`. Identification with the global pair
count still requires the unique-union fiber equality described in the notes. -/
theorem sum_local_count_identity {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (F : ι → Finset α) (color : α → κ)
    (hF : ∀ i ∈ I, (F i).card = 4)
    (closed : ∀ i ∈ I, ThreeClosed (F i) color) :
    (∑ i ∈ I, OrderedPairCount (F i) color) =
      2 * (I.filter (fun i => Bad (F i) color)).card +
      2 * (I.filter (fun i => TwoTwo (F i) color)).card +
      10 * (I.filter (fun i => AllEqual (F i) color)).card := by
  classical
  conv_rhs =>
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi => local_count_identity (F i) color (hF i hi) (closed i hi))

end W08Multiplicity

/-!
Explicit expanded target guards. These do not use `type_of%` of a source
theorem as their specification. Successful elaboration and allowed-axiom
reports for the revised source remain pending.
-/

namespace W08MultiplicityGuard

private theorem indicator_congr (P Q : Prop) [Decidable P] [Decidable Q]
    (h : P ↔ Q) :
    (if P then (1 : _root_.Nat) else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

theorem local_count_explicit {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (F : Finset α) (color : α → κ) (hF : F.card = 4)
    (closed : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
      a ≠ b → a ≠ c → b ≠ c → color a = color b → color a = color c →
      ∀ d ∈ F, color a = color d) :
    ((F ×ˢ F).filter (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1)).card =
      2 * (if ¬ Set.InjOn color (F : Set α) then 1 else 0) +
      2 * (if ∀ x ∈ F, (F.filter (fun y => color y = color x)).card = 2 then 1 else 0) +
      10 * (if ∀ x ∈ F, ∀ y ∈ F, color x = color y then 1 else 0) := by
  classical
  calc
    _ = _root_.W08Multiplicity.OrderedPairCount F color := by
      unfold _root_.W08Multiplicity.OrderedPairCount
      apply congrArg Finset.card
      ext x
      simp only [Finset.mem_filter]
    _ = _ := _root_.W08Multiplicity.local_count_identity F color hF closed
    _ = _ := by
      apply congrArg₂ _root_.Nat.add
      · apply congrArg₂ _root_.Nat.add
        · apply congrArg (fun n : _root_.Nat => 2 * n)
          apply indicator_congr
          rfl
        · apply congrArg (fun n : _root_.Nat => 2 * n)
          apply indicator_congr
          unfold _root_.W08Multiplicity.TwoTwo
          apply forall_congr'
          intro x
          apply forall_congr'
          intro hx
          apply iff_of_eq
          apply congrArg (fun n : _root_.Nat => n = 2)
          apply congrArg Finset.card
          ext y
          simp only [Finset.mem_filter]
      · apply congrArg (fun n : _root_.Nat => 10 * n)
        apply indicator_congr
        rfl

theorem threshold_explicit {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (F : Finset α) (color : α → κ) (hF : F.card = 4)
    (closed : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F,
      a ≠ b → a ≠ c → b ≠ c → color a = color b → color a = color c →
      ∀ d ∈ F, color a = color d) :
    (6 ≤ ((F ×ˢ F).filter (fun x => x.2 ≠ x.1 ∧ color x.2 = color x.1)).card) ↔
      (∀ x ∈ F, ∀ y ∈ F, color x = color y) :=
  _root_.W08Multiplicity.six_le_iff_all_equal F color hF closed

end W08MultiplicityGuard

#print axioms _root_.W08Multiplicity.four_color_cases
#print axioms _root_.W08Multiplicity.local_count_identity
#print axioms _root_.W08Multiplicity.six_le_iff_all_equal
#print axioms _root_.W08Multiplicity.count_eq_four_iff_two_two
#print axioms _root_.W08Multiplicity.count_values
#print axioms _root_.W08Multiplicity.sum_local_count_identity
#print axioms _root_.W08MultiplicityGuard.local_count_explicit
#print axioms _root_.W08MultiplicityGuard.threshold_explicit
