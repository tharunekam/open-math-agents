import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2
import Mathlib

namespace OMA.W315Gap112CasesH4R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2.H4 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 h108 h112 gap noRed noBlue
  by_cases b80 : r (Fin.ofNat 217 80) = true
  · exact useH1 r p74 p77 b80 h108 h112 gap noRed noBlue
  · by_cases b83 : r (Fin.ofNat 217 83) = true
    · exact useH2 r p74 p77 (Bool.eq_false_iff.mpr b80) b83 h108 h112 gap noRed noBlue
    · by_cases b86 : r (Fin.ofNat 217 86) = true
      · exact useH3 r p74 p77 (Bool.eq_false_iff.mpr b80) (Bool.eq_false_iff.mpr b83) b86 h108 h112 gap noRed noBlue
      · exact useH4 r p74 p77 (Bool.eq_false_iff.mpr b80) (Bool.eq_false_iff.mpr b83) (Bool.eq_false_iff.mpr b86) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1

namespace OMA.W315Gap112CasesH4R1H1R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = true →
    r (Fin.ofNat 217 79) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = true →
    r (Fin.ofNat 217 79) = false →
    r (Fin.ofNat 217 84) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = true →
    r (Fin.ofNat 217 79) = false →
    r (Fin.ofNat 217 84) = false →
    r (Fin.ofNat 217 89) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = true →
    r (Fin.ofNat 217 79) = false →
    r (Fin.ofNat 217 84) = false →
    r (Fin.ofNat 217 89) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.W315Gap112CasesH4R1.H1 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 h108 h112 gap noRed noBlue
  by_cases b79 : r (Fin.ofNat 217 79) = true
  · exact useH1 r p74 p77 p80 b79 h108 h112 gap noRed noBlue
  · by_cases b84 : r (Fin.ofNat 217 84) = true
    · exact useH2 r p74 p77 p80 (Bool.eq_false_iff.mpr b79) b84 h108 h112 gap noRed noBlue
    · by_cases b89 : r (Fin.ofNat 217 89) = true
      · exact useH3 r p74 p77 p80 (Bool.eq_false_iff.mpr b79) (Bool.eq_false_iff.mpr b84) b89 h108 h112 gap noRed noBlue
      · exact useH4 r p74 p77 p80 (Bool.eq_false_iff.mpr b79) (Bool.eq_false_iff.mpr b84) (Bool.eq_false_iff.mpr b89) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H1R1

namespace OMA.W315Gap112CasesH4R1H2R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → OMA.W315Gap112CasesH4R1.H2 := by
  intro useH1 useH2 useH3 r p74 p77 p80 p83 h108 h112 gap noRed noBlue
  by_cases b32 : r (Fin.ofNat 217 32) = true
  · exact useH1 r p74 p77 p80 p83 b32 h108 h112 gap noRed noBlue
  · by_cases b38 : r (Fin.ofNat 217 38) = true
    · exact useH2 r p74 p77 p80 p83 (Bool.eq_false_iff.mpr b32) b38 h108 h112 gap noRed noBlue
    · exact useH3 r p74 p77 p80 p83 (Bool.eq_false_iff.mpr b32) (Bool.eq_false_iff.mpr b38) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H2R1

namespace OMA.W315Gap112CasesH4R1H3R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = true →
    r (Fin.ofNat 217 85) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = true →
    r (Fin.ofNat 217 85) = false →
    r (Fin.ofNat 217 87) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = true →
    r (Fin.ofNat 217 85) = false →
    r (Fin.ofNat 217 87) = false →
    r (Fin.ofNat 217 89) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = true →
    r (Fin.ofNat 217 85) = false →
    r (Fin.ofNat 217 87) = false →
    r (Fin.ofNat 217 89) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.W315Gap112CasesH4R1.H3 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 p83 p86 h108 h112 gap noRed noBlue
  by_cases b85 : r (Fin.ofNat 217 85) = true
  · exact useH1 r p74 p77 p80 p83 p86 b85 h108 h112 gap noRed noBlue
  · by_cases b87 : r (Fin.ofNat 217 87) = true
    · exact useH2 r p74 p77 p80 p83 p86 (Bool.eq_false_iff.mpr b85) b87 h108 h112 gap noRed noBlue
    · by_cases b89 : r (Fin.ofNat 217 89) = true
      · exact useH3 r p74 p77 p80 p83 p86 (Bool.eq_false_iff.mpr b85) (Bool.eq_false_iff.mpr b87) b89 h108 h112 gap noRed noBlue
      · exact useH4 r p74 p77 p80 p83 p86 (Bool.eq_false_iff.mpr b85) (Bool.eq_false_iff.mpr b87) (Bool.eq_false_iff.mpr b89) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H3R1

namespace OMA.W315Gap112CasesH4R1H4R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 92) = true →
    r (Fin.ofNat 217 73) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 92) = true →
    r (Fin.ofNat 217 73) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 92) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.W315Gap112CasesH4R1.H4 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 p83 p86 h108 h112 gap noRed noBlue
  by_cases b89 : r (Fin.ofNat 217 89) = true
  · exact useH1 r p74 p77 p80 p83 p86 b89 h108 h112 gap noRed noBlue
  · by_cases b92 : r (Fin.ofNat 217 92) = true
    · by_cases b73 : r (Fin.ofNat 217 73) = true
      · exact useH2 r p74 p77 p80 p83 p86 (Bool.eq_false_iff.mpr b89) b92 b73 h108 h112 gap noRed noBlue
      · exact useH3 r p74 p77 p80 p83 p86 (Bool.eq_false_iff.mpr b89) b92 (Bool.eq_false_iff.mpr b73) h108 h112 gap noRed noBlue
    · exact useH4 r p74 p77 p80 p83 p86 (Bool.eq_false_iff.mpr b89) (Bool.eq_false_iff.mpr b92) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H4R1

namespace OMA.W315Gap112CasesH4R1H1R1H4R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = true →
    r (Fin.ofNat 217 79) = false →
    r (Fin.ofNat 217 84) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 99) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = true →
    r (Fin.ofNat 217 79) = false →
    r (Fin.ofNat 217 84) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 99) = false →
    r (Fin.ofNat 217 114) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = true →
    r (Fin.ofNat 217 79) = false →
    r (Fin.ofNat 217 84) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 99) = false →
    r (Fin.ofNat 217 114) = false →
    r (Fin.ofNat 217 119) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = true →
    r (Fin.ofNat 217 79) = false →
    r (Fin.ofNat 217 84) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 99) = false →
    r (Fin.ofNat 217 114) = false →
    r (Fin.ofNat 217 119) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.W315Gap112CasesH4R1H1R1.H4 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 p79 p84 p89 h108 h112 gap noRed noBlue
  by_cases b99 : r (Fin.ofNat 217 99) = true
  · exact useH1 r p74 p77 p80 p79 p84 p89 b99 h108 h112 gap noRed noBlue
  · by_cases b114 : r (Fin.ofNat 217 114) = true
    · exact useH2 r p74 p77 p80 p79 p84 p89 (Bool.eq_false_iff.mpr b99) b114 h108 h112 gap noRed noBlue
    · by_cases b119 : r (Fin.ofNat 217 119) = true
      · exact useH3 r p74 p77 p80 p79 p84 p89 (Bool.eq_false_iff.mpr b99) (Bool.eq_false_iff.mpr b114) b119 h108 h112 gap noRed noBlue
      · exact useH4 r p74 p77 p80 p79 p84 p89 (Bool.eq_false_iff.mpr b99) (Bool.eq_false_iff.mpr b114) (Bool.eq_false_iff.mpr b119) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H1R1H4R1

namespace OMA.W315Gap112CasesH4R1H2R1H3R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = true →
    r (Fin.ofNat 217 39) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = true →
    r (Fin.ofNat 217 39) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.W315Gap112CasesH4R1H2R1.H3 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 p83 p32 p38 h108 h112 gap noRed noBlue
  by_cases b44 : r (Fin.ofNat 217 44) = true
  · exact useH1 r p74 p77 p80 p83 p32 p38 b44 h108 h112 gap noRed noBlue
  · by_cases b50 : r (Fin.ofNat 217 50) = true
    · by_cases b39 : r (Fin.ofNat 217 39) = true
      · exact useH2 r p74 p77 p80 p83 p32 p38 (Bool.eq_false_iff.mpr b44) b50 b39 h108 h112 gap noRed noBlue
      · exact useH3 r p74 p77 p80 p83 p32 p38 (Bool.eq_false_iff.mpr b44) b50 (Bool.eq_false_iff.mpr b39) h108 h112 gap noRed noBlue
    · exact useH4 r p74 p77 p80 p83 p32 p38 (Bool.eq_false_iff.mpr b44) (Bool.eq_false_iff.mpr b50) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H2R1H3R1

namespace OMA.W315Gap112CasesH4R1H4R1H1R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = true →
    r (Fin.ofNat 217 32) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.W315Gap112CasesH4R1H4R1.H1 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 p83 p86 p89 h108 h112 gap noRed noBlue
  by_cases b32 : r (Fin.ofNat 217 32) = true
  · exact useH1 r p74 p77 p80 p83 p86 p89 b32 h108 h112 gap noRed noBlue
  · by_cases b38 : r (Fin.ofNat 217 38) = true
    · exact useH2 r p74 p77 p80 p83 p86 p89 (Bool.eq_false_iff.mpr b32) b38 h108 h112 gap noRed noBlue
    · by_cases b44 : r (Fin.ofNat 217 44) = true
      · exact useH3 r p74 p77 p80 p83 p86 p89 (Bool.eq_false_iff.mpr b32) (Bool.eq_false_iff.mpr b38) b44 h108 h112 gap noRed noBlue
      · exact useH4 r p74 p77 p80 p83 p86 p89 (Bool.eq_false_iff.mpr b32) (Bool.eq_false_iff.mpr b38) (Bool.eq_false_iff.mpr b44) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H4R1H1R1

namespace OMA.W315Gap112CasesH4R1H4R1H4R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 92) = false →
    r (Fin.ofNat 217 95) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 92) = false →
    r (Fin.ofNat 217 95) = false →
    r (Fin.ofNat 217 98) = true →
    r (Fin.ofNat 217 53) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 92) = false →
    r (Fin.ofNat 217 95) = false →
    r (Fin.ofNat 217 98) = true →
    r (Fin.ofNat 217 53) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = false →
    r (Fin.ofNat 217 92) = false →
    r (Fin.ofNat 217 95) = false →
    r (Fin.ofNat 217 98) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.W315Gap112CasesH4R1H4R1.H4 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 p83 p86 p89 p92 h108 h112 gap noRed noBlue
  by_cases b95 : r (Fin.ofNat 217 95) = true
  · exact useH1 r p74 p77 p80 p83 p86 p89 p92 b95 h108 h112 gap noRed noBlue
  · by_cases b98 : r (Fin.ofNat 217 98) = true
    · by_cases b53 : r (Fin.ofNat 217 53) = true
      · exact useH2 r p74 p77 p80 p83 p86 p89 p92 (Bool.eq_false_iff.mpr b95) b98 b53 h108 h112 gap noRed noBlue
      · exact useH3 r p74 p77 p80 p83 p86 p89 p92 (Bool.eq_false_iff.mpr b95) b98 (Bool.eq_false_iff.mpr b53) h108 h112 gap noRed noBlue
    · exact useH4 r p74 p77 p80 p83 p86 p89 p92 (Bool.eq_false_iff.mpr b95) (Bool.eq_false_iff.mpr b98) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H4R1H4R1

namespace OMA.W315Gap112CasesH4R1H2R1H3R1H4R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = true →
    r (Fin.ofNat 217 26) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = true →
    r (Fin.ofNat 217 26) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → OMA.W315Gap112CasesH4R1H2R1H3R1.H4 := by
  intro useH1 useH2 useH3 r p74 p77 p80 p83 p32 p38 p44 p50 h108 h112 gap noRed noBlue
  by_cases b56 : r (Fin.ofNat 217 56) = true
  · by_cases b26 : r (Fin.ofNat 217 26) = true
    · exact useH1 r p74 p77 p80 p83 p32 p38 p44 p50 b56 b26 h108 h112 gap noRed noBlue
    · exact useH2 r p74 p77 p80 p83 p32 p38 p44 p50 b56 (Bool.eq_false_iff.mpr b26) h108 h112 gap noRed noBlue
  · exact useH3 r p74 p77 p80 p83 p32 p38 p44 p50 (Bool.eq_false_iff.mpr b56) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H2R1H3R1H4R1

namespace OMA.W315Gap112CasesH4R1H4R1H1R1H4R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = false →
    r (Fin.ofNat 217 86) = false →
    r (Fin.ofNat 217 89) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.W315Gap112CasesH4R1H4R1H1R1.H4 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 p83 p86 p89 p32 p38 p44 h108 h112 gap noRed noBlue
  by_cases b50 : r (Fin.ofNat 217 50) = true
  · exact useH1 r p74 p77 p80 p83 p86 p89 p32 p38 p44 b50 h108 h112 gap noRed noBlue
  · by_cases b56 : r (Fin.ofNat 217 56) = true
    · exact useH2 r p74 p77 p80 p83 p86 p89 p32 p38 p44 (Bool.eq_false_iff.mpr b50) b56 h108 h112 gap noRed noBlue
    · by_cases b62 : r (Fin.ofNat 217 62) = true
      · exact useH3 r p74 p77 p80 p83 p86 p89 p32 p38 p44 (Bool.eq_false_iff.mpr b50) (Bool.eq_false_iff.mpr b56) b62 h108 h112 gap noRed noBlue
      · exact useH4 r p74 p77 p80 p83 p86 p89 p32 p38 p44 (Bool.eq_false_iff.mpr b50) (Bool.eq_false_iff.mpr b56) (Bool.eq_false_iff.mpr b62) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H4R1H1R1H4R1

namespace OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r (Fin.ofNat 217 30) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r (Fin.ofNat 217 30) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = false →
    r (Fin.ofNat 217 68) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = false →
    r (Fin.ofNat 217 68) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.W315Gap112CasesH4R1H2R1H3R1H4R1.H3 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 p83 p32 p38 p44 p50 p56 h108 h112 gap noRed noBlue
  by_cases b62 : r (Fin.ofNat 217 62) = true
  · by_cases b30 : r (Fin.ofNat 217 30) = true
    · exact useH1 r p74 p77 p80 p83 p32 p38 p44 p50 p56 b62 b30 h108 h112 gap noRed noBlue
    · exact useH2 r p74 p77 p80 p83 p32 p38 p44 p50 p56 b62 (Bool.eq_false_iff.mpr b30) h108 h112 gap noRed noBlue
  · by_cases b68 : r (Fin.ofNat 217 68) = true
    · exact useH3 r p74 p77 p80 p83 p32 p38 p44 p50 p56 (Bool.eq_false_iff.mpr b62) b68 h108 h112 gap noRed noBlue
    · exact useH4 r p74 p77 p80 p83 p32 p38 p44 p50 p56 (Bool.eq_false_iff.mpr b62) (Bool.eq_false_iff.mpr b68) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1

namespace OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1H2R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r (Fin.ofNat 217 30) = false →
    r (Fin.ofNat 217 34) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r (Fin.ofNat 217 30) = false →
    r (Fin.ofNat 217 34) = false →
    r (Fin.ofNat 217 36) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r (Fin.ofNat 217 30) = false →
    r (Fin.ofNat 217 34) = false →
    r (Fin.ofNat 217 36) = false →
    r (Fin.ofNat 217 40) = true →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool,
    r (Fin.ofNat 217 74) = false →
    r (Fin.ofNat 217 77) = false →
    r (Fin.ofNat 217 80) = false →
    r (Fin.ofNat 217 83) = true →
    r (Fin.ofNat 217 32) = false →
    r (Fin.ofNat 217 38) = false →
    r (Fin.ofNat 217 44) = false →
    r (Fin.ofNat 217 50) = false →
    r (Fin.ofNat 217 56) = false →
    r (Fin.ofNat 217 62) = true →
    r (Fin.ofNat 217 30) = false →
    r (Fin.ofNat 217 34) = false →
    r (Fin.ofNat 217 36) = false →
    r (Fin.ofNat 217 40) = false →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1.H2 := by
  intro useH1 useH2 useH3 useH4 r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 h108 h112 gap noRed noBlue
  by_cases b34 : r (Fin.ofNat 217 34) = true
  · exact useH1 r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 b34 h108 h112 gap noRed noBlue
  · by_cases b36 : r (Fin.ofNat 217 36) = true
    · exact useH2 r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 (Bool.eq_false_iff.mpr b34) b36 h108 h112 gap noRed noBlue
    · by_cases b40 : r (Fin.ofNat 217 40) = true
      · exact useH3 r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 (Bool.eq_false_iff.mpr b34) (Bool.eq_false_iff.mpr b36) b40 h108 h112 gap noRed noBlue
      · exact useH4 r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 (Bool.eq_false_iff.mpr b34) (Bool.eq_false_iff.mpr b36) (Bool.eq_false_iff.mpr b40) h108 h112 gap noRed noBlue

end OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1H2R1

/-! The bitmask invariants and arithmetic-progression recognition are adapted
from the merged W(3,15) midpoint checker (blob d19132d916ee88e240cc7943725ae4491ee4f6f7).
The finite search below selects a shortest uncovered fifteen-term progression.
The endpoint transfer follows the registered reduction for the gap (108,120).
-/
namespace OMA.W315Gap112Case4Certificate
private def board : Nat := 218
private def stride : Nat := 4

private def point (p : Nat) : Nat := 1 <<< (stride * p)

private structure State where
  candidates : Nat
  marked : Nat
  reflected : Nat
  doubled : Nat
  evenHalf : Nat
  oddHalf : Nat
  deriving DecidableEq

private def erase (s : State) (p : Nat) : State :=
  {s with candidates := s.candidates ^^^ (s.candidates &&& point p)}

private def avoid (s : State) (p : Nat) : Nat :=
  ((s.reflected <<< (2*stride*p)) >>> (stride*(board-1))) |||
    (s.doubled >>> (stride*p)) |||
    ((if p%2=0 then s.evenHalf else s.oddHalf) <<< (stride*((p+1)/2)))

private def rails : Nat := 0x111111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011111111111111111111111111111111111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111111111111111111111111111111111111111111111111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011111111111111111111111111111111111111111111111111111111111111111111111111111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110000000000000000000000000000000000000000000000000000000000000000000000000000000000001111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000000000000000000000000000000000000000000000011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111100000000000000000000000000000000000000000000000000000000111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110000000000000000000000000000000000000000001111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111000000000000000000000000000011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111100000000000000

private def kernel : Nat := 0x10000000000000010000000000000010000000000000010000000000000010000000000000010000000000000010000000000000010000000000000010000000000000010000000000000010000000000000010000000000000010000000000000010000000000000010000000000000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000000000000000000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000000000000000000000000000000000000000010000000000010000000000010000000000010000000000010000000000010000000000010000000000010000000000010000000000010000000000010000000000010000000000010000000000010000000000010000000000000000000000000000000000000000000000000000000000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000000000000000000000000000000000000000000000000000000000000000000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000010000010000010000010000010000010000010000010000010000010000010000010000010000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000010000100001000010000100001000010000100001000010000100001000010000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100010001000100010001000100010001000100010001000100010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010010010010010010010010010010010010010010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010101010101010101010101010100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111111111111111

private def choose (s : State) (p : Nat) : State :=
  let q := point p
  let unavailable := avoid s p
  ⟨(s.candidates ^^^ (s.candidates &&& unavailable)) ||| q,
   s.marked ||| ((kernel <<< (stride*p)) &&& rails),
   s.reflected ||| point (board-1-p),
   s.doubled ||| point (2*p),
   if p%2=0 then s.evenHalf ||| point (p/2) else s.evenHalf,
   if p%2=1 then s.oddHalf ||| point (p/2) else s.oddHalf⟩

private def pointDecode : Nat := 0xa6000005877238000081000000c30000689d745300c719007f0004520064a7622700000000000000000b13a400000000b00000654900007e00005500003400bb000000a84000d75b56002f00600006005d00c26300330000004b59457b008817ad43002808001100000000004f0073000000c100c0d000003500d30f004c39c90000d100b3859600000000007d5a00000000000091000000bc000023834600002a00000000000000005f7a4e007c82006a9a360000000092000200156b0000b5009c000000004200000000999b890000218ad4001d00b800a93c000037180000d60010009500000041b7000000aec4cecb00000c3e7600bd0051a3000044000e00224d1498000000d80000d90000002c8f8b3aa56726af005cac00000029690020d5ca008e1fc52457a0000093099e71c60000003200cf840000000000007500251e00007800cc4730006e000312542e5800d200007900000000a2000000006da1b900b1000000006100ba001600c8000000b40000cd0d2b0070002d6c001a1b00aa860000483f0007bfb2900000001c943d97668d3177000000008c000080000a00004a000000005e01003bb65000ab9f000000006fbe000000

private def rowDecode : Nat := 0x5a90000000007716d40000000004e200000000000000000000000000000000000000000029c00000000000000070400000000030b0000000000006560000000000002765b90000075d5000000000000000000000000000000000464000000000000000000b520003c7000000000000000000000000000000000000ad1000a020000000000000005590000000000000000000000000006b100000011e0001d50000000007810000001f20009210000008c30000000000003110000006e400000000000000000000000001e0000000000000000a800021d00000024400000000000000000000000000025900000005c0000009140000a100000000000000000000000017b0000001eb0006d12a5000c110000000000000000002fa0004f200000013c0005840000000de000000000000000000000000074000000000000a52000000721000aa1000000052000000000318000000000000000000000000000000067000000000000a5100000000072200068404d0006f10000000000000000007d300000000000015d0004280000000007e10000000000000000000000004f300000076615b0299c31080000000000000006c70000000000000003f725c5190000006870000000004ba0009a30000000760000003bb0000000000000000000000000000006380000000000000000000000000000020000004b71260000000009920000000000000000590000000004b80000000000002e27020000000000000002bc0000000000000000f44920009220000003a63495360000006f70000000000005e10000000000008f50000005630000000000000004b30000008340000004660000000000000000000005490003010000000000000000000570007d10f80000000000492ac0000000000004e50000000000000000000004f500006a00015e0000000004950003040007b40002c82c90007b10000000000000000000006571c900000000060487400000000000000000000000000000000005b0000000000000004838f30000000000003e80000008460000000432c55750000000000000000000000003d13b800026700000000000000000000071400000000000000000007b0000000000000000000000000000000000000000001623720000000000000000000000000000000000000006220001570000000000000005050000000000007f30001562150000000000000000007030002a800031ba6300000000088300000000000000000000007a6420350000000000000000000000000000005960000000000001c100000000000000033784500019200000000000000006e0000000000000000000000000000ba0220000000000000001c80000003230000000830000001780000000000000000000006660004a60000000000000000000000000009c40000009e30005b10d70000000000000000000000000000b44a58060000004650000000000000000001240006820000000000000000000000006e60000000003050000000000000003141d40000000000000000002910000000005660000000000001f60002860000009910002d300000023399438301a0007c400000000000000000000024a0000007f21c66110000750000006f50006c50000dc0000000000005225b50000000002d80002a20170000000000000000000000004e1000593ca12d90000005e500000000000064600000000010e00000000000000000000000000000014b24c3ab0000000003390000007c1000000000000033000000000000000000586000000000000000672000000373601000000000329000000000000000000ae20000000005110000000b60000001290000000000000000000000000000000000000000000002510000000000000000000000000000000000000000000000000000000000000000003a400000000013a00000000000000000000000000000000012800065300000013e4450000000005d7af2a0100000000000000000087500000000000000000000000033b0006670000000000000000000000000000000000000001310001d900000000000000009e0000000000000000000000000000000000004740000002b4000000000000000000521c310000000006b40002477d2000000000a9202c0000000000000000000000000005780002320000000000000009010003170966147770000000004b400036100000000009d0000c60000008840000000007640002f80000000006d25b68420003fb00000018a8c50000000001da0000000000000000000003910000000000000000000000000000000000000000001391c3000000177000b620000000000000040000000940000000000000000002780000008810000416345471910000000002bb0000005d30003d70004c1000000000000581000000000164000000279000000b01000000000ba100096100000000000000000046900000000000000000000000061619500000047a4520000000000007c65890000000000000000000000000000000000000000000000000003650000005a73f3000000a837610000000000009f26a1000000000000c0100000000000014d0000000660009826f20000004560000002f41b900083600006b3621470000000000000000000000000002f500000000000000000000000031900000000000000000000000000001c0000006c2000000000181571951606000597bf10000000000000000000000000000000000000000000000000000008b20000000000000000000000000003410000000000000000d90000000000000000000000000000000000000000007d51fd493000000ae1000000000000000000000000000261000000903000000000000000000000000000000000000000411000000000204a120000000000000000000000000000000000000008410000000000000003f10000000000004d70000000000000000000000000000000000714890003b90000000000000000000000000000006830000000000000000000007830003f80000000002260006181f522c0000000000000000000000000000000000000005b260700026a0006250000000001cb0000b70005690000000000000000000000008430000000008563640000000005d61790000000000002820000000000000000000000000000000000000000000000000000000000000004310000000000000000000000008c200000000000000005300000000000000000000000009200000002d0009740002d500000000000000000000020300000000000000019c0005850000000002a70002c200000000000000000000037800000000000000000000000000000010d0000000000000000000006c60000009250000003c40000000000000000000000000000005b40001d71430000000000000000000000000000000002349046c10000000000000000000009930000000004820008240000000000000003d800000000000014600000000000000000000000000000000000000000000013b00000000000000000012e0000000000000000003510000000000000310000000000003550000000000005610000000000000000003e10000001e55f70000000000000000000000003b40000003c80000000000000000000000870000000000000000000000000003950000008620000000004980000000000001b77062770002f60000000000000000002dc000c710000000000000000000007910000000000970000000e9ab200014a3970000000000000006786860000000000000000000000000003db00035800000000039a0000000001730000000000000002010000005a820200000003700000017500000000000000000000000000000000017d0000000000000005170000000000000000000009310000000000000000000000000000000001020000000000007260000000000000000000004a1000000000724000ba20000000000000000000000000a90000000000000000cb0008d30000001270002d674500081100000000000000007c0000000000000000000000000000000000000000000000000e20004140000003a5000346000000000000000000000000000000000000794000000000000000000000000000000000000000b1200000000000000000000000013800000000000000032100015500087200000000000000000000000008b00000000000000000000000000000011a0006630000000002ca76500000000b0000000000007e500000000000005f0000000006f400000000000000000020d04c0000000640000000000000000000000004a80000004a32f100014e000000000000000000000000a530000000000000005a14550000000000006b5000000000000000000000000000643000000000000237568000754000000000000000af10007b60009e2972000000000000000000000000000a140000002160000000000000000000002970009151c70000000000003455e7000000000000668000000000000716000000000404000b02000000000000000000000744000287000000000000000a119638e200000300002e00000010b00000000000023900000000044900000000000000035a0003060da415000000078000000433000000000000000000000000000000000377044000000000000000000000a210000000000008120000000000008a30001721090000009730893e400000028b0000000000000000003820000000008f20000000000000002710004360000000000000000000b80000000000002930000009c100088500000000000049700001300000000000000000000000000000000000000000022d0004c60482ec00000091300004a00000000000000000000003e000000000000000000000000000000000000000000000000000000c810008920001e1000000000000000000b3125400044821b00000000000000000000000000000000000000011b000000000000000000000000000000434000001000000000000000000000398000a7200000000000000000024b000000ac30000004d400000000000000000010c0001d20d400000000000000000000000000000034b0000000000000000000002280000000000000000000000000000000000000000002490002ea0000420000000000006770000000000006e70000000000007a100047300000000000000029863200005e0000000007f60001c41e6000000000000000000000ad200000000000000000000000000000076700017a0001670005c32694590000000000003520000000000000000000000008310000000000000a73540004210000000000006b60002248140000000000000000000000000003480000000000000000bb06c0000000000000002ba0000000000002270000000000000000000000000f90000000000000000000000000000001c2000000000000ac20000002140000000003ba1015153ca27592436a000000000000000a223fa000000a815e400011100000000000000015a0000000000002a60000000000005250000b13165140003a70000000000000000004f70000003da5060000ea0000000000000000000000000000000000002854c5000425bc220c0000000000000009b214100000080393400000000000000000000000000000000000049400000037a0000000004c97850000000000000000001e90000001660000000000880001a80000000000000000000000000002250000000000001ad00068800063100000000000000055500000000000000003f0006960000000006a30000000008d400000000000044300000000000000000000000000048132500000000018b00000000000000000000000000000031a000000a3263700000000000000000026b0000000000ae00000000040a0000000000000000000000000000000000001ba0000000000001fb0004e90e50000003f985100000000000000071300000000000028c000000000000000000000000000000000a910006e10000195090000000000005265530000e80002b85f40002b500000000000000000000000000000000000000000000000a0000005830000000000000000000000009f132b121000c210003070003eb3811b30002ab15400046a000a730008260000000000000007c500040100000000077300000000000000000096418c3680000000000000000000000000000001a70003870000000000000000000000000000000000000000000000540000000009d200000000095300000000089300000000000000000000000000000000000000000000000016a0000000002170003aaa710004e700000048400000000000047130a0001aa0000000d800000045a7630000000000000000000000000000000000000000000000000000000000000000005020005770000002d10000000000002c40000000000006850000000008c11830000260000000000000000000002b60000000007a560300000045700000018400000000000000000014ca3100000000000000000000000000000000008a0002630000000001050000007620000000000000000156520000005940000000000000000000000000000000003c50450000000000000000000002a90000007411ab00000000000053500000000000036b2110000000000006615310003790000000000ee822000000000623000000000000c410000000000c12450000000000000002840000810000000000000000003263f50000000000005b80000004990000000000000000005240000000000000bc2121610000000000280000008a10000000000000000005520000000953c90000006c40000000003b70000008b30000000000000ce0000006740000000000000000000000008e500004700000000004b0002570000000000000000001820aa1680000001140000002237e251200000000000000011924100000000000000000000000000008d5a60000000840000000001850003e30002e40000005870000000000000000000003a9000000615000272000000000000000000000000983000000000000000000000c61aa200000000050700000009980100000000000000010a00003c2e10000000000000003f40002290003670000000009b10000000001d1000000a620000000000000000000000000000000000000003ea00000000000000000000000069300000000000000000051600000029b00000000000000000044a00000000000000000000073100000000000000000000003b0000002d42620000fa00000000043a02b0000005d8000000000000000000000000000ab10008630000000000000000000000000000003470000000000000000000000000000005e800000000000085500000000000000000018d0000000000000b30000000000000000000620000002560000000000000000005886950001a20000000003920000000000004b27930000000000006c3000000000000000000000000429ae30000000002420000000000000000000000000000000000004080001a60000000000000000003280000000000000000000000000000008d1b510000003b20009028250005270000000000000000001930000000000000000000000000000000000000004f800000000007e00015900000000000000000000023600000000003636600000000000000020a0000002fb000000ac10009110000000002955740000000000000000000006280000000000000000004d54850000000003c10000006122058730003270000730000000000002812c323a00000063623c0000000a6000000000435000000000000000000000000000000000624000b91000bd200000044600000094100000000000000000000006100021c0000000000000000001f30000000000000000000000000000000770000000000000000000000000000002c60000000000000000000000000000000000000000000000000000ca0000000000002830000000000000000000004c40000000320001b40000003440000000000000000000000000000000000000000000000000000000000000000000003717b50000009c2000a610c80002c10000000000000002990006132740001510000000000000000000000000003570000000000000000000000000000004190000000000000002eb0000000000000001e30000000000000000000000000002f30ad4670001d88130007320000000000003030000000000000000002080009440000002a33f20001120bd0005c20000000d60000000000000006940000000000004777f461700000000019400033300000005d0004123220000001b50000000000000000000000000000009d10000000001e800027a0000008940000000000004177010000000000008230000000007470000006540930000000008950d3000736000715635000b3200000038b0000000ed0000000000000007420000000000000000000000000000000000000000000000000000005f800077400000018800009c0000000002d700000094200000000000015c0000000000000000000000000000000001db000000308a417c30000004aa0004a70000000000000000000000000000000000000000007e30000000000003134960c70000000000000000000000000000233635010000000000008650000000007c20004a40000000000008714b10000005790006916e20003090000000000000000000000000000000000000005c600000000000000000000013300000000000000000000085200000067638a00016d00000000000000000000000014500000000000000000000000000000073400034a0000000790000000004b6000000438000000ab3000218000000000000000000000000000000000000504000bb20004b900019d02f0000000000004d927c0090000002f700095400000000020719a0005670007950000000000000000000000000000000008d509a2310000000007f100000000000000042a8530000000000000000000008150000001fa0000002b30000000000000002733340000000000000000003e20004020000000c30000000000000000003530000001230000000004f40000000001ea00011300000000000000000000000012200000000000000000000000000000000023d0000000000cd0003740000000001154689d41f90000000000000000b90000000000000e10000000000000007a20004d60000000005d200000000000000000000000000000000005800000000000000000000000f0007720009f31760005032fc0004d30000000005e607200000000029a0000063c30000000000000000e60001890000000000000005c10000000000000001070000001ec0000000003a10000000e70001cd7769231320000db00000000026645400000000000009800016b00000000000000000000000000000000000000000053903905a0000008e30000000000000000000251b10001b80009d30000000000000006e52920000000006620000000003941180000000000006a40000000008b50000002680000000000000000000561370006b20000000000000001f40000000000000000000000000000000000000000005a48f40000000000000000003852e6000000000598000000000b920000000d20000000000007550000000006a5558000000658000000000000000000000000487000000000b2100000023b0c40000006d704e0005b38218040ab0001b22650000004f64b50000000000000000000006270000000000000000000008160001970000000004610000006750000002530000000000002353e50000000000000000000000000000000000000000000000000000000000000000000000003a20001490005644750000000000000000000001a40000000000001d30000000000000004070000dd00008c00049a00000000000000000000000000026c0000008050003430000000007920000003b30001bd0005290003840000000000c20000000001873d50000000000000000000000000000000000004c200000005500000069800000000000000000006d0000007a30f3b720000000000000006970000003860000000000000000000000000001346410000000001250000004223c60000001bc0000000000000000000000004780000003320000000000000000000006920000000000009e45720000001060000000000000000000000000004ca0002090000000000004416d30000140000000000004d20000000000000001c50000000000000000000000000000009b30000000000000000000000000000002b98640005650000000000006f30000000000000009b40a4000000000000065000c9100000000000000000000000000000000000000000008600000000000000000000000044200075113d00000000c0008a20c91ed0000000000000000000001bb0000000000000000000000000000004720000000210000000006f60000003cb1f10000000f200000000000000000000000000004f0000000000009620000000008d24394230000000000000000000000000000004240000fc000af30002880000000006a60000000000f15d40000000000000000000005458c43150000000000000000000009e10000000000000000000000000000000000000000053b500036900000000089100000000000007d0000000000000000000000002520000000000000006b3000000b41000000356000000063000b810510000000000000000002640000000001f800000000000064437b0000000007b30000007b22f900000000000000000055722100032400010300045800000000028a0000000000001a10002581e48e4b8264822b4e60000000005540000003a300000000000000000000000000085400000012d0000000000000008b40000000000000000002480008a40000000003e60000000000000000000000000007960000005330000004d82cb6710000000000000000005e20000000000000000000000005410000004530000000000000000000000000a2000a130000003f60000006a7000000000000000000a330000000c55e33890002a100000000000000000000042700000000000000000000000000000000e00000000000071100003d4187563e70000000000003960000000000007a40000000000000000000000000000000000120000000000000005569841b65a54d10fe0005760000000000000005c70000000000000008f10008320000000000000000000000000000001a92e5000be10000000000000000004c700000000000083300000000001d00000000000000000013612b0000000000000000000000000000000000004910000000000000000000000000000000005916337a620633500000000006803400000042600000003a0000000000000000000000000000000007570000003380000000000002960000009a200000000000000000000000000000000054300000014400000000094300000075300000000017400000000019b651000000000018000664000213000000000c510009a10000000000000000000000a30000000001960000004e80000000000000000000000000000000000000002890002db2e3000000000000000737b2200000000000000000000068100000013506900001f1f70000000000000000000000d10000000000000004440000000008a5000000000548b112550002430000000000007820000000e30001ac0000000000000009a4000432000011000413000000000000000b710000000003930003d64c8000a030b50007460005958e1bd100d00000002a000000000000186000000000538000b61bc1bb10000000000000000000000000000007250000000000000000005f27d432a1cc00000051373300064500000000000097129400000000000000000030c0001480000002b73c20000000000000000000002f2000000000000b42000000000000000091000000a420007120004e30000000000002d29120000000000000006470000003a800015200000000000083500000000000000000000000000000000000039b000000000000000000000000000000000a820000000000000000005370000000000000000000000000005f600033100000000000000047900000025a0000000000000820000000fd0000000000000000005510000004882cc000000163165000000000000735000336000000000000000000000000000000a0400000000000040500080227b0000000000000008820000003880000000000004631d60003420000002aa00000000000000000000000000000062100000000025b0003e90000000000001a30000000000000000000000000000164470007520000000000000000000000850be0001040003d36050000000000000000000005c80000000000004a2ad30000000000000000000006026260000000000000000000000000000000000000000007e41a500000070500000093200000048600000000000000033a0004a900000041a0000004e40000000000000000000001dc0000000006d50006a200000000000009b00066500000000048a0000b20000000003b60000f60000000000000000000004620000000ec00000035900000007f00000054411d000523000000a230000000005460001990000000004160000007430000000000000000000000000005280000000000000000000000000000000009f400000000000000000000000000065500053440600000058270711c0000000000005920000000007d60000005320000000000000000000000007170005080005990000005c50000000001e200000000000012c0000000000000006b70000001160000e45d10000000000000000000000000000000000000000000000000000000000006d60009810000cc0000000000005f100000000012a00000000008e2a40002220002e81ca0000000000000000000000000000000000001710000000000000000000000006736085a29351690000000000002b2000000000000000000000000000000000000000000000027000000000000117000000784000000000000000000a430000000009050000000fb0000000003d400000000003800000020b0000000000000002da0007e60000000000000000000000000000000001fc00077519800000000031c0000000d50004f94da57300000017c0000000000000000000008b15f30000f500000035b0000000000ac54200000015800000039900000021900000000000001b0000000002460000000000000000000000000003b122a0000000000000000000000002b10004090000000000003120000000000000002c70000000004f1861000000000000aa30002e70000000003d20000000000000000004c30000f70000000000000000460003750000005a30004510000000000007f5000000000376000000562000cb10006e30000001dd0000009520005c40000000000000002e90000008442387860000000000000000000005b70000000000000240000009330080000007271e70000004030a50000007230000000001420000000000001530000000003d94375f500000047600000000006f0005180000000000000000000000000000000000eb00000016c00000021a302a93000000000000000000000000001

private def firstBit (x : Nat) : Nat :=
  x ^^^ (x &&& (x-1))

private def readRow (m : Nat) : Nat × Nat :=
  let entry := (rowDecode >>> (12 * (firstBit m % 6547))) &&& 4095
  (entry >>> 4, entry &&& 15)

private def readPoint (m : Nat) : Nat :=
  (pointDecode >>> (8 * (firstBit m % 443))) &&& 255

private def bases : Array Nat := #[0x111111111111111,
  0x10101010101010101010101010101,
  0x1001001001001001001001001001001001001001001,
  0x100010001000100010001000100010001000100010001000100010001,
  0x10000100001000010000100001000010000100001000010000100001000010000100001,
  0x1000001000001000001000001000001000001000001000001000001000001000001000001000001000001,
  0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001,
  0x10000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001,
  0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001,
  0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001,
  0x10000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001000000000010000000000100000000001,
  0x1000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001,
  0x100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001000000000000100000000000010000000000001,
  0x10000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001000000000000010000000000000100000000000001,
  0x1000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001000000000000001]

private def progression (a d : Nat) : Nat := bases[d-1]! <<< (stride*a)

private def remaining (s : State) (a d : Nat) : Nat :=
  s.candidates &&& progression a d

private def blankMask : Nat := 0x11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110001111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111

private def initial : State := choose (choose (choose ⟨blankMask, 0, 0, 0, 0, 0⟩ 108) 112) 217

private def HasRed (c : Nat → Bool) (p : Nat) : Prop := p < board ∧ c p = true

private def NoRedTriples (c : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a + 2*d < board →
    ¬(c a = true ∧ c (a+d) = true ∧ c (a+2*d) = true)

private def NoBlueRuns (c : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → a+14*d < board → ∃ t : Fin 15, c (a+t.val*d) = true

private def no_red_middle {c : Nat → Bool} (h : NoRedTriples c)
    {p q r : Nat} (hp : HasRed c p) (hq : HasRed c q) (hr : HasRed c r)
    (he : p + q = 2*r) (hne : p ≠ q) : False := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have mid : p + (r-p) = r := by omega
    have last : p + 2*(r-p) = q := by omega
    exact h p (r-p) (by omega) (last.symm ▸ hq.1)
      ⟨hp.2, mid.symm ▸ hr.2, last.symm ▸ hq.2⟩
  · have mid : q + (r-q) = r := by omega
    have last : q + 2*(r-q) = p := by omega
    exact h q (r-q) (by omega) (last.symm ▸ hp.1)
      ⟨hq.2, mid.symm ▸ hr.2, last.symm ▸ hp.2⟩
private def pointBit (p i : Nat) : (point p).testBit i = decide (stride*p = i) := by
  simp [point, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private structure Compatible (s : State) (c : Nat → Bool) : Prop where
  possible : ∀ p, HasRed c p → s.candidates.testBit (stride*p) = true
  reflect : ∀ i, s.reflected.testBit i = true →
    ∃ p, HasRed c p ∧ i = stride*(board-1-p)
  double : ∀ i, s.doubled.testBit i = true → ∃ p, HasRed c p ∧ i = stride*(2*p)
  even : ∀ i, s.evenHalf.testBit i = true → ∃ p, HasRed c p ∧ p%2=0 ∧ i = stride*(p/2)
  odd : ∀ i, s.oddHalf.testBit i = true → ∃ p, HasRed c p ∧ p%2=1 ∧ i = stride*(p/2)

private def avoid_correct {s : State} {c : Nat → Bool} {p q : Nat}
    (valid : Compatible s c) (h : NoRedTriples c)
    (hp : HasRed c p) (hq : HasRed c q) (hne : p ≠ q) :
    (avoid s p).testBit (stride*q) = false := by
  apply Bool.eq_false_iff.mpr
  intro hbad
  simp only [avoid, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbad
  rcases hbad with (⟨hbound, hmark⟩ | hmark) | ⟨hbound, hmark⟩
  · obtain ⟨r, hr, hidx⟩ := valid.reflect _ hmark
    have hrlt := hr.1
    simp only [board, stride] at hidx hbound hrlt
    exact no_red_middle h hq hr hp (by omega) (by intro he; omega)
  · obtain ⟨r, hr, hidx⟩ := valid.double _ hmark
    simp only [stride] at hidx
    exact no_red_middle h hp hq hr (by omega) hne
  · split at hmark
    · rename_i hpEven
      obtain ⟨r, hr, hrEven, hidx⟩ := valid.even _ hmark
      simp only [stride] at hidx hbound
      exact no_red_middle h hp hr hq (by omega) (by intro he; omega)
    · rename_i hpOdd
      obtain ⟨r, hr, hrOdd, hidx⟩ := valid.odd _ hmark
      simp only [stride] at hidx hbound
      exact no_red_middle h hp hr hq (by omega) (by intro he; omega)

private def erase_compatible {s : State} {c : Nat → Bool} {p : Nat}
    (valid : Compatible s c) (hp : ¬ HasRed c p) : Compatible (erase s p) c := by
  refine ⟨?_, valid.reflect, valid.double, valid.even, valid.odd⟩
  intro q hq
  have hne : p ≠ q := by intro he; exact hp (he ▸ hq)
  have hd : stride*p ≠ stride*q := by simp [stride]; exact hne
  simp [erase, Nat.testBit_xor, pointBit, valid.possible _ hq, hd]

private def choose_compatible {s : State} {c : Nat → Bool} {p : Nat}
    (valid : Compatible s c) (h : NoRedTriples c) (hp : HasRed c p) :
    Compatible (choose s p) c := by
  constructor
  · intro q hq
    by_cases he : p = q
    · simp [choose, he, pointBit]
    · simp [choose, Nat.testBit_xor, avoid_correct valid h hp hq he, valid.possible _ hq]
  · intro i hi
    simp only [choose, Nat.testBit_or, pointBit, Bool.or_eq_true, decide_eq_true_eq] at hi
    exact hi.elim (valid.reflect i) (fun he => ⟨p, hp, he.symm⟩)
  · intro i hi
    simp only [choose, Nat.testBit_or, pointBit, Bool.or_eq_true, decide_eq_true_eq] at hi
    exact hi.elim (valid.double i) (fun he => ⟨p, hp, he.symm⟩)
  · intro i hi
    dsimp [choose] at hi
    split at hi
    · rename_i he
      simp only [Nat.testBit_or, Bool.or_eq_true, pointBit, decide_eq_true_eq] at hi
      exact hi.elim (valid.even i) (fun hi' => ⟨p, hp, he, hi'.symm⟩)
    · exact valid.even i hi
  · intro i hi
    dsimp [choose] at hi
    split at hi
    · rename_i he
      simp only [Nat.testBit_or, Bool.or_eq_true, pointBit, decide_eq_true_eq] at hi
      exact hi.elim (valid.odd i) (fun hi' => ⟨p, hp, he, hi'.symm⟩)
    · exact valid.odd i hi

private def base_hit (d : Fin 16) (hd : 0 < d.val) (t : Fin 15) :
    (bases[d.val-1]!).testBit (stride*(t.val*d.val)) = true := by
  revert d t
  decide +kernel

private def hits {s : State} {c : Nat → Bool} {a d : Nat}
    (valid : Compatible s c) (h : NoBlueRuns c) (hp : 0 < d)
    (hd : d ≤ 15) (ha : a+14*d < board) :
    ∃ q, HasRed c q ∧ (remaining s a d).testBit (stride*q) = true := by
  obtain ⟨t, ht⟩ := h a d hp ha
  have hb : t.val*d ≤ 14*d := Nat.mul_le_mul_right _ (by omega)
  have hq : HasRed c (a+t.val*d) := ⟨by omega, ht⟩
  refine ⟨_, hq, ?_⟩
  simp only [remaining, progression, Nat.testBit_and, valid.possible _ hq,
    true_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact Nat.mul_le_mul_left _ (by omega)
  · rw [Nat.mul_add, Nat.add_sub_cancel_left]
    exact base_hit ⟨d, by omega⟩ hp t

private def Closed (s : State) : Prop :=
  ∀ c, NoRedTriples c → NoBlueRuns c → Compatible s c → False

private inductive Action
  | unknown
  | conflict (a d : Nat)
  | forced (a d p : Nat)
  | splitAt (p : Nat)
  deriving DecidableEq

private def rawAction (s : State) (row : Option (Nat × Nat)) (p : Nat) (allow : Bool) : Action :=
  match row with
  | some (a,d) =>
    if 0 < d ∧ d ≤ 15 ∧ a+14*d < board then
      let left := remaining s a d
      if left = 0 then .conflict a d
      else
        let p := readPoint left
        if p < board ∧ left = point p then .forced a d p
        else .unknown
    else .unknown
  | none => if allow && decide (p < board) then .splitAt p else .unknown

private def Action.Sound (c : Nat → Bool) : Action → Prop
  | .conflict _ _ => False
  | .forced _ _ p => HasRed c p
  | _ => True

private def raw_sound (s : State) (row : Option (Nat × Nat)) (p : Nat) (allow : Bool)
    (c : Nat → Bool) (hc : Compatible s c) (hb : NoBlueRuns c) :
    (rawAction s row p allow).Sound c := by
  cases row with
  | none =>
    simp only [rawAction]
    split <;> trivial
  | some row =>
    rcases row with ⟨a,d⟩
    simp only [rawAction]
    by_cases valid : 0 < d ∧ d ≤ 15 ∧ a+14*d < board
    · rw [if_pos valid]
      obtain ⟨q, hq, hbit⟩ := hits hc hb valid.1 valid.2.1 valid.2.2
      by_cases hz : remaining s a d = 0
      · simp [hz] at hbit
      · rw [if_neg hz]
        let t := readPoint (remaining s a d)
        by_cases single : t < board ∧ remaining s a d = point t
        · rw [if_pos single]
          rw [single.2, pointBit, decide_eq_true_eq] at hbit
          have he : t = q := Nat.eq_of_mul_eq_mul_left (by decide : 0 < stride) hbit
          change HasRed c t
          exact he.symm ▸ hq
        · rw [if_neg single]
          trivial
    · rw [if_neg valid]
      trivial

private def preferAction (first : Action) (later : Unit → Action) : Action :=
  match first with
  | .unknown => later ()
  | a => a

private def preferAction_sound (c : Nat → Bool) (first : Action) (later : Unit → Action)
    (hfirst : first.Sound c) (hlater : (later ()).Sound c) :
    (preferAction first later).Sound c := by
  cases first with
  | unknown => exact hlater
  | conflict _ _ => exact hfirst
  | forced _ _ _ => exact hfirst
  | splitAt _ => exact hfirst

private def actionFromRow (s : State) (row : Nat × Nat) (p : Nat) : Action :=
  preferAction (rawAction s (some row) 0 false) (fun _ => rawAction s none p true)

private def actionFromRow_sound (s : State) (row : Nat × Nat) (p : Nat)
    (c : Nat → Bool) (hc : Compatible s c) (hb : NoBlueRuns c) :
    (actionFromRow s row p).Sound c :=
  preferAction_sound c (rawAction s (some row) 0 false) (fun _ => rawAction s none p true)
    (raw_sound s (some row) 0 false c hc hb) (raw_sound s none p true c hc hb)

private def checkWith (step : State → Nat → Action) : Nat → State → Nat → Bool
  | 0, _, _ => false
  | n+1, s, i =>
    match step s i with
    | .unknown => false
    | .conflict _ _ => true
    | .forced _ _ p => checkWith step n (choose s p) i
    | .splitAt p => checkWith step n (choose s p) (2*i+1) &&
        checkWith step n (erase s p) (2*i+2)

private def checkWith_sound (step : State → Nat → Action)
    (sound : ∀ (s : State) (i : Nat) (c : Nat → Bool),
      Compatible s c → NoBlueRuns c → (step s i).Sound c)
    (n : Nat) (s : State) (i : Nat) (ok : checkWith step n s i = true) : Closed s := by
  intro c hr hb hc
  induction n generalizing s i with
  | zero =>
    change false = true at ok
    cases ok
  | succ n ih =>
    have good := sound s i c hc hb
    cases h : step s i with
    | unknown => simp only [checkWith, h, Bool.false_eq_true] at ok
    | conflict a d => simpa only [h, Action.Sound] using good
    | forced a d p =>
      have hp : HasRed c p := by simpa only [h, Action.Sound] using good
      exact ih (choose s p) i (by simpa only [checkWith, h] using ok)
        (choose_compatible hc hr hp)
    | splitAt p =>
      simp only [checkWith, h, Bool.and_eq_true] at ok
      by_cases hp : HasRed c p
      · exact ih (choose s p) (2*i+1) ok.1 (choose_compatible hc hr hp)
      · exact ih (erase s p) (2*i+2) ok.2 (erase_compatible hc hp)

private def selectRows (s : State) : Nat :=
  let counts := s.candidates * kernel
  let b0 := counts
  let b1 := counts >>> 1
  let b2 := counts >>> 2
  let b3 := counts >>> 3
  let live := rails ^^^ (rails &&& s.marked)
  let clear := fun (rows bits : Nat) => rows ^^^ (rows &&& bits)
  let preferZero := fun (rows bits : Nat) =>
    let z := clear rows bits
    bif Nat.beq z 0 then rows else z
  let highPair := b3 ||| b2
  let firstPair := clear live (highPair ||| b1)
  bif Nat.beq firstPair 0 then
    let firstFour := clear live highPair
    bif Nat.beq firstFour 0 then
      let firstEight := clear live b3
      bif Nat.beq firstEight 0 then
        preferZero (preferZero (preferZero live b2) b1) b0
      else
        preferZero (preferZero firstEight b1) b0
    else
      preferZero firstFour b0
  else
    preferZero firstPair b0

private def splitClosed (s : State) (p : Nat)
    (first : Closed (choose s p)) (second : Closed (erase s p)) : Closed s := by
  intro c hr hb hc
  by_cases hp : HasRed c p
  · exact first c hr hb (choose_compatible hc hr hp)
  · exact second c hr hb (erase_compatible hc hp)

private def forceClosed (s : State) (a d p : Nat)
    (cert : rawAction s (some (a,d)) 0 false = .forced a d p)
    (next : Closed (choose s p)) : Closed s := by
  intro c hr hb hc
  have h := raw_sound s (some (a,d)) 0 false c hc hb
  have hp : HasRed c p := by simpa [cert,Action.Sound] using h
  exact next c hr hb (choose_compatible hc hr hp)

private def conflictClosed (s : State) (a d : Nat)
    (cert : rawAction s (some (a,d)) 0 false = .conflict a d) : Closed s := by
  intro c _ hb hc
  have h := raw_sound s (some (a,d)) 0 false c hc hb
  simpa [cert,Action.Sound] using h

/- Finite subtrees of the archived branching certificate. Each leaf replays its
original bounded search, and each internal node replays the original split
or the row calculation that forces a red point. -/
private inductive Certificate where
  | terminal (index : Nat)
  | branch (point : Nat) (red blue : Certificate)
  | forced (start step point : Nat) (next : Certificate)
  | conflict (start step : Nat)

private def validates (checkLeaf : State → Nat → Bool) : Certificate → State → Bool
  | .terminal i, s => checkLeaf s i
  | .branch p left right, s =>
      validates checkLeaf left (choose s p) && validates checkLeaf right (erase s p)
  | .forced a d p next, s =>
      decide (rawAction s (some (a,d)) 0 false = .forced a d p) &&
        validates checkLeaf next (choose s p)
  | .conflict a d, s => decide (rawAction s (some (a,d)) 0 false = .conflict a d)

private theorem validates_sound (checkLeaf : State → Nat → Bool)
    (leafSound : ∀ s i, checkLeaf s i = true → Closed s)
    (cert : Certificate) (s : State) (ok : validates checkLeaf cert s = true) : Closed s := by
  induction cert generalizing s with
  | terminal i => exact leafSound s i ok
  | branch p left right ihLeft ihRight =>
      simp only [validates, Bool.and_eq_true] at ok
      exact splitClosed s p (ihLeft (choose s p) ok.1) (ihRight (erase s p) ok.2)
  | forced a d p next ih =>
      simp only [validates, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact forceClosed s a d p ok.1 (ih (choose s p) ok.2)
  | conflict a d =>
      simp only [validates, decide_eq_true_eq] at ok
      exact conflictClosed s a d ok

/- Each low two-bit tag identifies the node. Leaves carry 32-bit heap indices.
Branch points and row starts fit in eight bits, and row steps fit in four bits.
The checked prefix format consumes a left subtree before its right sibling. -/
private def unpack : Nat → Nat → Option (Certificate × Nat)
  | 0, _ => none
  | fuel + 1, bits =>
      match bits % 4 with
      | 0 => some (.terminal ((bits >>> 2) % 4294967296), bits >>> 34)
      | 1 => do
          let (left, rest) ← unpack fuel (bits >>> 10)
          let (right, rest) ← unpack fuel rest
          return (.branch ((bits >>> 2) % 256) left right, rest)
      | 2 => do
          let (next, rest) ← unpack fuel (bits >>> 22)
          return (.forced ((bits >>> 2) % 256) ((bits >>> 10) % 16)
            ((bits >>> 14) % 256) next, rest)
      | _ => some (.conflict ((bits >>> 2) % 256) ((bits >>> 10) % 16), bits >>> 14)

private def validatesPacked (checkLeaf : State → Nat → Bool) (fuel bits : Nat) (s : State) : Bool :=
  match unpack fuel bits with
  | some (cert, 0) => validates checkLeaf cert s
  | _ => false

private theorem validatesPacked_sound (checkLeaf : State → Nat → Bool)
    (leafSound : ∀ s i, checkLeaf s i = true → Closed s)
    (fuel bits : Nat) (s : State) (ok : validatesPacked checkLeaf fuel bits s = true) : Closed s := by
  cases h : unpack fuel bits with
  | none => simp [validatesPacked, h] at ok
  | some pair =>
      rcases pair with ⟨cert, rest⟩
      cases rest with
      | zero => exact validates_sound checkLeaf leafSound cert s (by simpa [validatesPacked, h] using ok)
      | succ k => simp [validatesPacked, h] at ok

private def Forces (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 218 ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a+t.val*d) = b

def force112 (c : Nat → Bool)
    (hAnchor : c 108 = true) (hRed : c 112 = true) (hEnd : c 217 = true)
    (hBlue : ∀ p : Nat, 108 < p → p < 112 → c p = false)
    (closed : NoRedTriples c → NoBlueRuns c → Compatible initial c → False) : Forces c := by
  by_contra no
  have red : NoRedTriples c := by
    intro a d hd hb hm
    apply no
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    have ht' : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by simp at ht; omega
    rcases ht' with he | he | he
    · simpa [he] using hm.1
    · simpa [he] using hm.2.1
    · simpa [he] using hm.2.2
  have blue : NoBlueRuns c := by
    intro a d hd hb
    by_contra! h
    apply no
    refine ⟨false, a, d, hd, hb, ?_⟩
    intro t _
    exact Bool.eq_false_iff.mpr (h t)
  have blank : Compatible ⟨blankMask, 0,0,0,0,0⟩ c := by
    constructor
    · intro q hq
      have out : q ≤ 108 ∨ 112 ≤ q := by
        by_contra! inside
        exact Bool.false_ne_true ((hBlue q inside.1 inside.2).symm.trans hq.2)
      have checked : ∀ t : Fin board, t.val ≤ 108 ∨ 112 ≤ t.val →
          blankMask.testBit (stride*t.val) = true := by decide +kernel
      exact checked ⟨q,hq.1⟩ out
    all_goals simp
  have h108 : HasRed c 108 := ⟨by decide, hAnchor⟩
  have h112 : HasRed c 112 := ⟨by decide, hRed⟩
  have h217 : HasRed c 217 := ⟨by decide, hEnd⟩
  exact closed red blue
    (choose_compatible (choose_compatible (choose_compatible blank red h108) red h112) red h217)

private theorem endpointTransfer :
  ∀ r : Fin 217 → Bool,
    (∀ c : Nat → Bool, (∀ i, i < 217 → r (Fin.ofNat 217 i) = c i) →
      NoRedTriples c → NoBlueRuns c → Compatible initial c → False) →
    r 108 = true → r (Fin.ofNat 217 112) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 112 → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r closed h108 h112 hgap noRed noBlue
  by_contra hcon
  obtain ⟨ext, hext⟩ : ∃ e : Nat → Bool, ∀ i, e i = if h : i < 217 then r ⟨i, h⟩ else decide (i = 217) :=
    ⟨_, fun _ => rfl⟩
  have hc : ∀ i, i < 217 → r (Fin.ofNat 217 i) = ext i := by
    intro i h
    have e : (Fin.ofNat 217 i : Fin 217) = ⟨i, h⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt h])
    rw [e, hext]; simp [h]
  have gap : ∀ q, 108 < q → q < 112 → ext q = false := by
    intro q h1 h2
    have := hgap ⟨q, by omega⟩ h1 h2
    rw [hext]; simpa [show q < 217 by omega] using this
  have e108 : ext 108 = true := by rw [hext]; simpa using h108
  have e112 : ext 112 = true := by rw [hext]; simpa using h112
  have e217 : ext 217 = true := by rw [hext]; simp
  have forces : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → ext (a + t.val * d) = b := by
    exact force112 ext e108 e112 e217 gap (closed ext hc)
  obtain ⟨b, a, d, hd, hb, hall⟩ := forces
  cases b
  · -- a blue progression of length fifteen
    simp only [Bool.false_eq_true, if_false] at hb hall
    by_cases hlt : a + 14 * d < 217
    · apply noBlue ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      have tb : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (Nat.le_of_lt_succ t.isLt)
      show r (Fin.ofNat 217 (a + t.val * d)) = false
      rw [hc _ (by omega)]
      exact hall t (Nat.le_of_lt_succ t.isLt)
    · have h14 := hall 14 (by decide)
      rw [show a + (14 : Fin 15).val * d = 217 by change a + 14 * d = 217; omega, e217] at h14
      exact Bool.noConfusion h14
  · -- a red progression of length three
    simp only [if_true] at hb hall
    have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    have h2 := hall 2 (by decide)
    change ext (a + 0 * d) = true at h0
    change ext (a + 1 * d) = true at h1
    change ext (a + 2 * d) = true at h2
    by_cases hlt : a + 2 * d < 217
    · apply noRed ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (a + 0 * d)) = true
        rw [hc _ (by omega)]; exact h0
      · show r (Fin.ofNat 217 (a + 1 * d)) = true
        rw [hc _ (by omega)]; exact h1
      · show r (Fin.ofNat 217 (a + 2 * d)) = true
        rw [hc _ (by omega)]; exact h2
    · apply hcon
      refine ⟨⟨d, by omega⟩, hd, ?_⟩
      intro t
      fin_cases t
      · show r (Fin.ofNat 217 (217 - (2 - 0) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 0) * d = a + 0 * d by omega]; exact h0
      · show r (Fin.ofNat 217 (217 - (2 - 1) * d)) = true
        rw [hc _ (by omega), show 217 - (2 - 1) * d = a + 1 * d by omega]; exact h1

namespace Heap27

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 27 ≤ i ∧ i < 28 then (0x36 >>> (8*(i-27))) % 256 else
  if 55 ≤ i ∧ i < 57 then (0x3d87 >>> (8*(i-55))) % 256 else
  if 111 ≤ i ∧ i < 115 then (0x44378b37 >>> (8*(i-111))) % 256 else
  if 223 ≤ i ∧ i < 231 then (0x59303b538c603b57 >>> (8*(i-223))) % 256 else
  if 447 ≤ i ∧ i < 463 then (0x604332433f7f5b5c8d3463763f3d6780 >>> (8*(i-447))) % 256 else
  if 895 ≤ i ∧ i < 927 then (0x67303f1d343f496243347760734d66428e57395966677273476b496b634d3e66 >>> (8*(i-895))) % 256 else
  if 1791 ≤ i ∧ i < 1855 then (0x7c37325a3b462139392a4355463b6a545367302387936277674d48483e2541668f1d6b584d37673b72539f7a788e7d3f5749733d55607758735c662b9658603b >>> (8*(i-1791))) % 256 else
  if 3583 ≤ i ∧ i < 3711 then (0x1a1332663437624937424d37253734263a2b4866473943234c3f395a6660602e5b7f7760327373738f6b4dad665a736a3f2359305c3b413e7f2420934c306a4c908128815c824637572b3b497c633f5c7867478d83377856745e643a785b37842b3955397b55495c4c83836b4d4d644d47486662489323a2c2424c0063816300 >>> (8*(i-3583))) % 256 else
  if 7167 ≤ i ∧ i < 7423 then (0x2872218c343f7883373a43276a7c417f5742483742371939293a385c32273f683b2b2d5a5a3a7e4039393c59461d2157553f39933e47602c4660597f5546007e4d27672d7f8766622c237d4d7d1daf5a2727431f2221a9875c595c4c437e4c93937b2b4d23463f5e7a4141af3e304600936442843493b14a933e932e007258009381845c3e727f3f6683805b4c603b46483f27403f2e8047837e81843744803f7b679f813f5e9c9b98474766805e5e37808466665e7f445c845b729347465c3a39672b2b402b2a5e832b211d2b605a4c3a1f606b982b7f4c935e66224c66384c3f7f215e489f2a727f657f8427663a267340814640100000677276722b000000 >>> (8*(i-7167))) % 256 else
  if 14335 ≤ i ∧ i < 14847 then (0x3730742d1a3f8e4638414323725a8884382862413f3a454d4a76768c3f6b3f3f77464657403a5b21373740392b34295b3953307e3472242e38273f7d2968299b2e2e2d432a436840603f56628662435a452740683e295777401929622b1d43462e343b5a41478e29002d0056002a66007a6057325b668e80777e2e68000000004860237777662b1b871f7b607256729b3839397387391d5e4d1f535a32265e6b6b6b1f6b4d73274da42d2730a1877330596a83537700831f872d6699669966a94dad935e1b4d663c175c42392b5e667b393942302c939716462719192e300000254a5d008432935d24937f5d7f8d42649f6432243e66383800004100413b000085848397829c653f4940845884933b7e48938073846446685b5a8473455a5b805c93372523378237474c2849969b175e981a7462789c99823d464d662b240000817a5e5e836b786b3b73559f8358736bad4737848f2d7284746658665b7441746866815a5a4c5a324c7f678664466b5b838380980000817877394c845d4c4139413e453d29801f46462b2915296b56008b67234d1457418f25463929604c40282b648b3998577e0fad5e273973c96429385e66ad5e84215e00210093a94c66004d7b83602e5c6482609383398c80008c93744113b12b788fa57678262c262345654c58423923230022000072000000000000008c00000000007d000000000000 >>> (8*(i-14335))) % 256 else
  if 28671 ≤ i ∧ i < 29695 then (0x3f663262765a32476c83375390482e723a3f3f78455e29555a425e577947725a3a2e2a385a9b476b3b463f763921433f9a5e7e577e5b9b7e4a4c5c7e007b673a276a4060405753674c4d5e5e1f2729573a39405b3a2b6777137d322321577784272b26372b3c72603023822b406630663a2b2b3a2b2373722c27296b1b7dad87432b2c662c4347275a27475629425865661e27402e436a608e726a583b5368842b2b1f5b3a2d29773a27251f60661d4c6b662b7d230b7c60435746573e6000003e3b2e621f2e4222002b2b548d9a157a000027530000606000003e6a007700006000647e59797f467b777e8d6b80778e679b6c27323b34220000000000000000664172326767674d23936b5a1f5c1f54176b276293415e3a782d5e273a768c7c3a4a3a5a211b877c251d1f7b537c5a7b447b27265a215e6b2696325a664d5d0a7330738d6b6b93811fad5e997d387ead7b4221681d302c9999739b999960326a537264735a93439366000000000000308f9787620000a14c00000073000027006030a95d8387604d664d48153e272456415c66424a5d2e993c245a7b64847e7a2d463e423c6a42423e9325215e865c7e5e72393425784646726a2c7b00000000644a413c000000007f5d2d3b855d72733b5d7f41645d5e425a999f0f46222d5e007f79007830180000005d000000000000000000220000002200180000000000999f866485669d98867865949b573b5b803934447e667646808f9984417f9c5e7a933937847796747e739b663d59622b3f4a736b00829b769f2b666645009b676b257f373b460c5325373d5b985e455e57495a7c2b4958602863aa630b631f7b9f72203f4c5a685b665a8364a0818e545753401a23235a0000482b3f00000000765a686468985a7a98475e5d4258488e37776b9c5d64837f97845d93826b253d4747375e97a77254805b296b7a3972530082844d54664d80004197000072290064845e4a8d5e0000568e464a9a3f0000a0a066800000000034a849227f8c009f81949881869a865c0000000000008e4d4893293a0000809a00000000460000410025294049174d4d2323965825404066642b574d2d152d486b6b7f62626400002b77474d133d575e40ca4d662725b3a64c224080000000805d72402800422c721f44586b8c393e98ad667f760000a5295a775a773f84485a3e4a73738e800000005c645a00000000000000582716007600001d30000000000000000000000000a958234d7b4d9f4d3b4d664246663a4d39008e745e5e258580728485000000008576000060250000838500290041410093af7493729394a22356253f7446005e677e583f55424d7676462b467b580000004800000000000000000000000000000000000000005800000000000000000000000000000000000000000000000000 >>> (8*(i-28671))) % 256 else
  if 57343 ≤ i ∧ i < 59391 then (0x3b345c533419823b7e66395e3480375372a29f623b57745c883e5a64765878623c2d432b4323665e472b567221875a576384815858483e3e8d5e948b80475840392d2b5a2c1b3a5e6a497d7e43298474474a3a2b2b393e273f4a1b66483a26643a3a6666866b7787844c67967d8e8d2e3b3b4d6b5b00784c00007c003b005c5c42975e4d1f682b2b3e4a53665b66665380393a2a002a645b57535c3a2d575340393929575b19646a235e197d773a005e0734235730572b6b5757665300235e602b26237f5c9b73932673376a6c3c5e772e3a7d779a2b297d0f2a5753293a78772b2b297d257d3f607d2a21af2384668f27641f7d1b7d002a347d875c2a8757464956236a3e423e433b273b623b4d2a534c3a1f4357465729148b462749574157721e1227393b4c1e0043396260605d7d56725a26605a2e3b3f5859594500687e533c2740575b633a3c292766601f004640272d602d22231e8e774668278787007a535a2b0757a52b1f770987935b00877f84434600003e60005d642c000000005a3b3457283b6a7f393942662a222c2500005363575700258c989d660b6c6416000000000000000000000000661f0000000000006a00847d00000000000000006b000000680032323e7a8d2c7e840018002e298e64682a87777e003f00868b7b00007e7e848e2e2a6a773c410000770000000000000000000000000000000000201b876066383000484d779f979b399b1c32a7413e5a5e781b3066381754385c27737b27176054608d732da95c3030845e5e323c598d00003276458741417f8d261d4d1d4a7d4c732b4d1d28af21215a39264d6b2b266b594325b05c665c7a1b4c5a721d2126325a5e5e255a3a608e4c225a62432244624d6021437b254c1ecd7b4d427e4d938b584373733099388d41277e81976038933845934d5a327da9988d603a841d309499303000193268a987abb79b60963e838f00005d842e45a27e00000053720000007738945a8711642d720000000000000000000000000000008b2d007d271d000000000000271b002c000000000000000000000000481d00006600275ebf8748424db9cda9624a002c722617931b41113849842493271500009321663f7a77412e3e39266c00008584244c3915666a7e5a00005a0066800000284a5923411723233f1700723e2e3400385d256ca781254a28009c2b785e6c420026802c260000000022004634ad34167b2b2b822b2739190000000000000000000041005a2400000000000000000000765d0046285d28280000796c400000001f0000002d844a244a00596c5924462323419f96996c5e67245e005d005a0000000000666a5e000000005e7800000000000000000000000000000000000000000000000000000000000000000000000000000000252500000000000000000000977b9b7e7e7879678493729f9367a1a583787b6b74727c664a9f63722b946b5e9684485a375c49397b745abc3a844174827b93749b3f7e6639275760975a688039397a3725475346813763966463985e834c788f788e54464c675d68677e7946000048379b6b798200008e9a7c7e7e009b972d460080440000660000007e0000252011416b533b53453a23662a667f4621373d80415b6748a35e46374723683a5b46465e6840b05c4c584c5e4c425a6b26c25b84b983575863737346197b009fa165627e237447852e5a6465004a556b729c5e848d72627266728237857257005e46234a3d00126600192c80462b00000000001e3f9c000000000000000000006867547664845e975c5a595b586b48456b9c6b6462395c3f27645e4d3e64825845737358779c835c56466284678d8390588181b1594c9f7878a79d82a75e00462780862927a75438727297628d9c006600535c42235e396274845d5c938c58460000848400002500000000378e8e850000000037418000000000a7000042000073737b46560032640080009a0000000000000034009a3f9a98980000000000008c8c80008167b29a00000000000000008c7400b0348c00008c7483b00000488c9067748d9e77ad8e848494a197844d3a000000000000000000000000000000000000a200003a0084000000000000b2390000000000000000000000000000000000006b3e4640007229840f4948a24860171f0046c246606746464c444444657f4d72294d2a66575e096bcb1329576b6b00004000292b60001f000066000000003d576723934d66a51f211f4d39605c404c83938f935e60400000215e258e006640733c41645c600000000000000000006866668e1d002ca8000072002672769a444445805c445c6294283e28986b593f6262624c773f723f00000000002a00625866006658666366005e005a5800000000000066001d474c620000000000000000000066608148000000000000000000000000000000000024000000000000000000000023300016000000000000000000000000000000000000000000000000ad600041135c39238b4d392b5e7b485e074d5c2b4c934c7860600000007e7e00009f0000004600565872584c5eb19b588e726626006639660000000000000000005a7800000000005e812162000000008d2662600000994200000000490000008066000016a5000093268e008080937674400000000000000000006500000025609b7b9b000000007676721200140000749340002922456000002b1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (8*(i-57343))) % 256 else
  if 114687 ≤ i ∧ i < 118783 then (0x43773266485e635e3766253f5a7b2677826c7e539c565c7f2b475387275b805e7e623f62ad63648c43574363a07e5a6a939756633c4968460e725b457e6854003f2d2b4347232955452d555572845a74532d2740576866652b4d6b5a5e49640084628176274364965b724d8e9c84a14a9c585a80b5588f58765eaa63557f4c873b2e2b432a3a625b2e5c5c663e39646672264c3f963f7c8e497622805c741c3b453a473a344719571c38296884272284244a2c3f2b645764463b292946464367327632767e46747380577f8c5b6681778666438877437d43938488287b000e4300343e6b5e34877e4c8e0000003a00000000000000000000002a000000007e7c3e5c833e7623467e003e662b007e233a5e4d4d395b666053736a5c4668462366985e783c536a3c5c00005b7360007e2753406b7f006b6c5c305b53005b5d683a322b2b5e21661b00671f1f32401b685ca57b647b6b32237b665e645e0000661b007d302384b97b6657233e66272657af6693935309003a000000005d00000076373030721b305730803f5c3723578d645339235739605e7e606acb37777638932c3a3e5c735767274242293a345c2366662e296684607764283a42386c5e5317296a2c7d2a737366293a733f3e87723e733a3c7d7b66a57b008d8f60787f907f2e600000932a84737d324666000000232e7d847f648464a7327e576b2700007b58473e1c2d4162432a282a4c625d5857272a3b43415560544d5757572d5322576842405b234c3a683b4628286046148b26767d462a2a00266a005b28665b000b6856127206272d722d57395b2626767800005b6a00001c8800765b223b640000b65a5a266084475a685a607f1243392c394c646460687e1d585700007e00003f543e5363295334575d4c4c77463e4673002b27272b456a576600233a0000002727662d62256057341d781d0f1e803a6200007f1d6060bd2c18687f48009400005a5300215b57195721102a29af642729005957601f2353007b646493000046771d000000007b008e0000000000006546000000687700000000000000000000009b8e275d232b6b42573e3e57416b413b345700571e57625700663b001e25232300000000685b0000846300590000007a8b9a9a7a97627e62241d988e192500410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000006359000000009a180000327d8e2c3b467787000000000027000000000000007b0000779300a800217e73808c0000000000000000000000000000000000007c8d00a0847729002e414c7e00872776001a000000000084000000000000000000000000000000000000000000000000000000000000000000006260252d2d5e5e685e303a272e6200004d2d48414d5c1b424d4d2d722523007e6b7e3485231b1ba978847281592d768d30303454203054410f5c1c93774a5d6a7b737b601f8e1f4d2b2b5c814d60549b27279b602323626030663a3c326a5c7656005b8e3423325e008783720000000056665e844c178f8e77932e00000000002823264a433a39252666734368236b8d261d1b5a685a241d96536b4d9f5c46402726385e171f7b5a6b1d321d591d601d465e0514ca446b76000000007400002b392626535e6b26681d533a3a2c2c626a6a7b5c0005455e44666a39436a4d002c8d5a626b43774d0f2c5e4d665e6b4c6b0043840022b1787ab14d005e1010009400007e00322c624c488030667d9373807321af8d1d4d4262a100235ea16a2da34830783ea300937b686a001700ad2366235a5aad7e2e3a0042429760978f60938b275e003284005c232e2c5e1b62a9cf42193a2200001d9927246c429b87425ec19bab60b77e5d84414100889b669400000000005e5e7e0045274200005e607600000000000000000000000000000000382c844c2d1c58000000272b1f00000097000000000000000000000000000000000000000000000000000000000000007ba11f6a00007e72451d11270000000000000000000000002b5a9b2700000000000000000000000000000000000000000000000000000000000000bf00000000000000001500587bbb489b60875e2158235e5c5c7896ad23004d2c2c000030230026944d4a93996625175e2540303288415a32323f93004026400580000000007fad25933960774a3e5d415d49242b6426245e2b005c00990000000027267a60641900002e483946000000000000000000000000000000004c00000000000000411742602800604000301c245e2b00326017782c00000000000000002e7800002e4a00222b8e8d4621308d00192b228d6c210000004a1642600000000000006a000000242c2c3224000000000000000000000081000060002200008b5a22227b0077002c0082070000382b2b0000002200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f845b0000000000000000004100000000000000000000000000000000000000004a2d1f00000022000000002c9f004c2c6430463e7a0000213f4a8300965a468b7f988b000083387a5a007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009d7e816097818483783a66486b7d7f7a82939f7e7e9f93479b677c9c9b57a957727c7b66727c66a18372646385967a7a41bfbb7c6747562b27455d967b4c6b4145837e66345e5e773d58554a41274527667c7c7f4a68207ea89e7c5a453884a5938f7d977b779c82977b3b46669b60b03d2723532734649865987238579898005a493464845e275b11bb3b733b672a84933f4ca13f968e003f3f3c37764c64007a76463f648f9f945867977e00633d60643f643f0080399f004200007e463d000000000042373b2866666039005b8400000000009a9e000076670037773a0000005a3e661f1f262c000000000000000000000000000000000000000000000000203f2a53204545539d47845c2b3a415c292b2e605b4260723a66684674734c441d3f735b3f3fa13f3b403b48578340624647465c5b573d243f5e734765001726277740665e19606830463a44bd287aa02a295e1f7c3f606041605a2b5e0073624164b71f575e7d28b6237b606066306660487b6000600020283a009f0000007d497b63765a9b9c5e261e7e533780906676ba5c3f0072004900005b57007f41415a9c8d825885858565807c8e72000000817a8d9c7a8d009ca09f0057000000006872408d00002312004a00001920786700003780675e0019000000000000000000000000000000004c00000000000000000000000000000000000000000000007479656b903f7a670082829c829f8d485a765940804d538d5b003e848e8e8074535d3864535d5e39535b815b3f3f47417f7f5800267a80007f5e5626415aad004d4d8d4d7f274c5d9c37833d868477848264408c5d827234738d90808c80728c5e2c7d9390115a9f5c3d3f3f117f8423af37a159b137840067545d2e0000000053415356009339538f9797625d661a49747d00009b725b7274809653000000800000730000393e7a5e3940391184547a00847b5c5c80588c467d80464c000000000000007200720000000000543700000000000000000000005b0000008c000000000000000000000000818100000000000000000000000000000000000000007f777f007d4d73738400000000a200370000838e00008c9000000000000000000000000000003f3d0000008c0000003da2000080000000000000000000000000802800008c9e00000000009a0000000000000000000000000000000000000000004d9c00000000480000000000000000a34400a10000000000000000000000000000370000000000225b4134009fa3aa000000b4000000000000005a003700410000000000000000000000000000000000000000000000000000000000000000000000000000000000004600000000460000000000000000000000000000003a0000000000000000000000000000000000000000000000000000000000000000000000003a463012000064440000008b30406b58744646482a1e5e58665e5e464c40254000003000604658605c46650000584066443e4c2a00004d230000b68c39155d00278057156b6600005e6656156b2a0b996b13276b0d576b6b00622264000000000000000000400022000000000000000000000000000000000000000046774d962b4d93b100c35d404c9393663d571f0022720080725c680000003d68462998848f5e934d175c5a3d000000000000000009ad5c65278b9425000000826442007e4673385a5a625a42000000000000000000000000000000000000000066424a004a988d3a00000000268b6672000000000000000000000000009a00394166982a5c9800454d2e41572b7f0000773e00003f28003f003f297e296b445a640064005e5c4100413e731d004c0000000000000000000000000000000000006266000000007e0062660000006627000000000000002800000000000000000000000000000000000000a5a50000000000000000000000000000000000000000000000000000000000ad00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000284d0000005c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a58e835e000000000083663d5c5c155e0060392b660026805d8b2b624622000093667f2b667658804100254193000000007600760000000000007699000000000000936200000000000074410000000046328d0064327d0000005e588c8c00800000000078420042000000796640a2000000000000000000000000000000000000000000000000000000000000000000002c938000630000000000000000000000234c7600760000000000000000000000000000000000000000000000000000000000760000000000000000000000008e560000003200000000410000760000000046560000000000000000000000000000000000000000000000000000000066000000007200980000000000000000000000000000000000000023000000007b4600600065000000461a744058000000000000321a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (8*(i-114687))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := choose prefix2 80

private def prefix4 : State := choose prefix3 79

private def s0 : State := prefix4

private def s1 : State := choose s0 53

private def s104 : State := erase s0 53

private def s105 : State := choose s104 60

private def s156 : State := erase s104 60

private def s157 : State := choose s156 67

private def s198 : State := erase s156 67

private def s199 : State := choose s198 88

private def s244 : State := erase s198 88

private def s245 : State := choose s244 95

private def s328 : State := erase s244 95

private def s329 : State := choose s328 102

private def s360 : State := erase s328 102

private def packet360 : Nat := 0x1cffe000073ff43a400039ff43e40001cff436481c66000e7fbe00039fef4384001cff743740039fee8000e7fb905100073fdb02d36400073fd43340073fd78001cff5d089000e7fad08100073fd506900039fe90910001cff306131400039fe00000e7f71852f49d00039fde0000e7f7481400073fb47d400039fd47540001cfe4734000e7f3800039fcd0a90001cfe50cd0000e7f10c5000073f70b1714658272e800039fb80000e7ed1ad2771280039fb78000e7edd2e9001cfdba00073f6e4c8400e7edc80039fb71091001cfdb7089ba41100039fb52b10001cfd92790000e7eb20919400039fa80000e7e90d9000073f30f92040001cfc8000073f1235000039f722d125ed

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c360 : Closed s360 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet360 s360 (by decide +kernel)

private def packet329 : Nat := 0x39f780000e7dd0e50001cfba0000e7dd000039f7308942400039f6c3e4dd0001cfb60000e7db000039f6b0b142400039f643e40001cfac404cd000039f400000e7cc3e4c500001cf800000e7c0000039ef209654d9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c329 : Closed s329 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet329 s329 (by decide +kernel)

private theorem c328 : Closed s328 :=
  splitClosed s328 102 c329 c360

private def packet245 : Nat := 0x73df80001cf7d0e100039efa0000e7be42a400073dec2c4e50001cf7a000073de42a400039eec2d4dd000e7bbe00039eef42a40039eef0000e7bbb0dd284000e7bb42d4001cf76800073dd906900039eeb16d2b40073dd78001cf75d2a5000e7bad23d000e7bac00039eeac1260900039ee916d0001cf730692940001cf6c274d900039ede0000e7b7471400073db469400039ed45940001cf646140000e7ac394cd000039ea00001cf50000073d30e54240001cf48000073d1111000039e7099364c50000e79e000039e749940001cf344940000e794694000073c4614000039dc594bd

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c245 : Closed s245 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet245 s245 (by decide +kernel)

private theorem c244 : Closed s244 :=
  splitClosed s244 95 c245 c328

private def packet199 : Nat := 0x73b8000039dc00000e76c414d900000e750e900000e740000039cc454f90000739e0000739e80001ce790890000e73b0a9384000739d80001ce7516d0000e7390950000739b1492840000e730000039cb0e52440000e728000039c90dd00001ce30d92040000e718000039c50c500001ce10cd00000e6f0e11c509

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c199 : Closed s199 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet199 s199 (by decide +kernel)

private theorem c198 : Closed s198 :=
  splitClosed s198 88 c199 c244

private def packet157 : Nat := 0xe6f8000039bd0e9000039bc00000e6ec2a4e5000073760000737680001cdd90790000e6eb0992940000e6e42c40000736c2a4e1000039b600000e6d459400007364474000039ac294cd00000e6a0000039a442400001ccc3e4c500000e6600000399445400001cc448400000e5c424bd

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c157 : Closed s157 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet157 s157 (by decide +kernel)

private theorem c156 : Closed s156 :=
  splitClosed s156 67 c157 c198

private def packet105 : Nat := 0x72f80000397c00000e5ec2656900001cbc0000072ec7e5490000397600000e5d47e4000072e47640000396c6650900001cb600001cb68000072d90e10000396b089314000039642f400001cac334f90000072a000001ca476400000e4c7e4e900000e4e0000039346640000e4d80000393508900001c9916100000e4b13172400000e445a40000071c524d9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c105 : Closed s105 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet105 s105 (by decide +kernel)

private theorem c104 : Closed s104 :=
  splitClosed s104 60 c105 c156

private def packet1 : Nat := 0xe3f8000071fc00001c7ec83649000071fa00001c7e48240000e3ec8063d000038fa00000e3e483400071f380001c7cd1250000e3e5269000071f1191000038f716d806390001c7be000071ef495400038f747f40001c7b44840000e3d43d4000071e4274000038ec1c635000038ee00000e3b4654000071d45b4000038e46a400001c6c566310000e37e000038df46a40001c6f45b40000e374474000071b4564000071b000001c6b0a94c4000038d000000e330d93840000e3380001c6760000719d422400038ce41f40001c66c1960900001c651ed00000e31199000007171613362d00000e2e0000038b471400001c5465400000e246240000070c5f62900000386000000e143e4000007043a400000700000001bf15936619

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 53 c1 c104


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = true)
    (e79 : c 79 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    choose_compatible v2 red ⟨by decide, e80⟩
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e79⟩
  exact c0 c red blue v4

def endpointCase : OMA.W315Gap112CasesH4R1H1R1.H1 := by
  intro r p74 p77 p80 p79 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 79 (by decide)).symm.trans p79)

end Heap27

namespace Heap57

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 57 ≤ i ∧ i < 58 then (0x33 >>> (8*(i-57))) % 256 else
  if 115 ≤ i ∧ i < 117 then (0x3760 >>> (8*(i-115))) % 256 else
  if 231 ≤ i ∧ i < 235 then (0x3b47675c >>> (8*(i-231))) % 256 else
  if 463 ≤ i ∧ i < 471 then (0x3f834a7f7c814743 >>> (8*(i-463))) % 256 else
  if 927 ≤ i ∧ i < 943 then (0x432f2f2f5667667b83138757567f483e >>> (8*(i-927))) % 256 else
  if 1855 ≤ i ∧ i < 1887 then (0x4738235b13111d6b5c435b667a831b488a2f1a7f7f936268624357a14c5b565b >>> (8*(i-1855))) % 256 else
  if 3711 ≤ i ∧ i < 3775 then (0x412b3e2525388344ad2d1544297f7787622f677757625764847b6787879f3e3836211a6b215c9f6283663f786466584a653e677f6687bd0d455b576a54225796 >>> (8*(i-3711))) % 256 else
  if 7423 ≤ i ∧ i < 7551 then (0x454f2938322f2922214732578b774681bb1d297719444a5b2d9d6ba55b6093a5654c3b4883487f934f38685c7a68622a4343678a009f9fa58b43c38334608c256b982f4a216b475d2f4a6256b78364438b9372a5cb3e7e5a584a54584c00005b3e43414300487ba184838f3f3f99199957003f620038723a402f007c7f3f3f8f >>> (8*(i-7423))) % 256 else
  if 14847 ≤ i ∧ i < 15103 then (0x2f4f5b5c2d6b3a6834412d87277b29a127414173345c43939377477e4c418b411d1d29871d3657431d444a2e437c57572b9da54f434f93844f3f7e43a597a98f3e38423e41604c5b7b6642608e627b607c832a7c5e3068727f64785b5a00007a7b5648487778009d00008158819da9a72f2f3b0043626260c96058a0175e00305b416847286b435b286b43474f66664328834657646b3e8a57937b9d5c566b547878a57e7e62a15a99a541577668584a56665654723e548c000000000000383e3b5748463b434646000046a08f8e93624343734381bb654099469f192565ab54734000005757723e000093003a3e2b575b32417f000000007362001d301d8b76 >>> (8*(i-14847))) % 256 else
  if 29695 ≤ i ∧ i < 30207 then (0x2b6b572f2f2f62622f6b73623c62305736444429292393772b45871745303e931d411793175c2b603641444393217b7987776787675260a53e5c686883935d19299329601f5777442b3030577f87444429444a574c8a345749528a936b6081601111a547a17f477b9377177b72775a9393a58f445d624493a11b4a7e9393a4763b483e4358583b4f385b36433e5b4318235c5c7e3e6665415ca738608795623a835c7c7f1c9321007c8a2b574c5a7c8a935a5a38724065814c0000000000008883384877587b006000a5815800008f62000000001ba76000b7b7a7369715bb6266582a662f66000000007e83745862a100a736a00000950030bd607a00002a00575c4746666b415426135b4946566b406666431747471764a5817f7f5aa5479d627b7f8143566b5b656b437b766a813e4f7d8357813fa962656b4a384788466c84936693749d76625a6264349d938484a96b956b620062000084622d64664640686872474149382c7f587e7f887696410000000000000000000000003e1d3c1d6757674c4638483e435b4c464c677f7f00000000403e96938383008f997c3aa038a13e468b432f8797972f84864625469f8f54258f8b293e291b863e9f7256623b3b0000000000000040733e3e003fa000000000007600002e813a26414122813a3a38663a218f3a0000000000000000873f72a00000002c008f00000000000e >>> (8*(i-29695))) % 256 else
  if 59391 ≤ i ∧ i < 60415 then (0x4444573e2f5c293e936b1f9f646b547b276b73627b606441366b466b22256b7e3a414156563625a525301f30817793602f212162937713603e621e2f8b2fab62154447521d387f464438625b1b835e383e4147933e57571d7b441d77735e2c00848f5743436249431d6254645d87a17f521d6260608460527d349f9d809325222d9397442d875243271193877b9360571f872e4438527f300f437f7e4a3e9362431b4a574c8a6b60523f7c2b3a7e6b60456b7762574f6b5a4f875c937d1d685a15491549a17f7f64a99393840f7bab624f774f60a587abaf666200004ca08f770044a9295c931960844468584c627629008f0f9745157c687e2a8f7e627e005a484c4c493b773b483e415e6741773b423e234f4228984c3e3c43833e4f772e2b000062007277426866603e5872723e347a218f602a7c6c3c275ca95c5e6c215c2f62627b8a7b2f9f7c938c682f2b00007b307478573c483b38280017008a00006464727c00787278008c00007e003c3e00000000000000000000000000007f4577602a5e075e7b624a7b83600000006a00008b43620000000000000000000000000000000000000000625800004800001ba7628c25625862af7ea7a72f800079002aa500003a48580060626000000000000000006c838b97580060225e58009600000060286400000000000000000000000099000000000000000000000000007f9362485c3a4c26726b577e3b4348622b789f7f5762261948563e625762415d726b5d6b4f4141734f7f7f640f8f626693a3871984a543a572469f8f4aa5007264587f6b6b6b724f48563e4f5b1f46405d57437b47547e54364a658a0000000000835c5c7ba1735c7d734f5c6b6b655c6c6c7a725a6b00004f3e7ab7566c88007a66ab867280997a626b8f660066584a0062584c584a3ea5938c7e7e4c627e62578f3e5a976b5741004c00000065000000005a6266583846664a0000493e5749003e00000047487f0068004066668f45004c4c7f644c964c008c721c7e7f3a000000000000000000000000000000000000000000000000000000007e0000003073004c3f5b844866383e3e8a3838383f664600007600367b84675b227c2f7b3c00000000000000006634402293467f7e17007c8700000093a5297e2f493e968a8c5e8f836a2f547b81b1b187b2bb8f008819198ea3197d8c0da3589a00227832007dbfab252522a581a57d5e2d7d34731b1b13569c3f223a838b6c8b4862723e00004040000000000000000000000000000000323e7f3b78007300003b3b227c000000000000000000003e810000000000000022262f003a000000000000000000000096003a3a0000340000006a2e2200000000000000000000000000000000a02d541d663f967c000000000000876a00000025000000000000000000000000 >>> (8*(i-59391))) % 256 else
  if 118783 ≤ i ∧ i < 120831 then (0x3e234a603e2b3a624a6b44232b44386b6b349334238f93485a547b8f8c666b25254183577b83643883235e575d662f9d344457622a5766581415156666879a6b2f444727472f62295c363a62273093843030328a071d3477997f7f60af7e788430211d571d415c11ab579360074f2199682f5c4f242f138754471787577f567f1947415744735c73444432431b5c447a3e34302a44527b4c8b837b5287523052445c3e2544252544575443609393403e835c4252257b73938f81605c4495000000609500672b1b251b5c5a814319496021a5643e4419608784b98443a949845e255c135c3e3e6236720081006c0000345793009d346c786c256a977c3c0f3652157f7f95876b4a5723577f95445744442315154543777b778b578b5d36434360771557572b364a572c2a4487933a66384a436b447b3838608a7c2a939578607b3a0f0f774c7c7760493f7c305b72685a3e34455b572b34572b27861e77805c3e626b93525b605c875b5b576b5b8f8664628793a4286ba376787e196000813a81196b4577196b1547a9936b45001b627b9393ab776b5ca0936b6bab627e7464643f117b44175c7b1e97af52af9d2842625a84004f0000000060a0ae72a13f00620000527e6266c5af9372814a8181623e68684a625e3e683e5287768800520052000044007eb7a0b700157c2b0000007c720097587e745a00007e2a5a000000284c5e406643665d5743773f602357423a4949454f64434f3e454f4f2f66772a28232329424383485e3e83834349573a2d00434977004f628a2a725e936a6c5e4100000000003e000062007b4500009b000064687f7f5838236600680040380036416423a7006264787c936060647c382cc37f62609b008e296a833c7c3c6c000028626868003e783a2b7b7f6225878e299365873b7b7b663b2b2b005e000000008f8f36007e007a2b008f41299341250000007217000000000000a03e0000000056727e006262723e0000724c008b002b00000000000000000000000000820000000000000000000000000000000000000000000000000000000000000000000038877e3a8b7700602626603a60627b0000688362776064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015000000000000000000003b7e97800072964358389a825e8c6800680000006200008f00afa4970000000000000000003a00000000006c2a15b1000000665860b30058000000000000000000000000000000000096605e42600064000000009800003e2f7472150000002d0000000000000056568a002900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb4787463e4c4c6a3b483c22482130296a5c57585b8184573e4c482646645e843f47686bad41876c7f935c4c3025293b4c3e6265415c4668464654413c8f5e006881438f729d4f173f7f3e5c40ab2d43737f9da54f5c5e543b87877b5d688254007eb7849fcb456548625e64bb13a184546245689334967f41829f3400000000686b686b83625c625b8f435d7e5d62194c5b5c6241625d6562623441004000005b6b5a8f475656564f54567f7254588a4a5a4040683f8430000000000000000000007b9d00005a680095004746495a81935c576800290017007300625c726b3e72435a9b000000005c41470000000000464600729d009b7b003c0093003e000062885a7aa55784a37a997a00475a864a5a84000097667e7e000000625a66496800004c7c009d4a544a473a3a6b8854a1008496938a83584a588c47187a58008300586b7456986257a378ab7866ab2f620000002f0000000000004c46000000000000000000005a4900582b00655748580000008600000000000038540000000000004a7e000000000000488b00008c8c0000000000000000487a7a454566000000000000003e8b410000000045004700000000007e88823e41007247000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043430000000000193f84764600266a3f3f663857674683573e00003a733a301d46467f7f00000000000000000000000076345ba00022458400001d2e227c0065000000000000000000000000000000007e00007f382929387e7600937e7e768300000000008a00000000000000007ca9009b211e993429a50029747e1d927e2c815e3a8a8b7b8fb7250025833a3e8362780080ab7e878f00a580345e8b76000000000000130000007d76004600000078aaa5974600000000000000000000000000002a8b00927c7400001934282f9986008cab842d9400461b179600483a7d563e5417560b3a5462b25649463a66aa9697bb8c8c588b0000005e002200000000000000000000001900000000000000000000000000000000000000000000000000000000000000723b8f8b660019a1a60000000000000000001900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098000000000000000000000000000000000000000000000000000000002700000076007600000000297c000000000000007c000000000000000000000000000000000000000000000000000000000000000000000000728f6a0000763c25008499a000347234000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (8*(i-118783))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := choose prefix2 80

private def prefix4 : State := erase prefix3 79

private def prefix5 : State := choose prefix4 84

private def s0 : State := prefix5

private def s1 : State := choose s0 50

private def s66 : State := erase s0 50

private def s67 : State := choose s66 54

private def s82 : State := erase s66 54

private def s83 : State := choose s82 58

private def s185 : State := erase s82 58

private def s186 : State := choose s185 62

private def s223 : State := erase s185 62

private def s224 : State := choose s223 66

private def s308 : State := erase s223 66

private def packet308 : Nat := 0xebf80000ebfa00003afe45640001d7ec4e5110000ebf600003afd42e40003afd00000ebf30b95a40000ebec4e5010000ebee000075f700001d7db1a92e4000ebed80003afb51e90001d7d91c90000ebeb1a92c400075f580001d7d51e90000ebe91c9000075f31a92840001d7c8000075f10e50000ebe200003af842f40001d7bc674dd2a519

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c308 : Closed s308 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet308 s308 (by decide +kernel)

private def packet224 : Nat := 0x75efe0001d7bf42c4000ebdf42e4ec4c20003af7c0001d7be000075ef7031434e5000ebdee0003af7b42e4001d7bd42b4000ebde446400075eec404d50001d7ba000075ee44040003af6c434cd0001d7b6000075ed45540003af644340001d7ac404c50001d7ae0000ebd700003af5b0bd2440003af5428400075ea80001d7a90790000ebd30892c40000ebcc2e4f50001d79e000075e742e40003af342a400075e680001d7990810000ebcb1112640001d790000075e31e9284001d78f800075e3d0bd0003af1d19d0001d78d0f50000ebc5111000075e10a1000075e000001d77ca0485244dd

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c224 : Closed s224 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet224 s224 (by decide +kernel)

private theorem c223 : Closed s223 :=
  splitClosed s223 66 c224 c308

private def packet186 : Nat := 0x1d778000075dd0990000ebba00003aee41640001d76c404810000ebb600003aed41640001d7644040000ebac464910000ebae00003aeb435400075d680001d7591190000ebab1013340000eba4314000075cc3748900001d720000075c482400003adc5a4b9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c186 : Closed s186 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet186 s186 (by decide +kernel)

private theorem c185 : Closed s185 :=
  splitClosed s185 62 c186 c223

private def packet83 : Nat := 0x3adfe0003adfe8000eb7f908900075bfb079144000eb7f00003adfb1f92c4000eb7e80003adf91f90001d6fb24928400075be80001d6f92590000eb7b2491c7238120003adee0001d6f7000075bdb03122400075bd42c400075bd00001d6f3219284000eb7980003ade510d0001d6f11450000eb7717d1c6e90003adde0000eb77422400075bb4264000eb7680003add90510001d6eb0411e40001d6e42840000eb6c1c6b10000eb6e00003adb42a40003adb00000eb6b0bd1c40003ada80000eb690bd000075b30d5284000075ac2c4490000eb5e000075af00001d6bb0692840001d6b41c40000eb541840000eb5000003ad310d14400003acc104b900003ace00000eb342c40000759428400003ac41c400001d5c2e609

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c83 : Closed s83 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet83 s83 (by decide +kernel)

private theorem c82 : Closed s82 :=
  splitClosed s82 58 c83 c185

private def packet67 : Nat := 0x3ab80000757600001d5d44040000eae43a40000756c2e56d00000755155000003a9125000001d3119

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c67 : Closed s67 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet67 s67 (by decide +kernel)

private theorem c66 : Closed s66 :=
  splitClosed s66 54 c67 c82

private def packet1 : Nat := 0x74f800003a7c00000e9ec974d5000074f60003a7b780074f6f6001d3dbd418400e9ede40c40074f6ec086e9000e9edc0003a7b6cba4110003a7b52b10001d3d92790000e9eb0492740000e9e42e4000074ec20625000074ee00001d3b42740000e9d4204000074e419400003a6c2e60900003a6e00000e9b42e4000074d420400003a6419400001d2c125ed0000074a000001d2486400000e8c80599000003a2000001d10000007431f94640000073c5b57d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 17 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 50 c1 c66


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = true)
    (e79 : c 79 = false)
    (e84 : c 84 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    choose_compatible v2 red ⟨by decide, e80⟩
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e79.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    choose_compatible v4 red ⟨by decide, e84⟩
  exact c0 c red blue v5

def endpointCase : OMA.W315Gap112CasesH4R1H1R1.H2 := by
  intro r p74 p77 p80 p79 p84 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 79 (by decide)).symm.trans p79)
    ((hc 84 (by decide)).symm.trans p84)

end Heap57

namespace Heap117

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 117 ≤ i ∧ i < 118 then (0x42 >>> (8*(i-117))) % 256 else
  if 235 ≤ i ∧ i < 237 then (0x4458 >>> (8*(i-235))) % 256 else
  if 471 ≤ i ∧ i < 475 then (0x453b6844 >>> (8*(i-471))) % 256 else
  if 943 ≤ i ∧ i < 951 then (0x46373f577866533b >>> (8*(i-943))) % 256 else
  if 1887 ≤ i ∧ i < 1903 then (0x492f3b57533d7f5b90676b82416b452b >>> (8*(i-1887))) % 256 else
  if 3775 ≤ i ∧ i < 3807 then (0x4a53333f3f3d733b572f407377772b6040185e4484825e563b6b413d3d572f1f >>> (8*(i-3775))) % 256 else
  if 7551 ≤ i ∧ i < 7615 then (0x4c403b3e374d4f414f41496b674d4d4c5b33333d46196c4d87933f4919586b3a38a8205c645240865c3e6a8a527e2c403e626276796667404127533a2d3a8d87 >>> (8*(i-7551))) % 256 else
  if 15103 ≤ i ∧ i < 15231 then (0x4d413d3f3e773c773f573e5753415968534173252b11534c4f4166362358583a672f39663d57497a4c2b25237a7b5364976b393a734019934c4c5266337d4c0f74a8b04a287c6482656b664d4c4a927c57825252647e449d3f86868c104f4f38656b687c68677f62743d3e6768783634395b545b2b3a7966363d3d666b627f6b >>> (8*(i-15103))) % 256 else
  if 30207 ≤ i ∧ i < 30463 then (0x403e3d6b3b60336b4a3f4f2f40577e3739414d6041845b605737373453196b345767566b7d4d212b1f5215774a7f52623f834a667f3b28682f564c2b4a3a72212f33337a452b6740411f7a67333e6c22522519301f2359641f7d5b7d23256893af2f73a4b1988b526b384c191f403a73526640663a68603a1634819740348c7d7c7e6c526c4a386c3074766774847c66667c4f3f57593f5b544a38577a66828452a27c9d39866a9ea68484793090a63f787884949e738300b88c525934342c003737653d655b834f67665b2b8baf5b3d840045677f678386667b685b001f00235757532f5b672f6b666279662f662b863a273a6b287a571f3a575b6b6b620062 >>> (8*(i-30207))) % 256 else
  if 60415 ≤ i ∧ i < 60927 then (0x6b5c3f5b3f5c5c3b3f60685e375b5773563f4f5c736239873a575c6785672d933d4f4a30665367aa4a396b6853777c136b4d3d0f392b6c304a0f2b3465342c64672b5e415c5c5c2687295352292b0f343a773a3c297f5387001f2f644a345c2f4c7b7b6665663462654a653a1a8a5e46117b5c46463a0f3a00008e6526212d32737a2b7a417a6c67492b234960873a234527237f4967662d453a3a46817f4a5d6b341f36253934292b2373b029336687343023907f008686839f6b346697971f4c403f5b5293734cbb3e86b128875866387a7e0f641f1f664c8e5221008400a13a686034523f606b28a1666b683a2c7e00008e007e868e7e007d227600007e97647e874c648246746486387c2c6c6484387b6c846a7462627c5e74627a7b647752528a5773564f827b590064577b3f007a4a417a5353373794847e2b7685230046939d877893a28c4d64465b349486828686788b868b443d2652953daf843b96004979929292ad008759530000000000946b867e463b3d6b000000234f9400003967396768254f5b7d3a386b6b77773e1978524f4f845b1f9784cb3b665dad848c8600006867686800675e787f387a96008400007f9e0036000023000000000b00665b662f662b320000537e006b522f00007e6634670086006800230000000f00523a57000000281f525b266b00192064577f66666a00a673860000000000a4 >>> (8*(i-60415))) % 256 else
  if 120831 ≤ i ∧ i < 121855 then (0x5c54566b5b523d605c4d4d734d4f3460414c7c4c785e4c5b3b30386b5c597d602f40402f572f681d5c5c5c3e938d7b5c3d545c337f646868742366402c2c7fc341532b2b3e39347a3e535b2b6558b74a381d346757744a736b3737603665a27d5b413738497a1678338716387a03247b68871623137d571d4a7b8f2c306b6b6b2f2f2f3a64572d3e3e2f663862833468234d215c293d4c26052b1f345c8b3a52342d734c3c57345c777f935c4a2a8e5c000028152a3e663a2662683a002600005887834d415c62417a2f2f642b7f00580011383b38564a4c64837c4c664c3c2b7b872b8a7b934060252b2636609b3600000000007e005e2c6021006c600000007a27819f6b416593391f6b67815262783a2b2f3a2f672823684c2da336361d952b2b1f7a677a6793655c7f78685823853a34462746787e2ca47d977d457879647a412b2234362c231316162f390b156407237d391d1d7c921d6b2ba55c6b9773187d32535caf5c668b7d00002f642f4d6464976b1f21302c004c6a00832c2323406b4c191f396b7a000085988b98403d193e861962b1bb8b40528686496665862a648164936027a15c287373731e5c6b52a59c933a6683a50000000000002a2a9466652865343a6b3a68232865978711821e2a6074782c933a6b1019000000000000000000000000000000938a00000000007e2b817897000000000000000081007a7b62006b3c6b5c828a5e3464646b5c847a662c6c6c643b5664595c3f7b83326c575c64663e765e8a545e6a9ba539626262877c876600744084626a3f384982a659444c4c844c7a3f4a662f308ba100004c4c00006c0086005779777b00004a843e007a6b86942c7a59373f6687797e9b57853e8d23004c975b95392c000034537b3f564f8152778a9d495352545757466a6736418c4182828a868a948a2c81788a78818aa6468179a6798a0044a69ea8678c0086009fb5a2a28f418f900000000000000059008c879594b4380000810000537800000000000000000000008c738692b6857700406c00773b3e96260000000000007e9400000000000000004f6700000067667a4f8494370073847a0000527423524f7d4f86a366000039282186647a3e860023007c4f7c4f7c3934a378787a1f84871f878c00008f00008b00000000000000000000683e0000780000008300007400008436469c3e0097000000007f00000000000000000000000000000000007800000000000000000000000000362f846827276b673434679d7b000000006a68000000008762000000840000000000862f9b001f00780000002500000000000000860000000000000000000000000057410000000000000000005b6b395b0000621664860000009400005b00660073860000686b9b000000002f00008c62000000000000000000000000 >>> (8*(i-120831))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := choose prefix2 80

private def prefix4 : State := erase prefix3 79

private def prefix5 : State := erase prefix4 84

private def prefix6 : State := choose prefix5 89

private def s0 : State := prefix6

private def s1 : State := choose s0 65

private def s28 : State := erase s0 65

private def s29 : State := choose s28 67

private def s107 : State := erase s28 67

private def s108 : State := choose s107 68

private def s149 : State := erase s107 68

private def s150 : State := choose s149 69

private def s215 : State := erase s149 69

private def packet215 : Nat := 0x76ff80001dbfd1a94013f8000edfe80003b7f91550001dbfb16d3f5385060001dbfa000076fe43e400076fe00001dbf71693d5310001dbf60003b7ed8000edfb50dd00076fd90b90003b7eb1313e40003b7e43c40003b7e00003b7e20000edf8433400076fbc3a5a94052d00076fbe0001dbef43b4000edf74404000edf700003b7db12d3e4001dbed800076fb52090003b7d91ed0001dbeb17d3a40003b7d00000edf317d3c4000edf380003b7cd0e90001dbe50d90001dbe4000076f8c5a4c9000076f70f93f5250000edee00003b7b44940003b7b00000edeb0f93d40001dbd0000076f31d93a4000076ec52521

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c215 : Closed s215 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet215 s215 (by decide +kernel)

private def packet150 : Nat := 0xeddf800076efc0001dbbec2a5010001dbbd0f10003b77a0000edde42a400076eec4e4e10003b7760000eddd43d400076ee44940003b76c404f90003b76e0000eddb43d400076ed46540003b7644c40001dbac564d90001dbae0000edd700003b75b0714940003b7544040001dba43d40000edcc4c4c90003b73e0000edcf45a4001db9e800076e790c90003b73b1016a40003b7345640001db945240000edc44e40001db88000076e116100003b6f1013e4b9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c150 : Closed s150 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet150 s150 (by decide +kernel)

private theorem c149 : Closed s149 :=
  splitClosed s149 69 c150 c215

private def packet108 : Nat := 0x76df80001db7d1990000edbd1590001db7a000076de45d40003b6ec66549000076dc00001db6c405390003b6de0003b6de8000edb792b900076dbb29122400076db48640003b6d47c40001db647240000edac404f9000076d600001db542a40000eda4484000076cc3c4e90000076b0d9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c108 : Closed s108 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet108 s108 (by decide +kernel)

private theorem c107 : Closed s107 :=
  splitClosed s107 68 c108 c149

private def packet29 : Nat := 0xed7e00003b5f42e5a90da0001dafa000076be42a40003b5ec325990000ed7a00003b5e43240001daec2e569000076ba00003b5d00000ed730a93840003b5c80000ed71199000076b7195325590000ed6e00003b5b44040001dad43c40000ed64324000076ac2e5490000ed5e000076af00001dabb0cd5140003b5700000ed5b0914b400076ad80001dab50910000ed59061000076ab0a94540001daa8000076a909100003b530613f400003b4c3c4f90000769e00001da749640000ed348640000ed3000003b4b24976400003b447e400001d9c564e9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c29 : Closed s29 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet29 s29 (by decide +kernel)

private theorem c28 : Closed s28 :=
  splitClosed s28 67 c29 c107

private def packet1 : Nat := 0x767800001d9d0fd0000767600001d9d42740000ece41f40000766c1763d000007651dd00001d9600000765483400003b246a400001d8c6559d00000762000001d8452400000ebc4355d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 65 c1 c28


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = true)
    (e79 : c 79 = false)
    (e84 : c 84 = false)
    (e89 : c 89 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    choose_compatible v2 red ⟨by decide, e80⟩
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e79.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e84.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    choose_compatible v5 red ⟨by decide, e89⟩
  exact c0 c red blue v6

def endpointCase : OMA.W315Gap112CasesH4R1H1R1.H3 := by
  intro r p74 p77 p80 p79 p84 p89 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 79 (by decide)).symm.trans p79)
    ((hc 84 (by decide)).symm.trans p84)
    ((hc 89 (by decide)).symm.trans p89)

end Heap117

namespace Heap237

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 237 ≤ i ∧ i < 238 then (0x53 >>> (8*(i-237))) % 256 else
  if 475 ≤ i ∧ i < 477 then (0x5456 >>> (8*(i-475))) % 256 else
  if 951 ≤ i ∧ i < 955 then (0x56475e66 >>> (8*(i-951))) % 256 else
  if 1903 ≤ i ∧ i < 1911 then (0x5863418458406c38 >>> (8*(i-1903))) % 256 else
  if 3807 ≤ i ∧ i < 3823 then (0x59477b4d4a4f66665c66465c784d4473 >>> (8*(i-3807))) % 256 else
  if 7615 ≤ i ∧ i < 7647 then (0x5c7b4f62666246454d3f3f566b7d466359666a444c664d727b8a433c3a852678 >>> (8*(i-7615))) % 256 else
  if 15231 ≤ i ∧ i < 15295 then (0x5d635d3f676266726c4d466b387a302b56672f62636b62667a784572367a58385d466a44727b46724a664d2343677b8a63547c97347f46834a677a2a1bc07a44 >>> (8*(i-15231))) % 256 else
  if 30463 ≤ i ∧ i < 30591 then (0x60477b4d6073477d634d387252387a8e784f38673843434285936b8a7d7d3a3a596b63783367596b438f7b6263367a367f7b7b7a3038608396626a306032405266464a4336724c7f2f4672543a387a8538665c3d437218677f8e8372977a837b7f8a3c7f448e474d867f7a2a388a8a4a433d83807f58238088b5b5447f8a0000 >>> (8*(i-30463))) % 256 else
  if 60927 ≤ i ∧ i < 61183 then (0x474a627f663f3887666b4f374f6287526b444437855228486a72467d7c96468b7c6b477f85676b7a43936b44477a3c7a7a23a17a527878307a228b4730333252622f667a6b87805e67676b68606b7b812f7f562f5e6266816b66387b7b7d300052457359637d56562992405845807a8f7a6a60967260228d83804638397a36734a7a4a43483f3f7a96967b7f38363f724878364d487f7a7a4847322d78864d7a3a7a4d784d783f38347f78380dbd73808a4a7f368a72788c8a7a82003d818b3867339054368a7a8a2fa66b977b7b6b8b3c788b8a478b3c8a3d868e387f7f00863d28008088807a47006c000036367a00786767678867438a7da1008800000000 >>> (8*(i-60927))) % 256 else
  if 121855 ≤ i ∧ i < 122367 then (0x4d52446b4a4f8362726b4f622a668f526c6773664783437a4362468723687a97372f5c8741332b932a2342721f68423b724d86864d448084688ca05986226727808a734d437f83627a676b8073478093377fa137477926297a7a8e8836908a887c881c7a8543789637787c456c52785274661447996087002f1f4300002f1f325e5e38437a437c8a433f8f807c66529884456b878f874c62006b7b2272527d967f8f8f624a00275660654a366a8f36366866467a287f6b848100928a000000005e987d566378527d6a7a877a608a5836388b997a41675e67871f397f0000000072527a60634a4343604a594a598b7b637f347f4938004092414a000032227d00477a8047483d667a4c6637663734662626488e48843f7b3b4d722e3f97437a904d266c8d865c4881323b7d44843a0000383b458d2c7a49478085182e46818194362c6698347880674398723641833063987f7a726c982c2638a7a7928b81818d7892466c92732a74639796988a85987a00003600368300004300273f00972aa07a002f7a81543647468a96467c8a7c9337465c467b9700818b7a8b465c46792f008a38467b447c962f7854443846832c002a7d3d88833073738100860000000000001400000078348d7f7f470093860000000000000000003a2d3d0000000000808e8a8d83438a4378438a7a498a00003d378a0000007d210000000000000000 >>> (8*(i-121855))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := choose prefix2 80

private def prefix4 : State := erase prefix3 79

private def prefix5 : State := erase prefix4 84

private def prefix6 : State := erase prefix5 89

private def prefix7 : State := choose prefix6 99

private def s0 : State := prefix7

private def s1 : State := choose s0 82

private def s18 : State := erase s0 82

private def packet18 : Nat := 0x777fe0001ddff4374003bbfe8000eeff9189000777fb1094c4000eeff00003bbfb1454657454a000eefee000eefee8003bbfb9115001ddfdb0fd464001ddfd4404000eefe4434001ddfc8000777f10f90003bbf71a94957d0003bbf60000eefd4494000777e46140003bbec465710001ddf60000777d4654000777d00003bbe80000eef9c614f97a4000777c80001ddf10dd0000eef71316256d000777be0001ddef4714000eef746b4000eef700003bbdb1996540003bbd45f40001dde45c40003bbc80000eef1119000077770f97a5610000777600001ddd46640000eee44e40001ddc80000777119500003bb71854655d0000eede00003bb747740001ddb46b40000eed4654000077647a40001dd98000077650dd00003bb111500001dd7131625550000775e00001dd745540000eeb44c40000775449400003ba44040000774800001dd119500000ee720d4654d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c18 : Closed s18 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet18 s18 (by decide +kernel)

private def packet1 : Nat := 0xee7800003b9d16100001dcd16d00000ee515d00001dca00000772445400003b8c3f57500000770000001dbc65555

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 6 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 82 c1 c18


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = true)
    (e79 : c 79 = false)
    (e84 : c 84 = false)
    (e89 : c 89 = false)
    (e99 : c 99 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    choose_compatible v2 red ⟨by decide, e80⟩
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e79.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e84.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    choose_compatible v6 red ⟨by decide, e99⟩
  exact c0 c red blue v7

def endpointCase : OMA.W315Gap112CasesH4R1H1R1H4R1.H1 := by
  intro r p74 p77 p80 p79 p84 p89 p99 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 79 (by decide)).symm.trans p79)
    ((hc 84 (by decide)).symm.trans p84)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 99 (by decide)).symm.trans p99)

end Heap237

namespace Heap477

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 477 ≤ i ∧ i < 478 then (0x28 >>> (8*(i-477))) % 256 else
  if 955 ≤ i ∧ i < 957 then (0x2d59 >>> (8*(i-955))) % 256 else
  if 1911 ≤ i ∧ i < 1915 then (0x32595b60 >>> (8*(i-1911))) % 256 else
  if 3823 ≤ i ∧ i < 3831 then (0x371a5b605c5c686a >>> (8*(i-3823))) % 256 else
  if 7647 ≤ i ∧ i < 7663 then (0x3c3621425c4a5e5e5d665e5e5e6c5e84 >>> (8*(i-7647))) % 256 else
  if 15295 ≤ i ∧ i < 15327 then (0x413a3d5e3633465e5d544637687e6a7f5e566c786a4d76485c78785676577e4a >>> (8*(i-15295))) % 256 else
  if 30591 ≤ i ∧ i < 30655 then (0x3a7d435e595e60743d5e3746529866835e53384342533d485c7b6c48764c577e60524a43785e828268524a936a784a835d6a6c7e7b925e437e847f8e878046a7 >>> (8*(i-30591))) % 256 else
  if 61183 ≤ i ∧ i < 61311 then (0x436081634c5e607460604c4d666a5c395959608c3b48484d568cb85e765859666056445e774c5377485c41373b778e605d6a78567857526c563a46577e8774996356663f4466373784526a48848385446052609d53579848527b848f4c783d826c6a6b6c7448748752569c568e80478e8e4a873a8e7e874a80808c8e4c47577d >>> (8*(i-61183))) % 256 else
  if 122367 ≤ i ∧ i < 122623 then (0x4c305e76856060475e2960875c767852214a5e4a825c5c81685c76808c78659644605b99666a945d3f4f4c3e4c5b44575e368e7ea484603956585c843d5d5c82636653524a4366432a43497733497f3e41536b526b6b3d2533772ba760605e3a6c6a6b6c6c8752577b74487d574c787d4a464684448b37876c1b7d378a00a18e66584a435768474a53665e8c33487f387b765e5e564440837676448d8760989a634a7641544aa64157005233578f416c68686c8460638d4a40418c808578009654526c7f8e785d3e767e47825b87859380805e93745252934f80478e42929278434346377e573e5c007e00398c37473700007f7f944a007d433e3e3a3e85005c >>> (8*(i-122367))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := choose prefix2 80

private def prefix4 : State := erase prefix3 79

private def prefix5 : State := erase prefix4 84

private def prefix6 : State := erase prefix5 89

private def prefix7 : State := erase prefix6 99

private def prefix8 : State := choose prefix7 114

private def s0 : State := prefix8

private def s1 : State := choose s0 39

private def s58 : State := erase s0 39

private def s59 : State := choose s58 44

private def s108 : State := erase s58 44

private def s109 : State := choose s108 49

private def s110 : State := choose s109 25

private def s131 : State := erase s109 25

private def s239 : State := erase s108 49

private def s240 : State := choose s239 54

private def s271 : State := erase s239 54

private def packet271 : Nat := 0xef7ff8003bdffd00d8a91580077bff481400ef7fe8003bdff9091001deffb0495d4001deff4154001deff000077bfb0494b40077bfb8001defed0cd000ef7f50c900077bf90b50003bdfb0bd42400077bf0001defce00077bf34a94003bdf94824001defc40d4000ef7dc7557d3951549e001defbe000ef7df0003bdf7b1d9a84003bdf749c403bdf77800ef7ddd2790077beed271003bdf75269001defb9259000ef7db2498c4001defb000077beb17d8440077beb8001defad16d000ef7d516900077be915d0003bdf317d8040003bdec7c501000ef7be0003bdef4934001def74814000ef7b45d4003bded8000ef7b509500077bd908d0003bdeb0a14b4000ef7a80003bde917d0001def31754240003bde00000ef77175394ed

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c271 : Closed s271 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet271 s271 (by decide +kernel)

private def packet240 : Nat := 0xef7780003bddd081000ef7760003bddd4554001deee4464000ef76c4957d0001deec000077bac5f56100077bae0001deeb4034000ef75481400077ba44b40003bdcc5d4f10000ef7200003bdc45f40001dedc5d4d5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c240 : Closed s240 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet240 s240 (by decide +kernel)

private theorem c239 : Closed s239 :=
  splitClosed s239 54 c240 c271

private def packet131 : Nat := 0x3bdbfe000ef6ff46540077b7f45d4003bdbf45557dc2e01dedfbe0077b7ef45f72381203bdbf7a00ef6fde41c4077b7eec1a6e901dedfba0077b7ee48a403bdbf6c896b1003bdbf5279001dedf9209000ef6fb0115140ef6fbf803bdbefd09101dedf7d03100ef6fbd021c8e0480ef6fbd803bdbef508901dedf7907100ef6fbb061ba4077b7dd801dedf7509900ef6fb90910077b7db089ac400ef6fb0003bdbeb0a99e4003bdbe482400ef6f98003bdbe5099001dedf1091000ef6f70890450d0003bdbc0000ef6ec5f56100077b7600077b768001dedd9171000ef6eb14d5b4000ef6e45a400077b6c584f10003bdb60000ef6d4654000ef6d00003bdb31a55f400077b600001ded722d5d4d50003bdae0000ef6b43e400077b543a40003bda43640001decc32481

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c131 : Closed s131 :=
  validatesPacked_sound (check 218) (check_sound 218) 15 packet131 s131 (by decide +kernel)

private def packet110 : Nat := 0x1decf800077b3d1950003bd9d1750001decd1550003bd9a0000ef6648d400077b2c8b5450001deca000077b24b740003bd8c9751500003bd7105

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c110 : Closed s110 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet110 s110 (by decide +kernel)

private theorem c109 : Closed s109 :=
  splitClosed s109 25 c110 c131

private theorem c108 : Closed s108 :=
  splitClosed s108 49 c109 c239

private def packet59 : Nat := 0x1debf800077afd1910003bd7d189001debee00077afb4694003bd7d4554001debe4514003bd7c8000ef5f11d500077af71a56557d00077af60001debd4464000ef5e452400077aec55575000077ad17100077ade0001deb741b4000ef5b4294000ef5b00003bd6b1097640003bd643740001deac5356d00001de916900001de800000779c5f561

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c59 : Closed s59 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet59 s59 (by decide +kernel)

private theorem c58 : Closed s58 :=
  splitClosed s58 44 c59 c108

private def packet1 : Nat := 0xef3f8000ef3fa0003bcfe4564001de7ec555950001de7d189000779f60001de7d4464000ef3e4494000ef3e00003bcf71095557d000779ee0001de7b4474000ef3d4564000779e46540003bcec515750000ef3a00003bce44940001de6c555710001de6e0000779b48340003bcd47740001de646b40001de60000077971dd6556d00003bca00000ef245d40000778c5b56900000ef0000003bbc5f561

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 39 c1 c58


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = true)
    (e79 : c 79 = false)
    (e84 : c 84 = false)
    (e89 : c 89 = false)
    (e99 : c 99 = false)
    (e114 : c 114 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    choose_compatible v2 red ⟨by decide, e80⟩
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e79.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e84.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e99.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    choose_compatible v7 red ⟨by decide, e114⟩
  exact c0 c red blue v8

def endpointCase : OMA.W315Gap112CasesH4R1H1R1H4R1.H2 := by
  intro r p74 p77 p80 p79 p84 p89 p99 p114 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 79 (by decide)).symm.trans p79)
    ((hc 84 (by decide)).symm.trans p84)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 99 (by decide)).symm.trans p99)
    ((hc 114 (by decide)).symm.trans p114)

end Heap477

namespace Heap957

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 957 ≤ i ∧ i < 958 then (0x2d >>> (8*(i-957))) % 256 else
  if 1915 ≤ i ∧ i < 1917 then (0x3253 >>> (8*(i-1915))) % 256 else
  if 3831 ≤ i ∧ i < 3835 then (0x37055767 >>> (8*(i-3831))) % 256 else
  if 7663 ≤ i ∧ i < 7671 then (0x41600f0f5b387c5e >>> (8*(i-7663))) % 256 else
  if 15327 ≤ i ∧ i < 15343 then (0x3c545e5719191923775c46378a5c5857 >>> (8*(i-15327))) % 256 else
  if 30655 ≤ i ∧ i < 30687 then (0x7d7d562f5c67779323212337232f377d67434a4a5b474959595e68685466668d >>> (8*(i-30655))) % 256 else
  if 61311 ≤ i ∧ i < 61375 then (0x876887605863336b586659935b669b4a377d2f37377d4148377d3d114148875e63593b6059604226234a523e45602f46985e5c5763566b564c72728d7a4c4346 >>> (8*(i-61311))) % 256 else
  if 122623 ≤ i ∧ i < 122751 then (0x238c5e5b23605e575c4d4f4d344a6360566768598a778787635c5c4a7b663a40416087633d2341484142875e7d6b4c6741608763333723337d6b42679b2e667b6b545e33475e5e664148686b485e3a371c775c3b3c603c4347135e843b634a563d366677687b5c7b65564a659797004300665b5b7a8d85463c4c4672454c4ca7 >>> (8*(i-122623))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := choose prefix2 80

private def prefix4 : State := erase prefix3 79

private def prefix5 : State := erase prefix4 84

private def prefix6 : State := erase prefix5 89

private def prefix7 : State := erase prefix6 99

private def prefix8 : State := erase prefix7 114

private def prefix9 : State := choose prefix8 119

private def s0 : State := prefix9

private def s1 : State := choose s0 44

private def s70 : State := erase s0 44

private def s71 : State := choose s70 49

private def s72 : State := choose s71 4

private def s168 : State := erase s71 4

private def s169 : State := choose s168 14

private def s222 : State := erase s168 14

private def s223 : State := choose s222 24

private def s291 : State := erase s222 24

private def s386 : State := erase s70 49

private def s387 : State := choose s386 54

private def s404 : State := erase s386 54

private def s405 : State := choose s404 64

private def s443 : State := erase s404 64

private def s444 : State := choose s443 59

private def s506 : State := erase s443 59

private def packet506 : Nat := 0xefbffe003befff4b8401df7ff48b6ba88a0077dffc001df7fec8b691001df7fd26918a04803beffb800efbfed2e10077dff522da4a18803beffa800efbfe90a10077dff30859a401df7fc80077dff1291003beff726918439003beff6000efbfd41c66a83a003beff4000efbfcc9a461000efbfb0390440077dfd8001df7f52b9001df7f400077dfcc76691000efbf80003befdc0f6692240077dfb8001df7ed2e1000efbf5269000efbf40003befcc064890003befb22d864000efbe80003bef91750001df7b19d7c5154b2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c506 : Closed s506 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet506 s506 (by decide +kernel)

private def packet444 : Nat := 0x1df7bfe0077deff4a9403bef7f48b401df7bf4136ba88a01df7bf60077defd4a9403bef7e48b401df7bec13691001df7bd26918a04800efbde8003bef792690077def2001df7bc4a4400efbddc9a4610e400efbdd8003bef750719aa0e800efbdd0003bef732691840077dee0001df7b72690e411001df7b600077ded4ae40077ded0001df7b31d9a44001df7ac9a4890003bef40001df7a000077de71595f6190001df78000077ddc5f5f1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c444 : Closed s444 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet444 s444 (by decide +kernel)

private theorem c443 : Closed s443 :=
  splitClosed s443 59 c444 c506

private def packet405 : Nat := 0x3beefe000efbbf44357c54e0077ddfa001df77e462400efbbec52575000efbbd17100077ddd16900077ddc0001df76c4256d000efbb60003beed41b4001df7640d4000efbac4c55d0000efb915500077dce0001df734284000efb9433400077dc43240003bedc2e54d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c405 : Closed s405 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet405 s405 (by decide +kernel)

private theorem c404 : Closed s404 :=
  splitClosed s404 64 c405 c443

private def packet387 : Nat := 0x3bed80000efb516d0003bed60001df6b000077dab08189400077da45840003becc66575000077d800001df5c5657d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c387 : Closed s387 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet387 s387 (by decide +kernel)

private theorem c386 : Closed s386 :=
  splitClosed s386 54 c387 c404

private def packet291 : Nat := 0x1df5ff80077d7fd19900efaffa003bebfe41b401df5fec145890077d7fa001df5fe424400efafec1e559000efafd13986a04800efafd8003bebf517d001df5f9175000efafb16d7c400efafb8003bebed119003bebec000efafac0c4f5000efaf90ad00077d7b065404003bebd8000efaf515d00077d791550003bebb17d36403bebbf800efaefd1e90077d77d1e1b8a2c803bebbe800efaef91ed0077d77b1e9ae401df5de80077d7791e1003bebbb1d9a440077d770001df5db12d9a4003bebb0000efaeb26936400efaeb8003bebad0e90077d75a001df5d6414400efaeac114b5001df5d400077d74c1b481000efae80003beb9c20419864000efae00003beb71897c489

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c291 : Closed s291 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet291 s291 (by decide +kernel)

private def packet223 : Nat := 0x1df5bfe0077d6ff443403beb7f435401df5bf427400efadf4196eb81200efadf6003beb7d435401df5be427400efadec196b1001df5bc00077d6ec5359900077d6d161003beb6e001df5b700077d6db0152240077d6d41e4003beb641c4001df5ac1a4f100efad7e003beb5f4a4401df5af49a401df5af00077d6bb0b58640077d6b47c4003beb54404001df5a4364003beb48000efad10b500077d67019224b9000eface0003beb34324001df5942e4000efac440400077d5c36481

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c223 : Closed s223 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet223 s223 (by decide +kernel)

private theorem c222 : Closed s222 :=
  splitClosed s222 24 c223 c291

private def packet169 : Nat := 0xefabf8003beafd199a4a18800efabf0003beafb0859a40077d5f0001df57b085864001df5747c4003beae8000efab90ad00077d5b06540400077d543640077d578001df55d2b9000efaad29100077d552690003bea92190001df531f122401df53f80077d4fd0b9003bea7d0a1aea2280077d4f4a44003bea749a4001df534864000efa947c400077d444040003be9c36461

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c169 : Closed s169 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet169 s169 (by decide +kernel)

private theorem c168 : Closed s168 :=
  splitClosed s168 14 c169 c222

private def packet72 : Nat := 0x1df4fe00077d3f42e66a83a001df4fc00077d3ec32619000efa7c0003be9ec5b5f1001df4f600077d3d43d4003be9e42b4001df4ec195010001df4d0d9003be9be00efa6fb803be9bed0b901df4df50a100efa6f90990077d37b091ae403be9bd800efa6f50a10077d379099003be9bb091a440077d370001df4db0b99a4001df4d4364001df4d000077d3301986400077d2c7c489000efa5e0003be974364001df4b4284003be968000efa5909100077d2b06932400077d243c4001df49800077d250f50003be910890001df470412e46100077d1e0001df474864000efa347c400077d144040003be84364001df43800077d0d2910003be852690001df412190000ef9f1f122439

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c72 : Closed s72 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet72 s72 (by decide +kernel)

private theorem c71 : Closed s71 :=
  splitClosed s71 4 c72 c168

private theorem c70 : Closed s70 :=
  splitClosed s70 49 c71 c386

private def packet1 : Nat := 0xef9f8003be7ee000ef9fb45c40077cfd45b4003be7e4584001df3ec575a9001df3ee00077cfb42240077cfb0001df3eb0891b4001df3e4144000ef9ec535890003be7a0000ef9e45d400077cec585990000ef9c00003be6c425d9000077cc00001df2c5b5690003be5e0000ef9741b4000ef9700003be5b1d92240003be545a40003be500000ef931194540003be480000ef91121000077c70d9375590001df1e000077c749740003be345840001df148940000ef847b4000077bc66549

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 44 c1 c70


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = true)
    (e79 : c 79 = false)
    (e84 : c 84 = false)
    (e89 : c 89 = false)
    (e99 : c 99 = false)
    (e114 : c 114 = false)
    (e119 : c 119 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    choose_compatible v2 red ⟨by decide, e80⟩
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e79.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e84.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e99.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e114.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    choose_compatible v8 red ⟨by decide, e119⟩
  exact c0 c red blue v9

def endpointCase : OMA.W315Gap112CasesH4R1H1R1H4R1.H3 := by
  intro r p74 p77 p80 p79 p84 p89 p99 p114 p119 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 79 (by decide)).symm.trans p79)
    ((hc 84 (by decide)).symm.trans p84)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 99 (by decide)).symm.trans p99)
    ((hc 114 (by decide)).symm.trans p114)
    ((hc 119 (by decide)).symm.trans p119)

end Heap957

namespace Heap958

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 958 ≤ i ∧ i < 959 then (0x7d >>> (8*(i-958))) % 256 else
  if 1917 ≤ i ∧ i < 1919 then (0x8232 >>> (8*(i-1917))) % 256 else
  if 3835 ≤ i ∧ i < 3839 then (0x87373759 >>> (8*(i-3835))) % 256 else
  if 7671 ≤ i ∧ i < 7679 then (0x413c415c3c5e5b60 >>> (8*(i-7671))) % 256 else
  if 15343 ≤ i ∧ i < 15359 then (0x379b41683c5b4c59415e60535c636657 >>> (8*(i-15343))) % 256 else
  if 30687 ≤ i ∧ i < 30719 then (0x2d4aa56274546a5787875c3f485e3d425e5b6057625b576c5e4f7b5c5e575b46 >>> (8*(i-30687))) % 256 else
  if 61375 ≤ i ∧ i < 61439 then (0x239b4760af536b5b84635d4f72607b7e2d742d685d4f4f6b565e62687c634a666057634f634c4760665b634d6359587f6057536372686272626c5368475c5e2b >>> (8*(i-61375))) % 256 else
  if 122751 ≤ i ∧ i < 122879 then (0x19afa5534d605e83b95d5b4474605d7e8c57607e606b635c746b5c6b7e887b5e239b6854239b74575e433f54675c5c725e68626c66596c66837266874c625d40624c4760604f3f7b6262796b637f6c7e6357597b574648415b5c60935c72578a6257536057666b627e606a7e4d7a7b8f687b7257477f5c93467f4d724c4a3793 >>> (8*(i-122751))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := choose prefix2 80

private def prefix4 : State := erase prefix3 79

private def prefix5 : State := erase prefix4 84

private def prefix6 : State := erase prefix5 89

private def prefix7 : State := erase prefix6 99

private def prefix8 : State := erase prefix7 114

private def prefix9 : State := erase prefix8 119

private def s0 : State := prefix9

private def s1 : State := choose s0 124

private def s2 : State := choose s1 49

private def s55 : State := erase s1 49

private def s166 : State := erase s0 124

private def s167 : State := choose s166 129

private def s168 : State := choose s167 54

private def s189 : State := erase s167 54

private def s190 : State := choose s189 64

private def s221 : State := erase s189 64

private def s222 : State := choose s221 59

private def s326 : State := erase s221 59

private def s420 : State := erase s166 129

private def s421 : State := choose s420 134

private def s485 : State := erase s420 134

private def s486 : State := choose s485 139

private def s487 : State := choose s486 64

private def s549 : State := erase s486 64

private def packet549 : Nat := 0xeffff8003bfffd1a9001dfffd189a4a1880077fff0001dfffb0dd9a43a812001dfffa00077ffe42e66a83a0077ffe6001dfff9424400efffc420692862001dfff72690e411003bffee000efffb42e40077ffd4286ba88a0077ffd601dfff5b8077ffd6d2bd03bffeb528501dfff5921500efffab0c52e400efffa42a40077ffcc2869100077ffb26918400efff78003bffdd10d001dffed0ddb8a2c80077ffb0001dffeb0dda44001dffe49a4003bffc8000efff110d00077ff70ddae4890077ff7e001dffdf446400effef44340077ff743770a8da003bffba000effee44340077ff6c376e1001dffda00077ff643c4003bffac386b9000effea0003bffa4384001dffcc326910001dffb2692c4000effd80003bff51310001dff91190000effb12536515502

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c549 : Closed s549 :=
  validatesPacked_sound (check 218) (check_sound 218) 15 packet549 s549 (by decide +kernel)

private def packet487 : Nat := 0x77fde000effbd8003bfef5279003bfef4000effbcc29671000effbb259c240077fdd8001dff75239000effb923100077fdb229b840077fdb8001dff6d201000effb51e900077fd91890003bfeb171ae401dff5f80077fd7d175003bfebd171001dff5d16d000effad15d00077fd514d00077fd40001dff4c365690001dff3149a440077fcf8001dff3d089000eff9d065979348001dff348e4000eff9473400077fc46a40003bfdc61669

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c487 : Closed s487 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet487 s487 (by decide +kernel)

private theorem c486 : Closed s486 :=
  splitClosed s486 64 c487 c549

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c485 : Closed s485 :=
  forceClosed s485 74 5 139 (by decide +kernel) c486

private def packet421 : Nat := 0x77fbe0001dfef45f4000eff748b4001dfee800077fb90950003bfdb15983400077fb00001dfeb189735154ee001dfebe00077faf45b40077faf0001dfebb189574001dfeb45540077fad8001dfeb5199000eff5918900077fab1195f400077fa45c4003bfd38000eff4d10900077fa50f90003bfd11890001dfe71395350100077f9e0003bfcf0000eff3b1855f4000eff34734000eff300003bfcb1a97140003bfc46940003bfc00000efef159674ed

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c421 : Closed s421 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet421 s421 (by decide +kernel)

private theorem c420 : Closed s420 :=
  splitClosed s420 134 c421 c485

private def packet326 : Nat := 0x77f7fe001dfdff4286ba88a01dfdff60077f7fd42e403bfbfe42a401dfdfec28691003bfbfc000efefec2a66918a0480efefef803bfbfbd0dd01dfdfdd09d00efefed05d01dfdfda0077f7f6412403bfbfac0c43da4a18803bfbfa800efefe90a10077f7f30859a401dfdfc801dfdfca0077f7f248b403bfbf8c31691003bfbf726918439003bfbf6000efefd42e66a83a0077f7ea001dfdfa4a4400efefcc9a461001dfdf800077f7dc9a439044003bfbe8000efef929100077f7b2692240077f7b8001dfded2e1003bfbda000efef643c40077f7ac386b9001dfdea00077f7a4384003bfbcc32691000efef20003bfbc4384001dfddc326692c40003bfb4865154da

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c326 : Closed s326 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet326 s326 (by decide +kernel)

private def packet222 : Nat := 0xefedfe003bfb7f42e401dfdbf4286ba88a3bfb7efe0efedfbf42e477f6fdf42a43bfb7ef42875bc12077f6fdd2e1077f6fdc01dfdbf6c0f6a501dfdbf522d00efedf90c50077f6fb04da440077f6f49a46281203bfb7be00efedef4374077f6f7427403bfb7b417401dfdbd40f692862003bfb792690077f6f200efede5803bfb7952a501dfdbc922d00efede30c5a4400efeddc9a4610e400efedd8003bfb750919aa0e801dfdba80077f6e9291003bfb7326918400efedc8003bfb71081a4a1880077f6dc9a4390440077f6d8001dfdb52b9000efed929100077f6b26922400efed78003bfb5d145c2a36800efed70003bfb5b1e9b84003bfb54ae400efed58003bfb550e9001dfda90e1000efed30c9a44000efecc9a4b10000efeb219

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c222 : Closed s222 :=
  validatesPacked_sound (check 218) (check_sound 218) 18 packet222 s222 (by decide +kernel)

private theorem c221 : Closed s221 :=
  splitClosed s221 59 c222 c326

private def packet190 : Nat := 0x3bfaf8000efebd14d00077f5d1490003bfad17500077f5a0001dfd64124000efeac4257100077f560001dfd54424000efea43e400077f4c4e56d00077f4e0001dfd342e4000efe9466400077f444e40003bf9c3e569

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c190 : Closed s190 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet190 s190 (by decide +kernel)

private theorem c189 : Closed s189 :=
  splitClosed s189 64 c190 c221

private def packet168 : Nat := 0x77f380001dfcd1550000efe511d000077f112d00077f1e0001dfc742e4001dfc7000077f1b06582400077f147b40003bf843c40001dfbc5856d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c168 : Closed s168 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet168 s168 (by decide +kernel)

private theorem c167 : Closed s167 :=
  splitClosed s167 54 c168 c189

private theorem c166 : Closed s166 :=
  splitClosed s166 129 c167 c420

private def packet55 : Nat := 0x77eff8001dfbfd189000efdfd16900077efd1610003bf7d185001dfbee00077efb4784003bf7d4394001dfbe4274000efdec4b57d0003bf7a0000efde446400077eec56575455318003bf778000efddd16d00077eed15d0003bf7517d001dfbae00077eeb42a40077eeb0001dfbab0fd184001dfba4124000efdcc4e589000efdce0003bf7341e4001dfb94164000efdc43e400077edc4e569404000efdb80003bf6d1850003bf6c0000efdac61589001dfb5e00077ed740c64e49e001dfb5c00077ed6c934e5000efdac0003bf6ac3949d0003bf691e10001dfb312d5f400077ec80001dfb11190000efd71595d4ed0003bf5e0000efd7462400077eb46540003bf546140003bf500000efd31695f400077e980001dfa51890003bf4a0000efd245f400077e8c58559000077e71495d4d9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c55 : Closed s55 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet55 s55 (by decide +kernel)

private def packet2 : Nat := 0x1df9f8000efcfc0003bf3ec5358900077e7c0001df9ec53585000efcf60003bf3d4464001df9e43e4001df9e000077e770615657d0003bf3a0000efce452400077e6c56575001df9be00077e6f4624003bf374424001df9b43e4000efcd456400077e645240003bf2c4e56d0001df96000077e547140003bf247a40001df8c62569000077e200001df846540000efbc5f561

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c2 : Closed s2 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet2 s2 (by decide +kernel)

private theorem c1 : Closed s1 :=
  splitClosed s1 49 c2 c55

private theorem c0 : Closed s0 :=
  splitClosed s0 124 c1 c166


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = true)
    (e79 : c 79 = false)
    (e84 : c 84 = false)
    (e89 : c 89 = false)
    (e99 : c 99 = false)
    (e114 : c 114 = false)
    (e119 : c 119 = false)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    choose_compatible v2 red ⟨by decide, e80⟩
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e79.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e84.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e99.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e114.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e119.symm.trans hp.2))
  exact c0 c red blue v9

def endpointCase : OMA.W315Gap112CasesH4R1H1R1H4R1.H4 := by
  intro r p74 p77 p80 p79 p84 p89 p99 p114 p119 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 79 (by decide)).symm.trans p79)
    ((hc 84 (by decide)).symm.trans p84)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 99 (by decide)).symm.trans p99)
    ((hc 114 (by decide)).symm.trans p114)
    ((hc 119 (by decide)).symm.trans p119)

end Heap958

namespace Heap59

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 59 ≤ i ∧ i < 60 then (0x35 >>> (8*(i-59))) % 256 else
  if 119 ≤ i ∧ i < 121 then (0x3939 >>> (8*(i-119))) % 256 else
  if 239 ≤ i ∧ i < 243 then (0x3d3d3d41 >>> (8*(i-239))) % 256 else
  if 479 ≤ i ∧ i < 487 then (0x3f3f3f4d3f3f5f4f >>> (8*(i-479))) % 256 else
  if 959 ≤ i ∧ i < 975 then (0x4531454d41574f6345414f4f7d435b5b >>> (8*(i-959))) % 256 else
  if 1919 ≤ i ∧ i < 1951 then (0x413441535d5f5373434f4d5f5b3e4f4f4143554f5b635b9191574f465f4c4c63 >>> (8*(i-1919))) % 256 else
  if 3839 ≤ i ∧ i < 3903 then (0x435d382f458d594c634f53434f437d934f505f8d4f65504643503219677b3f91435d4f5f5f7b555b43527b434d72237b9b574d50454514335d46467b56627b89 >>> (8*(i-3839))) % 256 else
  if 7679 ≤ i ∧ i < 7807 then (0x4d5d635b3a432b654d38634f554a5b3e7b4f533e4f7f23935b50615f91636361575f4a5f5b46635b5941832b4629523a455f465f2c42324c732b816227b173834f2d4f5b577b500f7d4393b15b7b4c7b4d5f46275d414d415f63805f5a83996219194f5043671f433f1f46562352291100435243503f8d561f835a7b68688fa7 >>> (8*(i-7679))) % 256 else
  if 15359 ≤ i ∧ i < 15615 then (0x5533315f7b4f5f773c43532927294253558132557b6c5b34572f465b334a4a63814f5f7a437f445f5d23675a53618d24452944735c465e9323995364818f656445467342444657605d77523e7b5b77685b8d50631f4f133a323e684f4a432560005f5d4a48443f8d50504c5f144240320089642300730050338fbf7d3285ab32574055575f63432f5f1f6b9146575c8d91575b938148998b5f529325656263005f335d634a434346335f91c3259b5f30468f677d43ab7d430025635a83775a50434f234f4d7bab5b0061636325444029445b460033338d7c2845624f5b171d300000637f45431933433f2f422f3f68657b7b636358666b8c5f8330c3009b5a5a >>> (8*(i-15359))) % 256 else
  if 30719 ≤ i ∧ i < 31231 then (0x5d3e2f574d574f33814f5f36438d2f523e2d4f3e57402f5f29532c5760834f4f59579955342e6123815b825b5f6b365b5b2f44444842436a6546486a2c1d5e644f335362674366735b5f5f46537e504323232932775c5c3e27175c9399ab5c7e5f5f17174532913666464a20612c8d2d1f5abd77675a32669153b3a1145c9c88635f5033914d453e38467c7d4f2959764d432f7b4543742b815b295c85566a6b43507b5f3e297b4c4fab4c63324c40414d73444f3e4f43463a4344291726657e0000002361234450444432747729935a2856424317625633305f4c335073001f000000007d930011000030b10000911d6732645a647d730b0000b1b18f5c3e34335544555f5763505b637b5b5f5f774c6723317b835f4113644f4f298d8dab93af575b5045938f729983461b81658c790013347b8b5b1b5b1f635a3e6b5a000000338f1f617f5d525d436163445f5f6c00819b43194d43430041237a008f363e4a5cab637b0023646000657b8f8f464600002e2e0000624d62000000004d5a841364577a4343574643678d9d7b3eab430000008f3f1f003f1944423a3a63ab2800525746002800002e7e5b81000000000a52527c42a27c178d07077e1726290e000000002f131f9d4300256017331a30765f771d5f191026288f2f6b000000008d5c8d5c7b89646683006b6b005a827e6a1f77840000919d00007a005c787a50 >>> (8*(i-30719))) % 256 else
  if 61439 ≤ i ∧ i < 62463 then (0x2944325757576355556363335744794c5f3353295b4c305b537f33931f8f4844322f2f53572b4d565f31311f3155555c2d435f421a414f9b4c578d4f5f73645f61579350636573733a2f29655f652f739398556a985b4f5e532b504c325c4c684550175f3e1d5c5b505b2e43465f72726a464a7f445a725026462457654666825343534f5b7f5b41274d535284739b8d5f777f4c46434a3e504362525a644c1400774a7f17732e73735c667d5d4634581f731f3e165e8d7eabab0f7e0f2d7a724a4423231d4abf485a5a2e525a3432427a634280447d162c5c4664507273720fab3253787b637b507b0061645a8052838fbda19fcb919fbd008f0000b13200ad672f2f235f402b63193e50834656502b2c45525f6179592977295b917c8d7e7e0063637f508f8d84483a4829984319037e5b62684c565656af6b42665f6b507e2b5f4629937d234346291d918d5b5b342b5a633240287b4c2e3a3a288a00735e441f7d4d4a253a6776465b00462c42662860001460722e3879792e2e500b933e0000000000000b930077467f384614935f5d385f8f5f988048231d91294361481443a47b434342911b7b0000840062002e45501717731b1d0ab100820000000000000000000000000000000000000000000000004c009b5c0000000000c92c9b3e00005e003e00485a9373995a9319320000000000008800a75c983f3c00004c2f6350333e55917b50637b4f5d465f5b4363814600c3565c63337f8d1f52525561002f31656500407f23414c6b8d0b61574f5d5c61911f6029932993a181ab485b2d5b504d5c324357138d468b5c48a9ab8b8b4f4d79685fbd9d5b488a935bab0000254c4646936800005f467f341bb15c25008f000026268f6a5c00000000000000639364483e8f636363414c5c465e4327634163275d00827741005a00005c00006c7f9162338f5a9b435a6262136200004813835a668800007a1f0f00368f4c1e4a638b938d52779100005a645a8f000000007b468ba79f9993610061522c000000004d183600000000000050007c00a700000000000000000000840b0000283f50613f50227b4f50134663503e503f5d3f3f5d43c5d9935b4433437b4261000000000000467b4c4c133f00002f527f3300003e4c0060001f614400440abf000000630044442500000000000000002817798156278d7e00000000000000008d594f4f1d1c003a5048be28368d00006345035603121034142e61482828262600000000000000004c1f4a337b7b958c0030000000002200003f2f7f006028175e93778d2643000033331c6526222f07005683566b19681900000000000000005a3a6b508f6b45827faf271366c3745a7b8100000000000000008c00003f000072ab005a8852000000000000526c00b700000000000000005613505000130013 >>> (8*(i-61439))) % 256 else
  if 122879 ≤ i ∧ i < 124927 then (0x5f613e46405c7b65536563557b4f323e59577b337b5f79467f5553338d2d4a1d5b4c5f5f5b772f6b532f466b3c3e565c637f8f33294c773350299f4a5e5e005e2f403165315a5f435f2b27414a2b60836b2329651658312f27835f835757162231534f57436b386b2041534f5365433e6a415f3ea153537b5773836248673c6c2d297b5f7b484c327b7333917d837b802f4d3e3e244f794f57438d1317836a805f5b6c5b4f62682f144f4f5c4d344c5c004625462c3434342b6b6b2842625c6b5f5f4a1d1d504665501d0b483e4873484442425260577b2c52607d9360617e61791f5e1a44008b7d005e326a6861482c1a7a5e80005f5f7f00003c835e4680005b5f891d677f53737777915a5a68731b4d4d5364935c4a3e5c6241658f118543002b272341414a634a61464a443e986c5c485c428268435f64426c7a4253233300007ba30046733e0b329189283e839e7b5a5d915a5a8d79583e3c2d5c2c402e3e3e2929823e5c4f324f46728b737274b75c5c5c78c37a9b723848727c725e8d44644a1d17440b435f48485f9307433873830000003c737f5c233243346629004f325a25445088252c2574252c8064736a664a2d727a46227e2e8b6464c2422e505028286164504f63ab7b4f8b8f2c6500b1000066935c8380483a660000001f53a1618800008b4f918b85bd0065008400003a0000000000ad00283a00000062932b273c00672f3132455b4523566c569b4d46293e5b33813e63297c32362e2f5f59485f285f57332b7e8d7d745f1d57175b269179237d60448d936172841b8900001f2b2f2b1f334c349f4689507a684343001f442b5b93765c2b222a7f0d0e5a5f835f5c79849183834c8f5a7446766b7b834c62627a64361f503a2f005a8a258d4429487441467d5b236046af2b612e741746327c73325b5b6268505c3e6219b1634c007d2b4f64642e63a7620028260000738a672e3600000000001b000000009126914a444f323a2f00176500002c600065001d0000002b38980000000000002b000000008f002b740000000017934372430000000000720000000017880000000000000000000000000f388b7e00008f99450038445052521a6c6c8d46003f3a232c5f5a7e7423563f5f5d568144291d5d009199a48f8f3f89436c443f005f1b345c2e5f7a4c3c335f453f985f5073000000000000292900005a000000002082171730333a1b0064627a292e2e0c73888d00001f5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003200009662623f000000000000000000001b0000003268000000000000840000004000000000003248008800859faf0000000007642364000000000000000000000000009b00009888843f8873000000000000000000006763818f7d401f423c4c5f659b7b574c465757465d4f5066815f5067554c293a1f7b7b2f4c33433300005b2f240b108933132f4c8f33339350435e443444408f8d0000006b6b139300232f5f00003e91776413619b4c563a44a9a96b1f1f5c83009361237b7f565638779b5660935c8f7a1b7a7aab56ab48817c9360c3467a56435a195b4f7b324f45634a464a1f404246af31936b4c4432778d925b337e91819f337f5b433366a75072725b3e575c65959da983795e4c7c8495997d6a6a8c00000000003363339f6b5c4c7a8f466aa7000000006033507a46b122261f4c008b6228285a0000001700000000007b0064006a685a0000000000000000000000000000000000480048009b3e5a0000004a001e774a1f00640f467a0f4613337e0027426100780000776c2233257b0000002a61005d772a0000827b000000005d00000000001f4300642383647f004c7f5c4c484d621350004c009b2a0f037f2a0f00000000811382a700a164005a1f7e7600000000008d335c44000000008f8d0000001f88ab18130b170f0f7d934c460000937d5a000000000000008f3252660000000000000000008b7d0025636caf6065614a43008b6aa90000008b42000000000000000000000000630048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050454d78565977635b3f5b17466b8d574646575b45505900643e1f4033641300505b001f1f000045834650c995d1ab5b85a34442006b4f4fa09343446168560000000000000000000000004a1750500000625a3f3a8f5200000000403c00002333234c000000004a4c4a4a000000580000006300001f00000061003a07ab56000000000000005e0000000000250707000000000000000000000000000000000000005a818d7a7f817a0000637a74180000000000000000000000000000000079453a8d455657290e6124000000000f000050004f4f1fb6385d7984000000005d17300f0000729300001c9300b52e5618283018000000000026268d007200000000000000000000000000000000000000247f4c0000009d30344c260f3382930000363600000000000000002679000000000000008b28930000000000001400775a77786a68000728601f5e000000002368101912938d8d250068260000000000000000006b000000139f9f130000000000000000000000000000000000000000003600000000000026833f684000320000799200000030007e817f00003e7e008a008000000000000000000000000000000000008d0000000066000000000000003f7a0000003200005a6c0000000000000000000000009d9d00000000000000000000000000000000000000000000000000ab000000000000004600000000 >>> (8*(i-122879))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := choose prefix4 32

private def s0 : State := prefix5

private def s1 : State := choose s0 52

private def s60 : State := erase s0 52

private def s61 : State := choose s60 56

private def s124 : State := erase s60 56

private def s125 : State := choose s124 60

private def s158 : State := erase s124 60

private def s159 : State := choose s158 62

private def s242 : State := erase s158 62

private def s243 : State := choose s242 68

private def s313 : State := erase s242 68

private def packet313 : Nat := 0x3cff80000f3fd171000079fd151322309388d20000f3fa00003cfe42e40001e7ec325310003cfde0003cfde8000f3f7915900079fbb0c9584000f3f700003cfdb1595440003cfd44c40003cfd00000f3f3159304000f3f380003cfcd1f90001e7e51590000f3f11390001e7e2000079f847840003cfbc325795c5090000f3ee000079f700001e7db0c98040003cfb00000f3eb1397a40003cfa80000f3e91790000f3e800003cf9c355396240001e7c8000079f117900003cf71695c501

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c313 : Closed s313 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet313 s313 (by decide +kernel)

private def packet243 : Nat := 0x1e7be0000f3df000079ef80001e7bdc2a4fd314003cf7b8000f3ded0993112e8001e7bd42f4000f3de4304000f3de00003cf771912e4f50001e7ba0003cf758000f3dd504500079ee90210003cf731652e40003cf6c2c4ed0000f3da000079ed00001e7b30a94e40001e7ac424e50000f3d600003cf545640001e7a45240001e7a0000079e70a1424dd0000f3ce00003cf342840001e79426400079e580001e7950650000f3c90ad000079e30a12a40001e788000079e110500003cef1912e4cd

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c243 : Closed s243 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet243 s243 (by decide +kernel)

private theorem c242 : Closed s242 :=
  splitClosed s242 68 c243 c313

private def packet159 : Nat := 0x79df800079dfa0001e77e4244001e77e000079df710928581000f3bee0003cefb4924001e77d48c4000f3be47a400079dec5656100079dee0001e77b4804000f3bd47a4000f3bd00003cef311d9240003ceec5655100079dde0001e7774564001e777000079ddb2917a400079dd4624003ceeb8000f3bad05100079dd50290003cee90c90001e7731919840001e76c80531000079da00001e7643140000f3ac375110000f3ae00003ceb48040001e7547a40000f3a46240000f3a000003ce71398c5010000f39e00003ce745a40001e7345640000f394544000079c458400003cdc524c1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c159 : Closed s159 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet159 s159 (by decide +kernel)

private theorem c158 : Closed s158 :=
  splitClosed s158 62 c159 c242

private def packet125 : Nat := 0xf378000079bc00001e6ec4e5e900003cdc00000f36c4e589000079b600001e6d44240000f364524000079ac4e57100000f340000079a000001e671095e51100003cce00000f3345a4000079944e400003cc452400001e5c4c4f9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c125 : Closed s125 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet125 s125 (by decide +kernel)

private theorem c124 : Closed s124 :=
  splitClosed s124 60 c125 c158

private def packet61 : Nat := 0xf2f80000797c0000f2f980003cbe50890001e5f10a90000f2f70c9455590000f2f60000797b00001e5eb0f59040001e5e47240000f2ec5e5390000797600001e5d44340000f2e44940000f2e000003cb71794f50900001e5a0000079645e40000f2c800003cb118900001e572314e5010000795e00001e5745a40000f2b4584000079544e400003ca44c400001e4c564f900001e4e00000793442400003c945a400001e444e400000f1c4c4f1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c61 : Closed s61 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet61 s61 (by decide +kernel)

private theorem c60 : Closed s60 :=
  splitClosed s60 56 c61 c124

private def packet1 : Nat := 0xf1f80001e3f60000f1fb00003c7eb12d3d40003c7e44340003c7e00000f1f71513f5390000f1f600003c7d45e40001e3e45440000f1ec2c50900001e3c0000078ec5c50100000f1c000003c6c42511000078de00001e3749040000f1b47c4000078d45e4000078d000001e331e954400001e2c404f90000078a000001e244e400000f0c3e4f100000f0e000003c3490400001e147c400000f045e40000077c404e1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 52 c1 c60


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    choose_compatible v4 red ⟨by decide, e32⟩
  exact c0 c red blue v5

def endpointCase : OMA.W315Gap112CasesH4R1H2R1.H1 := by
  intro r p74 p77 p80 p83 p32 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)

end Heap59

namespace Heap121

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 121 ≤ i ∧ i < 122 then (0x2d >>> (8*(i-121))) % 256 else
  if 243 ≤ i ∧ i < 245 then (0x3339 >>> (8*(i-243))) % 256 else
  if 487 ≤ i ∧ i < 491 then (0x39443f47 >>> (8*(i-487))) % 256 else
  if 975 ≤ i ∧ i < 983 then (0x3f45453245454957 >>> (8*(i-975))) % 256 else
  if 1951 ≤ i ∧ i < 1967 then (0x4545464346483c4657573c9346576373 >>> (8*(i-1951))) % 256 else
  if 3903 ≤ i ∧ i < 3935 then (0x5d2b8d15472947504747879f414640495d47873a6046875f485763565d846b80 >>> (8*(i-3903))) % 256 else
  if 7807 ≤ i ∧ i < 7871 then (0x57472f475d06257b48323d4f4f4f3857485753635a3e7b5a465f475a3a454129634749408d5f3e60726347108d61537e50434329675044788d43606263a36b49 >>> (8*(i-7807))) % 256 else
  if 15615 ≤ i ∧ i < 15743 then (0x6343432943295355993c1846291f8761497b3c494747433a57833d7329624f26498d5da341415d3e6c67385f874f78675a495346494363492e45498439538c19473c436b4344383e935f476b3856658d84938752493e094499535f6b615e726743433f5d3f615b43434344602f1a4693875b3d833c6b66885b569f853ea34460 >>> (8*(i-15615))) % 256 else
  if 31231 ≤ i ∧ i < 31487 then (0x438d35314146356b47383d3c4f31413c7b7260463c19415d311f17538d6b4d654d57724141634f685b3e2f3e3d2e3f1c5f6c6b5d525f6b623c57563c2326005c4d3c39418d3eab73565f4936573656417e5f4f933a674f678d6c531a665e4f655f493d57639f48394f664911873a5339493e494f4f29a56635575f16a2533a8d435f604741447f8700313c563c52765d995f533d615523853c2e48465678ab128d6687498d47464744412e340a475c2e78535f5e556b7360556b5a83783d730b5741415b41725b84415b5b41793e13442f502f4435873261353a1f46007d8f61725f5f26465b6b263e878943602625a7a35d7a435b5b89466800a75852460052 >>> (8*(i-31231))) % 256 else
  if 62463 ≤ i ∧ i < 62975 then (0x478db149314749503d504f413d6b57464f6b34554701321b573515567331348763a57b437250478760462342494f6019351f1b43073d4728997373616b5e6a7c4f3d633c848750435043877d52282257795768313e496817132f34562636242f2f6b7e73737987af58575d737b5f58263a172e3a5e265d5d872a62830000000040433a535787325f634336419f59639e5c4963392942288b87606c687a7a3113a2464f9f5f7b995f4232605f615a3d4693785a5f6b2f18987e67566753837e5f45454563395b633a6b49665d453d5c194d4d5e9b4f2e0d877e491a53000000634f2842584f5a677f47298ca5167e3e5a474f633e6b00795cad7e30198700a5414961596b8447493d3d48467f7a4383bd000055533a5360353e8a5e737d3665787853537e61583a73554373381b8b617e405656662c46402b6a7c5f569f8430739f637e638d6b46674649496b477e496b435250633234005b0c152959472922887e6b5f5e613d5c4449473e318b41387e5023738d43466b7265656523231300003f655773423a573a5b5f845b415041415b00595c4150503a563e50240d5b563a739f0000428d0056425c603d003c0000006000007978730000007e003a605e13845b596b593e3f76341983847f914444463d7e667e3e46446452a8587ebf32008f9126467d00008a5891588d8d46000d00000000912644846091436000000000 >>> (8*(i-62463))) % 256 else
  if 124927 ≤ i ∧ i < 125951 then (0x4fb19961993541872f474955293c4656354f4863483d3e8f417f575b7a3c4055537b534f313e50626555055f3d345a1c673515560d73659f8757356548327e5e8784b1838488533d84834646443e8a7372524749413d6307475049616349a834051f0b610b319353133d475f4155442e9f735f6b83475d8d7f4f5a6b3d5c2f73504165634f233244187e8d5f325b5d615f684f367e43885834253435667d6556835f3f23225d2e44445b5967225d132e0d572e5b8756505935672e17343635570067738d24737b6a7b5f8d4d7b13bd733131733244505e5e5d4d622800661c2f4f00233d0000003c0000000000000026003d2c3800297b620000000000000000425d3e8740324d57635563412839533d874f4f59409e25438f6b60437f5fa9553e354f576b8f5a2b5d613a578348499f8d5f667e7e28326b74266b7c39603118903e3a5f53559961537e9f7f7e65557e405c355c2f43556b4d6b462f603a145e7d666c8a72674f9b47550000167c7f136c5f4f7e463d5f5f5f2f791149495378495d53284d5f67873557005e67393653005d5e434d588d6b0040265e2a0c5a5a314335637657538d2e4d2857091c734d49574f675366874900000000000000234d281f5e535e4f145335536349493e5f2a253516a5575c5c1a4f5a3e2f7a0000252518185d192919001900005d6b666a474747577a631841665c0000165c36004123556b65738b9f1847496b43674966005b4653488f8746848b83838b46cb91000000005d445048405659002e3a3a0043317e73585355558435356a60785f6b7e535f895567727f47435e67341323614343836b7f603c6b618b7f614000003a35326b46324056671e34402e43605317385c445c537c7261a57e7e9173735f9b46877e645a6293479983836148532f50477e47674643525d496b766b430080310050535e326373202634663200005d6b0e47175d2e43555b53202c201a1313436c837961618b5a8b49733a730046282505132f5200000700005f3e657e00803e2f0b000b77418b52001f00297a0000af00003dafaf7a5eaf0061075e00000000415d295f000044603d3f2b63773a26775f2b002b7e5b59935036003f000000002b2f00006b6b508d6868003f2626281d2e61442e2f612e8d5b5b6b778f26266000784217000000000000932300000000790060603d7800130000000000000000000000000000000073630000000000000000000000610000000000a2000000007e666b8b73731b31733d293d35193e605b5b256b1b1b8b46463d87871246366a388b2f0090836b9178835231343e00787652467ec24643310000523e000000000d910d7700460060000000000000000d3484008d007d005e8484006000005e26000000000000000089c75885460000a400329500915e7e000000000000000000 >>> (8*(i-124927))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := choose prefix5 38

private def s0 : State := prefix6

private def s1 : State := choose s0 44

private def s76 : State := erase s0 44

private def s77 : State := choose s76 50

private def s176 : State := erase s76 50

private def s177 : State := choose s176 56

private def s261 : State := erase s176 56

private def s262 : State := choose s261 62

private def s263 : State := choose s262 68

private def s278 : State := erase s262 68

private def s399 : State := erase s261 62

private def s400 : State := choose s399 68

private def s464 : State := erase s399 68

private def s465 : State := choose s464 92

private def s480 : State := erase s464 92

private def s481 : State := choose s480 86

private def s494 : State := erase s480 86

private def s495 : State := choose s494 98

private def s578 : State := erase s494 98

private def packet578 : Nat := 0x3d7fe000f5ffb8003d7fed0f1001ebff50d1000f5ff90b90007affb0a94e400f5ff78003d7fdd261001ebfed231000f5ff505100f5ff5e003d7fd74376f3052007affad291003d7fd5261001ebfe9231000f5ff3051084001ebfe00007aff70a9b0519003d7fbe000f5fef4044007aff74006c302200f5feee003d7fbb46b401ebfdd447400f5fee4354007aff6c23691001ebfda0007aff64b04003d7faca4421000f5fea0003d7fa41c4001ebfcc106610001ebfb231425e98b2

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c578 : Closed s578 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet578 s578 (by decide +kernel)

private def packet495 : Nat := 0x3d7f7f800f5fdfd1e9007afefd17d007afefc001ebfbec774ed003d7f7c000f5fdec3b4a5a4c08800f5fde801ebfbd6007afef547a403d7f7a45f401ebfbcc296f1001ebfbb29114401ebfbb800f5fddc003d7f76c774ed003d7f750a5001ebfb9039a4c148003d7f6c14421001ebfb60007afed43b4007afed0001ebfb30ed294003d7f60000f5fd70a517661001ebfae003d7f5d800f5fd75061007afeb9011003d7f5b0013c4007afeb0001ebfab0912e4001ebfa42a4001ebfa00007afe70f1346c10003d7f20007afe58001ebf95139000f5fc91190007afe31094040007afdc48631

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c495 : Closed s495 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet495 s495 (by decide +kernel)

private theorem c494 : Closed s494 :=
  splitClosed s494 98 c495 c578

private def packet481 : Nat := 0xf5fb80003d7ed0b90003d7ec0000f5fac464c10000f5f90d10000f5f800003d7dc30509

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c481 : Closed s481 :=
  validatesPacked_sound (check 218) (check_sound 218) 5 packet481 s481 (by decide +kernel)

private theorem c480 : Closed s480 :=
  splitClosed s480 86 c481 c494

private def packet465 : Nat := 0x3d7d80000f5f51010000f5f400003d7cc455090001ebe600007af943c40003d7c43440001ebdc28519

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c465 : Closed s465 :=
  validatesPacked_sound (check 218) (check_sound 218) 5 packet465 s465 (by decide +kernel)

private theorem c464 : Closed s464 :=
  splitClosed s464 92 c465 c480

private def packet400 : Nat := 0x3d7bfe000f5eff4224007af7f41a4003d7bf4125790aa001ebdfa0007af7e4224003d7bec1a559001ebdf60007af7d4274003d7be4194001ebdec12549001ebdee0007af7b46a4003d7bd4524001ebde4224000f5eec7a5390001ebdc00007af6c6a5190000f5ec00003d7ac37509000f5ebe0003d7af48c4001ebd74824000f5eb46440007af544640003d7a43c40007af480001ebd10c50000f5e70ed284b900007af200001ebc45240000f5dc464a9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c400 : Closed s400 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet400 s400 (by decide +kernel)

private theorem c399 : Closed s399 :=
  splitClosed s399 68 c400 c464

private def packet278 : Nat := 0xf5dff8003d77fd17d001ebbfd165b0c088007aeff0001ebbfb05da44007aefe8003d77f4000f5dfcc3b6c1000f5dfb29108649912001ebbf6000f5dfb0003d77eb05da44003d77e4144007aefc8001ebbf117d001ebbf00007aefbc144ed086190007aefa0001ebbe4174000f5dec835890007aef60003d77b0000f5deb051084000f5de4b04003d7798000f5de52190007aef11f90003d777209a45e90007aeee0001ebbb4174000f5dd4834000f5dd00003d77321d7a40003d76c716610003d76e0000f5db48340007aed47140003d7645f40001ebac3b5710007aebe0007aebe8001ebaf9095000f5d7b0617a4003d75e8000f5d791010007aebb0c57140007aeb45f40003d7543b4003d7578000f5d5d1c90007aead1790003d7551010001eba90890007aea60001eba94154000f5d446240007ae9c414611740001eba00000f5d000003d73c5c51505631

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c278 : Closed s278 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet278 s278 (by decide +kernel)

private def packet263 : Nat := 0x3d7380003d73a0000f5ce40a40007ae6c1e4c100007ae50a100003d7109100003d7000000f5bc7a451

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c263 : Closed s263 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet263 s263 (by decide +kernel)

private theorem c262 : Closed s262 :=
  splitClosed s262 68 c263 c278

private theorem c261 : Closed s261 :=
  splitClosed s261 62 c262 c399

private def packet177 : Nat := 0x3d6fe0003d6fe8000f5bf91050007adfb1014f4001eb7e80007adf90fd0007adf80001eb7dc625014e40007adf00001eb7b0f14c40001eb74484000f5bb80003d6ed05d0001eb7520d0000f5b91c500007adb1e9474000f5b780007adbc0001eb6ec135790001eb6d13d0000f5b510100007ad90ed00007ad800001eb5c484c5464003d6bf8000f5afd08d0007ad7d0658ca148000f5af48240007ad747840003d6b45a40007ad680001eb5919d0000f5ab0f54640000f5a43c40000f5a000003d671392851500007ace00001eb345640001eb3000007acb2094e400007ac446400003d5c42511

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c177 : Closed s177 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet177 s177 (by decide +kernel)

private theorem c176 : Closed s176 :=
  splitClosed s176 56 c177 c261

private def packet77 : Nat := 0x3d5f80001eafc00007abec42531001eafbe0007abef41b4003d5f74175048d60007abed0d50003d5f50fd0001eaf90e50000f57b0ed484001eaf780007abdd1e90003d5ed1890001eaf51590000f5790e100007abb231474000f57780003d5dd2190001eaed1890000f57523100007ab917100003d5b1594640007ab780001eadd16d0000f56d15500007ab510100003d5914900001eab119454000f55f80003d57d23d0001eabd2852390880003d5747d40001eab46b40000f5545940001eaa800007aa90dd00003d530f58640001ea9800007aa521900003d511e900001ea72794751100007a9e00001ea745940001ea7000007a9b12145400007a9440400003d443b400003d4000000f4f1153150d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c77 : Closed s77 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet77 s77 (by decide +kernel)

private theorem c76 : Closed s76 :=
  splitClosed s76 50 c77 c176

private def packet1 : Nat := 0x1e9f800007a7d1198663280007a7d80001e9f520d0000f4f917d00007a7b0ed6240000f4f000007a7800001e9dc6a5195c400007a7000003d3800000f4dc3f5195640001e9b800007a6d24900003d3523100001e9921900001e98000007a5c395594440007a5f80001e97d2790000f4bd2311790580007a5e80001e9791f50000f4bb1958340001e97000007a5b24971400007a545f400007a5000003d2800000f49c0f5153b400001e8c444f900000f46000003d1445400001e8448400003d0800000f411890000079f159464e1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 44 c1 c76


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    choose_compatible v5 red ⟨by decide, e38⟩
  exact c0 c red blue v6

def endpointCase : OMA.W315Gap112CasesH4R1H2R1.H2 := by
  intro r p74 p77 p80 p83 p32 p38 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)

end Heap121

namespace Heap245

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 245 ≤ i ∧ i < 246 then (0x35 >>> (8*(i-245))) % 256 else
  if 491 ≤ i ∧ i < 493 then (0x3939 >>> (8*(i-491))) % 256 else
  if 983 ≤ i ∧ i < 987 then (0x3d3d3f3f >>> (8*(i-983))) % 256 else
  if 1967 ≤ i ∧ i < 1975 then (0x3f3f3f4745434343 >>> (8*(i-1967))) % 256 else
  if 3935 ≤ i ∧ i < 3951 then (0x452f632e43575b844157341f475f135b >>> (8*(i-3935))) % 256 else
  if 7871 ≤ i ∧ i < 7903 then (0x415730305d474632474760734348669943635f7846451355574941bb1f5b5f50 >>> (8*(i-7871))) % 256 else
  if 15743 ≤ i ∧ i < 15807 then (0x495d533831073247814743665e2f385257634167725d46473f5f462f7a639f5b47465d4761435093402f47130f2e505249491f6350476747194c5d4657525f26 >>> (8*(i-15743))) % 256 else
  if 31487 ≤ i ∧ i < 31615 then (0x435763475f9f3a53320f166033345b2587535f7f494a7a8766523259447f3461492b571f445f8363849f6378506b5b6b59595d4a432f3f3a7f63593cab6373725738505d875b491b4743335c5f438d652e483e5b4c5b1f5f1d2e221e645b3e575b2f448d194c571b46575b1b5247521b5b5b475b67634c285d5048224642121d >>> (8*(i-31487))) % 256 else
  if 62975 ≤ i ∧ i < 63231 then (0x5d5d633c87475b43472f935e3c447349333413322013448d349f3a2465464907455f5b7f53437a875353525f849f8b30765a425f305253934a206173204589635b2f2344875b2f524a295bbb915d811b1866a75b8d477eab5f435b298d462caf2f5f5d5f294450293f503f562b383f22895d5d3c65832a87a3635b62435f6a3e333c3c2b55575b47815f477746171734337f3377231f0f563c434060876b562b4c522f1948195593465b1f1f000000002322281a285522144a61571e42605b875f461f674a521f780d46345b8d5e1722644763605d771f63477c528d507c0f84001d47464a34236846464c000065415d296b4a00421d2e1d001d000042460000 >>> (8*(i-62975))) % 256 else
  if 125951 ≤ i ∧ i < 126463 then (0x313e553e87473a47815f5f6b83772b36555533438167586c3e7e53236b47585e34283a46171d2c48256703415243877e3847a15b4049221383554c65552309735f9347434767675c5b7f5344898b9f6a5b673366465f5d8464438f2f837344847e523253324463473a2c205d478087674720237393935a9a61614713935f73235f4617671f464a655d5973730b464964502956575d775252bb5d26465f5f11a38d8d3e47af5b6b465b5b5b6b84919f7e78475b3a638f3e00296b005c2595ab99441b2b2b635f672b778d00465229111f2b2c002977293a3029382c2e305c285f635d8143818b2a9f6073468d49739191a7638764835d60001b5d5964684646302f634444405734685f57636761630f0f5f5f61525f438f954a5b2b3334002243435c675e9f99878747611340408d427c0c871f606067674a9f654352748d009152224c482022556b206b2e7947478d19485b8368196b196b0000000000000000180b34101c461c263446634623551a4a527c5d4a003e2c0044005b647c5c00442f484c2f8787008d3e3c50652b7887001b5b34632e5b1b366b0060951f141f6467475b0f5b474491838352001c365dbb487c2b8f842b8f0f72602b7911349d340000154657634c2650632e5b00576541002e00004683000000003e8d3e6872504aab7f4652910000000042002600408f00000000000000001000005c00000000 >>> (8*(i-125951))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := choose prefix6 44

private def s0 : State := prefix7

private def s1 : State := choose s0 52

private def s68 : State := erase s0 52

private def s69 : State := choose s68 56

private def s149 : State := erase s68 56

private def s150 : State := choose s149 60

private def s211 : State := erase s149 60

private def s212 : State := choose s211 62

private def s213 : State := choose s212 46

private def s254 : State := erase s212 46

private def s255 : State := choose s254 47

private def s305 : State := erase s254 47

private def s306 : State := choose s305 48

private def s387 : State := erase s305 48

private def s388 : State := choose s387 49

private def s417 : State := erase s387 49

private def s519 : State := erase s211 62

private def s520 : State := choose s519 68

private def s559 : State := erase s519 68

private def s560 : State := choose s559 64

private def s585 : State := erase s559 64

private def packet585 : Nat := 0x1edfff8007b7ffd189003dbffd159001edffd0c9644308003dbff458400f6ffd8003dbff50f5866388007b7fe4804003dbfec56551001edff6007b7fdb801edff6d0a907b7fdb601edff6d40840f6ffb6406407b7fdac04489007b7fd9079003dbfeb0593d400f6ffa8003dbfe9159001edff30c9374003dbfe0000f6ff70dd354c1001edfee0007b7fb43b4003dbfd4374001edfe4354003dbfc8000f6ff10910007b7f70613d571462348007b7f78001edfdd159000f6fed0c9604308007b7f68001edfd9159000f6feb0c9304003dbfa8000f6fe92010007b7f315954400f6fe78003dbf9d0d5001edfcd0cd000f6fe50c90007b7f10c10007b7f00001edfbc064f55c5090007b7ee0001edfb4324001edfb00007b7eb151864000f6fd00003dbf3119624001edf980007b7e50cd0007b7e40001edf8c314e50001edf70ed56521

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c585 : Closed s585 :=
  validatesPacked_sound (check 218) (check_sound 218) 15 packet585 s585 (by decide +kernel)

private def packet560 : Nat := 0xf6fb8000f6fba0003dbee45a4001edf6c526010003dbec0000f6fac5e6190001edf40001edf480007b7d10f50003dbe71a9465890001edf200007b7c45a40003dbdc46571

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c560 : Closed s560 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet560 s560 (by decide +kernel)

private theorem c559 : Closed s559 :=
  splitClosed s559 64 c560 c585

private def packet520 : Nat := 0xf6f780003dbdd1510001eded1190003dbda0003dbda8000f6f6910d0007b7b309d3240007b7ac2e5790007b7ae0003dbd70000f6f5b0098c4000f6f548040007b7a49240003dbcc9e5490003dbce0000f6f343d4000f6f300003dbcb1f53b40003dbc43940001eddc37559

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c520 : Closed s520 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet520 s520 (by decide +kernel)

private theorem c519 : Closed s519 :=
  splitClosed s519 68 c520 c559

private def packet417 : Nat := 0x7b77fe007b77fe801eddff905500f6effb02d25403dbbfe800f6eff905500f6eff8003dbbfdc0242d21401eddfe8007b77f9039003dbbfb0091f4ec4ba00f6efee00f6efee803dbbfb909501eddfdb07149401eddfd440403dbbfa800f6efe9085007b77f30753d4007b77ec2b4e501eddfbe00f6efdf003dbbf7b03d39407b77ef001eddfbb0652d401eddfb42a403dbbf6800f6efd902d007b77eb01927400f6efd0003dbbf30b524403dbbf3800f6efcd07d007b77e5055003dbbf102d001eddf70191e4dd003dbbee003dbbee800f6efb9065007b77db0593d400f6efb0003dbbeb111374003dbbe42b4001eddec224cd003dbbde000f6ef74584007b77b4434003dbbd4194001edde4124001edde00007b7770ad274c9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c417 : Closed s417 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet417 s417 (by decide +kernel)

private def packet388 : Nat := 0xf6eef8007b777c001edddec18515001edddd0fd003dbbba000f6eee4454007b776c3f4b5000f6eec0003dbbac2d4a9000f6eea0003dbba4154001eddcc0b4e50007b7720001eddc4444000f6edc454cd

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c388 : Closed s388 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet388 s388 (by decide +kernel)

private theorem c387 : Closed s387 :=
  splitClosed s387 49 c388 c417

private def packet306 : Nat := 0xf6edf800f6edfa00f6edfa803dbb7e901101eddbf300119401eddbec1347900f6edf6003dbb7d413401eddbe411400f6edec0f471007b76f6001eddbd446400f6ede41c4007b76ec0a46100f6edde003dbb7742a401eddbb41e400f6edd40a400f6edd0003dbb73011064007b76e0001eddb702902451001eddb60007b76d4514003dbb6427400f6ed98003dbb65029001eddb1025001eddb00007b76bc0442119459001eddae0007b76b4194003dbb54164001edda4134000f6ecc1c449001edd9e0007b7674194003dbb34164001edd94134000f6ec42b40007b75c31439

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c306 : Closed s306 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet306 s306 (by decide +kernel)

private theorem c305 : Closed s305 :=
  splitClosed s305 48 c306 c387

private def packet255 : Nat := 0x3dbafe000f6ebf40e51d41a001edd7d109003dbafa000f6ebe41e4007b75ec184f50007b75d0cd001edd760007b75d4164003dbae4134001edd6c0d491000f6eb60003dbad4434001edd64194000f6eac6647d001edd5e0007b7574164003dbab40e4001edd540a4000f6ea40240007b74c124550003dba60000f6e945140007b7444340003db9c5f419

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c255 : Closed s255 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet255 s255 (by decide +kernel)

private theorem c254 : Closed s254 :=
  splitClosed s254 47 c255 c305

private def packet213 : Nat := 0x3db9f8001edcfc0007b73ec1f4ed001edcfa0007b73e4454003db9ec424e50003db9d0dd0003db9c0000f6e6c464cd001edcde0007b7374a44003db9b49c4001edcd4984000f6e64a040007b72c9e4c90001edca00007b7243940003db8c334c50000f6e200003db845a40001edbc464bd

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c213 : Closed s213 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet213 s213 (by decide +kernel)

private theorem c212 : Closed s212 :=
  splitClosed s212 46 c213 c254

private theorem c211 : Closed s211 :=
  splitClosed s211 62 c212 c519

private def packet150 : Nat := 0x7b6f80007b6fa0001edbe48c4003db7c8000f6df11490007b6f7121925110001edbc0000f6de00003db771095e6190000f6dc00003db6c526010001edb600007b6d45240003db645e40001edac4657100007b6a00001eda44240001eda000007b67195465890003db3e0000f6cf47d4000f6cf00003db3b1457540003db346540001ed945d40007b6580001ed950bd0000f6c90c500007b630b94540000f6c000003daf0c52d4f9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c150 : Closed s150 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet150 s150 (by decide +kernel)

private theorem c149 : Closed s149 :=
  splitClosed s149 60 c150 c211

private def packet69 : Nat := 0x7b5e00007b5e80001ed790890000f6bb0a9564003daef8000f6bbd0098c63e8001ed774804000f6bb45c40007b5d48640003dae4564003dae78000f6b9d069000f6b9c0003dae6c0c4590003dae50290001ed710b90000f6b7079625190001ed6e00007b5b44940003dad44340001ed64404000f6b380007b59c0001ed66c0b6e90001ed652410000f6b120900007b57199465090001ed5e00007b5741740007b5700001ed5b1958340007b5680001ed592990000f6ab2797140000f6a45f400007b4c564f900001ed2000007b445a400007b4000001ecf20d464f1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c69 : Closed s69 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet69 s69 (by decide +kernel)

private theorem c68 : Closed s68 :=
  splitClosed s68 56 c69 c149

private def packet1 : Nat := 0x1ecf80007b3ee0001ecfb4414000f67d43f40007b3e43b4000f67c80003d9f10cd0001ecf70a9375190003d9ee0001ecf700007b3db1195e40007b3d45440003d9e44f40001ecec4550900007b3a00001ece45c40000f66c6250100003d9a00000f6645e400007b2c565110000f65e00003d9742d40001ecb43f40001ecb000007b2b0b945400007b243340001ec9800007b2503900003d9104900001ec7079424f900001ec6000007b1446400003d8442400001ebc3e4e1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 52 c1 c68


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    choose_compatible v6 red ⟨by decide, e44⟩
  exact c0 c red blue v7

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1.H1 := by
  intro r p74 p77 p80 p83 p32 p38 p44 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)

end Heap245

namespace Heap987

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 987 ≤ i ∧ i < 988 then (0x32 >>> (8*(i-987))) % 256 else
  if 1975 ≤ i ∧ i < 1977 then (0x3c26 >>> (8*(i-1975))) % 256 else
  if 3951 ≤ i ∧ i < 3955 then (0x41442e35 >>> (8*(i-3951))) % 256 else
  if 7903 ≤ i ∧ i < 7911 then (0x465d467e3648393a >>> (8*(i-7903))) % 256 else
  if 15807 ≤ i ∧ i < 15823 then (0x55448d47474a6630463f5c1b414f3948 >>> (8*(i-15807))) % 256 else
  if 31615 ≤ i ∧ i < 31647 then (0x5a454a43455f46434956564976875a4356223d4d6659193a3f0d49293f46452b >>> (8*(i-31615))) % 256 else
  if 63231 ≤ i ∧ i < 63295 then (0x5f3d3f4a56437a18637b537e4a396b1b4a8d5e3447633d575e635a84684d39265e3a1c39414d20159844174925533f4a4229092b466b8c8541151815494d7e74 >>> (8*(i-63231))) % 256 else
  if 126463 ≤ i ∧ i < 126591 then (0x734a3f2c5d354742473a3f1885161a297bb187535b77725e4c34435f391317394c3d5741367a4343537a877847535c0056535a1e63498265296649584d4646466644405c1a7a48294049614f1b491b55a202467d0c49443d1a1a5a4917195c183a451549291b49463a258c1f1b47ac47001f1f46152918494f15394f744d844f >>> (8*(i-126463))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := choose prefix7 50

private def prefix9 : State := choose prefix8 39

private def s0 : State := prefix9

private def s1 : State := choose s0 49

private def s63 : State := erase s0 49

private def s64 : State := choose s63 59

private def s93 : State := erase s63 59

private def s94 : State := choose s93 64

private def s119 : State := erase s93 64

private def packet119 : Nat := 0x3dcff8000f73fd125000f73fc0003dcfec1d4dd6352c807b9fdf801ee7f7d13100f73fbd12d007b9fdd125007b9fdc001ee7f6c3e521007b9fda001ee7f6425400f73fac1f51d000f73f91190007b9fb111724007b9fb8001ee7ed119000f73f51110007b9f910d0003dcfb1255e4003dcfb8000f73ed121000f73ec0003dcfac4e511003dcfae000f73eb4244007b9f54184003dcfa4144001ee7cc084f9000f73e6000f73e68003dcf9905d001ee7cb0352e4001ee7c4224003dcf88000f73e10390007b9ef0152b4f1594003dcf78000f73dd1e90007b9ed1590003dcf51710007b9ea0001ee7a4144000f73cc344f90000f73b111544003dcef8001ee77c000f73be0003dcef70055b4d1003dcef6000f73bd41b56ccc6001ee779149000f73bb0d12e4000f73b4464001ee7680007b9d90e10003dceb0e55540003dce44940007b9c80001ee711e50000f73710943515

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c119 : Closed s119 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet119 s119 (by decide +kernel)

private def packet94 : Nat := 0x1ee6f80007b9bd219001ee6f60007b9bd4a44003dcde4384001ee6ec085e90003dcdc0000f736cb05890000f7351110000f73400003dccc5e63100007b9800001ee5c46571

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c94 : Closed s94 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet94 s94 (by decide +kernel)

private theorem c93 : Closed s93 :=
  splitClosed s93 64 c94 c119

private def packet64 : Nat := 0x1ee5f8000f72fc0003dcbec3e5310003dcbd12d0001ee5d125000f72ee0003dcbb47a4001ee5d4624000f72e45640007b96c8c5210000f72c00003dcac5551900003dc911500003dc800000f71c7d50d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c64 : Closed s64 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet64 s64 (by decide +kernel)

private theorem c63 : Closed s63 :=
  splitClosed s63 59 c64 c93

private def packet1 : Nat := 0xf71fe0003dc7f40d4001ee3f4055f60760003dc7d1950003dc7c0000f71ec435750000f71d1550007b8ee001ee3bb8007b8eed04d003dc775035001ee3b902d001ee3b80007b8edc00415184000f71d4194000f71d00003dc731e51b40007b8e00001ee370e12151500007b8c00001ee2c3e4d500007b8a00001ee245b40000f70c474b50001ee1e00007b8744140003dc343e40001ee144040001ee1000007b8313938400007b7c34495

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 49 c1 c63


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = true)
    (e39 : c 39 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    choose_compatible v7 red ⟨by decide, e50⟩
  have v9 : Compatible prefix9 c :=
    choose_compatible v8 red ⟨by decide, e39⟩
  exact c0 c red blue v9

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1.H2 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p39 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 39 (by decide)).symm.trans p39)

end Heap987

namespace Heap988

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 988 ≤ i ∧ i < 989 then (0x32 >>> (8*(i-988))) % 256 else
  if 1977 ≤ i ∧ i < 1979 then (0x3c2b >>> (8*(i-1977))) % 256 else
  if 3955 ≤ i ∧ i < 3959 then (0x41442e3e >>> (8*(i-3955))) % 256 else
  if 7911 ≤ i ∧ i < 7919 then (0x462f46463a3e4845 >>> (8*(i-7911))) % 256 else
  if 15823 ≤ i ∧ i < 15839 then (0x552f3613473647433d2348244d36475e >>> (8*(i-15823))) % 256 else
  if 31647 ≤ i ∧ i < 31679 then (0x5a0a44223d24192249363f4a49437a29402524445c201f98573a44404d55653d >>> (8*(i-31647))) % 256 else
  if 63295 ≤ i ∧ i < 63359 then (0x5f0f0f593e432313445d2a471f2226344a362f675a3e47254f5e492585822557462522442525453e6646243f204da2665c494444592e44144f584665421b5567 >>> (8*(i-63295))) % 256 else
  if 126591 ≤ i ∧ i < 126719 then (0x23141445143f36874a3d7a1d2464173e605f81462687496b175f2a492434364c4c4c7e2659257d4963684a3153681e3f4d3d76874f2e29879b255e36265d61614c1c22452330304f26451b45493d661898444982223a4219221c4f18896062886145474442583d5a673f660c42580c2946353a57404141250a64153a40600000 >>> (8*(i-126591))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := choose prefix7 50

private def prefix9 : State := erase prefix8 39

private def s0 : State := prefix9

private def s1 : State := choose s0 49

private def s2 : State := choose s1 42

private def s17 : State := erase s1 42

private def s18 : State := choose s17 45

private def s45 : State := erase s17 45

private def s46 : State := choose s45 57

private def s86 : State := erase s45 57

private def s182 : State := erase s0 49

private def s183 : State := choose s182 59

private def s262 : State := erase s182 59

private def s263 : State := choose s262 64

private def s349 : State := erase s262 64

private def s350 : State := choose s349 69

private def s351 : State := choose s350 46

private def s408 : State := erase s350 46

private def s480 : State := erase s349 69

private def s481 : State := choose s480 84

private def s561 : State := erase s480 84

private def packet561 : Nat := 0x1eefff8007bbffd1f1003ddffd1c9001eeffd039003ddffa000f77fe4724007bbfec0e4111d5188003ddff0000f77fb119184003ddfe8000f77f91190007bbfb1112258d49e003ddfde000f77f74444007bbfb44348944e007bbfb6001eefed446400f77f64444007bbfac43475000f77f40003ddfcc43461007bbf9e001eefe7449400f77f34474007bbf94464003ddfc4444001eefdc4344d5e400f77ef8003ddfbd111001eefdd10d2250e801eefdd8007bbf75121003ddfb9111001eefdb10d1d4003ddfb0000f77eb0f1184007bbf58001eefd5111000f77e90f9003ddfa6000f77e942b4007bbf44224003ddf9c1c4f113400f77e78003ddf9d0f9001eefcd0f1003ddf9a000f77e64144007bbf2c084e50007bbf10e1000f77e20003ddf84864001eefbc5c5110e565

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c561 : Closed s561 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet561 s561 (by decide +kernel)

private def packet481 : Nat := 0x7bbefe001eefbf448400f77df4464007bbef44448942601eefbde007bbef745f403ddf7b458401eefbd435401eefbd0007bbef30512e400f77de0003ddf7711119475001eefba0007bbee4464003ddf6c3e461007bbede001eefb7448403ddf6e800f77db90f5007bbedb0dd464007bbed444401eefb58007bbed5071003ddf69031001eefb3021424007bbec8003ddf64000f77d8c08485000f77d70613e44d000f77d60007bbeb0001eefab0e5374001eefa4354001eefa00007bbe70d53e439000f77ce0003ddf34194001eef94124000f77c43540007bbdc58425

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c481 : Closed s481 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet481 s481 (by decide +kernel)

private theorem c480 : Closed s480 :=
  splitClosed s480 84 c481 c561

private def packet408 : Nat := 0xf77be0003ddef446400f77bd8007bbdec001eef7ac1756d001eef79155000f77bb119344003ddee8000f77b90e10007bbdb0d549401eef6f8007bbdbd041003ddedd03166712800f77b70003ddedb0e15f400f77b68003dded9199001eef6b17d194007bbda8001eef6917d000f77b3065124000f77ac3c4f5001eef5e0007bbd7484401eef5d8007bbd75295003ddeb9269001eef5b2110b4003ddeb0000f77ab02d004003ddea8000f77a905d0007bbd303d794001eef480007bbd10490003dde70714250d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c408 : Closed s408 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet408 s408 (by decide +kernel)

private def packet351 : Nat := 0xf779f8007bbcfc003dde7e000f779f70411b4a5003dde7c000f779ec194a1003dde7a000f779e4194007bbcec16495007bbcee001eef3b41b400f779d4194007bbce4184003dde6c15491001eef360007bbcd4194003dde64164001eef2c1548d000f77960003dde540b4001eef24004000f778c63489001eef1e0007bbc74224003dde341c4001eef14184000f7784164000f77800003dddf0f512485

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c351 : Closed s351 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet351 s351 (by decide +kernel)

private theorem c350 : Closed s350 :=
  splitClosed s350 46 c351 c408

private theorem c349 : Closed s349 :=
  splitClosed s349 69 c350 c480

private def packet263 : Nat := 0xf777e000f777e8003dddf90f5001eeefb0957b465c4a003dddf6000f777d4334007bbbe42f5edc66001eeef80007bbbdc7b465124001eeef00007bbbb0f95f4000f77700003dddb1794340007bbb00001eeeb1713c4001eeeb80007bbad0a10007bbac0001eeeac304950001eee90a50000f77308d354007bb9f8001eee7d029282108003ddcf4224003ddcf0000f773b0311a4007bb9d8001eee7506d000f77390550007bb9b03d1640007bb941e4000f77280003ddc90a50001eee3085184000f77180003ddc508d0003ddc40000f770c334950007bb860001eee142b4000f77043540007bb7c33485124b9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c263 : Closed s263 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet263 s263 (by decide +kernel)

private theorem c262 : Closed s262 :=
  splitClosed s262 64 c263 c349

private def packet183 : Nat := 0x1eedf8001eedfa0007bb7e43e4003ddbec3d531007bb7de001eedf7424400f76fb4224007bb7d4214003ddbe41f400f76f98003ddbe5089001eedf1085000f76f707d1e52d0001eedd125001eedde0007bb774754003ddbb4654001eedd45d4001eedd00007bb730897d4000f76e00003ddb709535521001eedbe0007bb6f45f4003ddb74194001eedb4124000f76d45840007bb642e40003ddac355190007bb5e0001eed747d4000f76b46240007bb545940003dda43e40001eecc355150001eece00007bb344e40003dd944840001eec44640000f75c4550d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c183 : Closed s183 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet183 s183 (by decide +kernel)

private theorem c182 : Closed s182 :=
  splitClosed s182 59 c183 c262

private def packet86 : Nat := 0x7bafe0007bafe8001eebf9079000f75fb06d484007bafd8001eebf5085000f75f90790007bafb06d4b4003dd7d8003dd7da000f75f64384007bafac35485001eebea0007bafa41c4003dd7cc19461001eebe60007baf94574003dd7c42f4001eebdc1746d45400f75ef8003dd7bd0552911f801eebde8007baf79061003dd7bb05528400f75ee8003dd7b9061001eebdb055224001eebd41f4003dd7a8000f75e90a10007baf3089214000f75e00003dd77111244fd001eebbe001eebbe8007baef906d003dd77b069294003dd774234001eebb41f4003dd768000f75d9061001eebb20007baec41b4003dd75c16455224001eeba80007bae90890003dd730bd2140003dd6c244f1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c86 : Closed s86 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet86 s86 (by decide +kernel)

private def packet46 : Nat := 0xf75be0003dd6f4194a047e001eeb7a0007bade42e4003dd6ec28485001eeb760007badd4154003dd6e4124001eeb6c0c4950001eeb5091001eeb5e0007bad741c4003dd6b4184001eeb54164000f75a41a40007bacc2448d0003dd660000f75944840007bac44440003dd5c43489

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c46 : Closed s46 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet46 s46 (by decide +kernel)

private theorem c45 : Closed s45 :=
  splitClosed s45 57 c46 c86

private def packet18 : Nat := 0xf75780003dd5d25d0001eead1950000f75516d0001eeaa00007baa42340003dd4c1f51d0003dd4e0000f75342140007ba941f40003dd441e40007ba880001eea12850000f74f25d234f5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c18 : Closed s18 :=
  validatesPacked_sound (check 218) (check_sound 218) 6 packet18 s18 (by decide +kernel)

private theorem c17 : Closed s17 :=
  splitClosed s17 45 c18 c45

private def packet2 : Nat := 0x7ba780001ee9d16d0000f74d15900007ba513100003dd111d00007ba200001ee844640000f73c444f5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c2 : Closed s2 :=
  validatesPacked_sound (check 218) (check_sound 218) 6 packet2 s2 (by decide +kernel)

private theorem c1 : Closed s1 :=
  splitClosed s1 42 c2 c17

private theorem c0 : Closed s0 :=
  splitClosed s0 49 c1 c182


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = true)
    (e39 : c 39 = false)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    choose_compatible v7 red ⟨by decide, e50⟩
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e39.symm.trans hp.2))
  exact c0 c red blue v9

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1.H3 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p39 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 39 (by decide)).symm.trans p39)

end Heap988

namespace Heap1979

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 1979 ≤ i ∧ i < 1980 then (0x1f >>> (8*(i-1979))) % 256 else
  if 3959 ≤ i ∧ i < 3961 then (0x232b >>> (8*(i-3959))) % 256 else
  if 7919 ≤ i ∧ i < 7923 then (0x2b472f50 >>> (8*(i-7919))) % 256 else
  if 15839 ≤ i ∧ i < 15847 then (0x2f41433d3f414d5f >>> (8*(i-15839))) % 256 else
  if 31679 ≤ i ∧ i < 31695 then (0x3f3d3c5b5b50343243413c3a4a414f43 >>> (8*(i-31679))) % 256 else
  if 63359 ≤ i ∧ i < 63391 then (0x437b47282845654f3f4c495943493c3f474150283226402845415a4f3f364287 >>> (8*(i-63359))) % 256 else
  if 126719 ≤ i ∧ i < 126783 then (0x473c93415b2822731950494f835f507b5f49417745675f42496a436364221c5d4f322826322929362847204f4c5b224f494f3c5f284f6b876359282929298b29 >>> (8*(i-126719))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := erase prefix7 50

private def prefix9 : State := choose prefix8 56

private def prefix10 : State := choose prefix9 26

private def s0 : State := prefix10

private def packet0 : Nat := 0x3de7fe000f79ff4724007bcff46a4003de7f4624001ef3f45a53907a003de7ee000f79fb44f4007bcfd4404003de7e43b400f79f98003de7e509d001ef3f1091000f79f708531519001ef3ee0007bcfb4404003de7d4274001ef3e4134000f79ec3b509001ef3de0007bcf7486400f79ee8003de7b905d001ef3db039804001ef3d45c4001ef3d00007bcf30399240007bcec7a4f90001ef3a00007bce44640003de6c3c4b9000f79be0003de6f40e4001ef374094000f79b41840007bcd42740003de643b40001ef2c404a900003de400003de480000f7910cd00007bc70f1464890003de3e0007bc7d8001ef1f50a1000f78f90410007bc7b0294e4001ef1e80007bc790ed0003de3b0c54640003de344240003de300000f78b1013e40003de280000f7890ed00007bc31012e40001ef0800007bc113100003ddf13d2a479

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c0 : Closed s0 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet0 s0 (by decide +kernel)


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = true)
    (e26 : c 26 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    choose_compatible v8 red ⟨by decide, e56⟩
  have v10 : Compatible prefix10 c :=
    choose_compatible v9 red ⟨by decide, e26⟩
  exact c0 c red blue v10

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1.H1 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p56 p26 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 26 (by decide)).symm.trans p26)

end Heap1979

namespace Heap1980

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 1980 ≤ i ∧ i < 1981 then (0x1f >>> (8*(i-1980))) % 256 else
  if 3961 ≤ i ∧ i < 3963 then (0x2328 >>> (8*(i-3961))) % 256 else
  if 7923 ≤ i ∧ i < 7927 then (0x2b453245 >>> (8*(i-7923))) % 256 else
  if 15847 ≤ i ∧ i < 15855 then (0x2f4146573c2f4743 >>> (8*(i-15847))) % 256 else
  if 31695 ≤ i ∧ i < 31711 then (0x3f135f5b473d5f28417e3f4949225735 >>> (8*(i-31695))) % 256 else
  if 63391 ≤ i ∧ i < 63423 then (0x431d1920734f294f49343f2f473d3c13502f5a30472e477d4c6436364f73385f >>> (8*(i-63391))) % 256 else
  if 126783 ≤ i ∧ i < 126847 then (0x472925031d5b224987574342654f46634d573d3043433249435d4393468715465a0a2b3a634f18434f63264a4f4c5a474d3f50560e3056415f735f3a50265056 >>> (8*(i-126783))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := erase prefix7 50

private def prefix9 : State := choose prefix8 56

private def prefix10 : State := erase prefix9 26

private def s0 : State := prefix10

private def s1 : State := choose s0 30

private def s2 : State := choose s1 39

private def s31 : State := erase s1 39

private def s32 : State := choose s31 49

private def s55 : State := erase s31 49

private def s175 : State := erase s0 30

private def s176 : State := choose s175 34

private def s274 : State := erase s175 34

private def s275 : State := choose s274 42

private def s352 : State := erase s274 42

private def s353 : State := choose s352 46

private def s479 : State := erase s352 46

private def s480 : State := choose s479 62

private def s578 : State := erase s479 62

private def s579 : State := choose s578 66

private def s643 : State := erase s578 66

private def packet643 : Nat := 0x3deffe000f7bff4284007bdff4244003deff41c45904a003deff6000f7bfd4284007bdfe4244003defec1c4494e41a803defef800f7bfbd039007bdfdd02918216801ef7f70007bdfdb06d164d086a00f7bfb600f7bfb6803defed907d01ef7f6b06d1640f7bfb5803defed506d1640a807bdfda40e403defecc0a451003defeb04930400f7bfa801ef7f56007bdfd541f403defea41b401ef7f4c19449003defe8000f7bf9c1943928400f7bf9800f7bf9a003defe6462401ef7f2c5a449003defe4000f7bf8c12439007bdfc6001ef7f142f401ef7f10007bdfc302513400f7bf80003defdf0150c42924519

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c643 : Closed s643 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet643 s643 (by decide +kernel)

private def packet579 : Nat := 0x3defde001ef7ef0007bdfbb0550a49084a01ef7eee007bdfbb45a403defdd43c43901a007bdfb9029007bdfb8001ef7edc1b4191c401ef7ed8007bdfb50c1003defd9091001ef7eb071164007bdfa8001ef7e9071000f7bf305912403defcf800f7bf3d0ed007bdf9d04d003defcd02516406801ef7e68007bdf991f1003defcb10112401ef7e58007bdf9509d003defc904d001ef7e30250a400f7bf18003defc508d001ef7e1045000f7bef02d064a1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c579 : Closed s579 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet579 s579 (by decide +kernel)

private theorem c578 : Closed s578 :=
  splitClosed s578 66 c579 c643

private def packet480 : Nat := 0x1ef7dfe007bdf7f425403defbf423401ef7df421400f7bef41f46085a001ef7dd0593421a801ef7dd800f7beec003defbac1f45900f7beea003defba416401ef7dcc0a451001ef7db049304007bdf68001ef7d9039000f7beb02928403defaf800f7bebd189007bdf5d10916402801ef7d70007bdf5b05912400f7beb0003defab0590e400f7bea8003defa9169001ef7d3049064003defa0000f7be705902491003def9e003def9e800f7be7908d007bdf3b08512403def9d800f7be75169007bdf39109003def9b0490e401ef7cd8007bdf3509d003def99095001ef7cb08d0a401ef7cb8007bdf2d169003def95109001ef7c9049000f7be3029064003def88000f7be11690007bdef10902471

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c480 : Closed s480 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet480 s480 (by decide +kernel)

private theorem c479 : Closed s479 :=
  splitClosed s479 62 c480 c578

private def packet353 : Nat := 0x7bdefe001ef7bf40c400f7bdf40a4a0842007bdefa001ef7be40a400f7bdec0245900f7bdee007bdef7001ef7bdb04d23403def7b000f7bdeb0311f400f7bde41b401ef7bc8007bdef1031003def7701919451007bdeee003def77000f7bddb05123403def76800f7bdd905500f7bdd8003def75c2744d21400f7bdd0003def730291b401ef7b98007bdee508d003def71085001ef7b706d194410007bdec0001ef7ac02471000f7bd6000f7bd68007bdeb4001ef7acc0c519001ef7ab0f1624003def50000f7bd306d0a400f7bd38003def4d085001ef7a507d000f7bd10710007bde706d5a461001ef79e007bde7b801ef79ed0a100f7bcf509d007bde7908d003def3b0711b4007bde70001ef79b06d194003def30000f7bcb06d18400f7bcb8003def2d101001ef7950c5000f7bc909d003def26000f7bc942d4007bde44194003def1c05461214001ef7880007bde10090003deef1211f449

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c353 : Closed s353 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet353 s353 (by decide +kernel)

private theorem c352 : Closed s352 :=
  splitClosed s352 46 c353 c479

private def packet275 : Nat := 0x7bddff801ef77fd04145504803deeff43b40f7bbfd803deeff504101ef77f903100f7bbfb02927401ef77f0007bddfb09d13401ef77e8007bddf909d003deefb04d09642812001ef77c0007bddec90461001ef77a0007bdde49a4003deeec90439001ef7760007bddd44f4003deee4454001ef76c3b6190003deec0000f7bac565c9000f7bae0003deeb43e4001ef7543c4001ef7500007bdd30a14240007bdcc4e579000f7b9e0007bdcf0001ef73b031824001ef734784000f7b94644000f7b900003dee31392840007bdc00001ef6f1395a501

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c275 : Closed s275 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet275 s275 (by decide +kernel)

private theorem c274 : Closed s274 :=
  splitClosed s274 42 c275 c352

private def packet176 : Nat := 0xf7b7e000f7b7e8003dedf9105001ef6fb1014f4001ef6f44b4001ef6f00007bdbb0a94c40007bdb448400f7b6f8003dedbd12d001ef6dd121000f7b6d1090007bdb50c10003ded90f10001ef6b0cd46407bdaff801ef6bfd0f500f7b5fd0c5007bdafd0b9007bdafc001ef6bec064a15623a8007bdaf448407bdaf7801ef6bdd0c100f7b5ed091007bdaf5061003ded79049003ded78000f7b5dc12419464001ef6b4404003ded68000f7b591610007bdab159424001ef6a80007bda90490003ded31093e4000f7b480003ded10c50001ef670b93c5150000f7b200007bd900001ef630f15e40007bd880001ef610ed000f7b0e0003dec34084001ef614064000f7b041440007bd7c1249d56511

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c176 : Closed s176 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet176 s176 (by decide +kernel)

private theorem c175 : Closed s175 :=
  splitClosed s175 34 c176 c274

private def packet55 : Nat := 0xf7afe0003debf41858d49e001ef5fa0007bd7e4184007bd7e0001ef5f711113579000f7afa0003debe4134001ef5ec0e565003debde000f7af7424489412001ef5ed061001ef5ec0007bd7ac2544d003debd6000f7af54254007bd7a4244003debcc22439000f7af20003debc45a4001ef5dc194254f4003debb8003debba000f7aee4294007bd76c284950007bd750910007bd740001ef5cc194a90001ef5b0b940407bd6ff80f7adff603deb7fd49541ef5bfe46140f7adfec2d4a501ef5bfc007bd6fec0245d007bd6fd051003deb7d039001ef5bd02d869088003deb7411400f7add8003deb7502d8f911800f7add0003deb73065864003deb6c11421007bd6de001ef5b74024bcc2e003deb6d0a5001ef5b505d000f7ad90450007bd6b02d6240007bd64594007bd678001ef59d045000f7acd0390007bd6502d0003deb105d0001ef570bd7d4ed

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c55 : Closed s55 :=
  validatesPacked_sound (check 218) (check_sound 218) 16 packet55 s55 (by decide +kernel)

private def packet32 : Nat := 0xf7ab80003dead1390007bd5a0001ef564564003deac8000f7ab10850007bd5704d625190003deaa0000f7aa42540007bd4c2d4f90000f7a800003de9c484b9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c32 : Closed s32 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet32 s32 (by decide +kernel)

private theorem c31 : Closed s31 :=
  splitClosed s31 49 c32 c55

private def packet2 : Nat := 0x3de9f8000f7a7d13d003de9f6000f7a7d4414007bd3e4404003de9ec3f5390003de9d1310001ef4d12d0000f7a51210007bd2e0001ef4b4034000f7a540d40007bd243540003de8c2151900003de7111

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c2 : Closed s2 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet2 s2 (by decide +kernel)

private theorem c1 : Closed s1 :=
  splitClosed s1 39 c2 c31

private theorem c0 : Closed s0 :=
  splitClosed s0 30 c1 c175


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = true)
    (e26 : c 26 = false)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    choose_compatible v8 red ⟨by decide, e56⟩
  have v10 : Compatible prefix10 c :=
    erase_compatible v9 (fun hp => Bool.false_ne_true (e26.symm.trans hp.2))
  exact c0 c red blue v10

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1.H2 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p56 p26 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 26 (by decide)).symm.trans p26)

end Heap1980

namespace Heap3963

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 3963 ≤ i ∧ i < 3964 then (0x23 >>> (8*(i-3963))) % 256 else
  if 7927 ≤ i ∧ i < 7929 then (0x252e >>> (8*(i-7927))) % 256 else
  if 15855 ≤ i ∧ i < 15859 then (0x29413015 >>> (8*(i-15855))) % 256 else
  if 31711 ≤ i ∧ i < 31719 then (0x2b1b558d3225254d >>> (8*(i-31711))) % 256 else
  if 63423 ≤ i ∧ i < 63439 then (0x314112a53c47815b343e43362912453c >>> (8*(i-63423))) % 256 else
  if 126847 ≤ i ∧ i < 126879 then (0x35221d311843453650734d734536539f3525164d20293e4c35121e3c49615783 >>> (8*(i-126847))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := erase prefix7 50

private def prefix9 : State := erase prefix8 56

private def prefix10 : State := choose prefix9 62

private def prefix11 : State := choose prefix10 30

private def s0 : State := prefix11

private def s1 : State := choose s0 34

private def s28 : State := erase s0 34

private def s29 : State := choose s28 36

private def s56 : State := erase s28 36

private def s57 : State := choose s56 40

private def s109 : State := erase s56 40

private def packet109 : Nat := 0x1ef9fe0007be7f4274003df3f4234001ef9f4214f0882007be7de001ef9f742b403df3ee800f7cfb9075007be7db06527407be7db801ef9f6d0fd00f7cfb50cd007be7d90b501ef9f66007be7d9411403df3ec40e401ef9f5c0b49d254003df3e423400f7cf98003df3e509d007be7ca001ef9f2411400f7cf8c0b495000f7cf708d214d1000f7cf6000f7cf68003df3d9051001ef9eb045254001ef9e4234003df3c8000f7cf11110007be7710d214c1001ef9de000f7cef0007be778001ef9ddc044514c400f7cee8003df3b9051001ef9db021464001ef9d40a4007be758001ef9d52d1000f7ce92990007be732611c4003df398000f7ce50cd0007be710c50003df370c1404a9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c109 : Closed s109 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet109 s109 (by decide +kernel)

private def packet57 : Nat := 0x3df37e000f7cdf4084d4c3a001ef9bd0bd007be6f6001ef9bd415400f7cde40b4007be6ec06475003df376001ef9bb0007be6eb019354007be6e42f4003df36c1d439000f7cda0003df364154001ef9ac0b45d001ef9ae0007be6b4154003df3540b4001ef9a4064000f7ccc424450007be660001ef994084000f7cc4444001ef9880007be610650003df2f0d5a4469

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c57 : Closed s57 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet57 s57 (by decide +kernel)

private theorem c56 : Closed s56 :=
  splitClosed s56 40 c57 c109

private def packet29 : Nat := 0x3df2f8001ef97c0007be5ec5949d0007be5d075000f7cba0003df2e4724001ef96c0e53d0007be5a0001ef9640e4000f7cac724ed0000f7c91510001ef9200007be448040003df1c8c501

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c29 : Closed s29 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet29 s29 (by decide +kernel)

private theorem c28 : Closed s28 :=
  splitClosed s28 36 c29 c56

private def packet1 : Nat := 0x3df1f8000f7c7d0dd0007be3d0d50003df1d0d10003df1c0000f7c6c244cd0003df1a0000f7c641540007be2c3d4c50000f7c400003df0c244bd0000f7c200003df042440001ef7c144b5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 34 c1 c28


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = false)
    (e62 : c 62 = true)
    (e30 : c 30 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e56.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    choose_compatible v9 red ⟨by decide, e62⟩
  have v11 : Compatible prefix11 c :=
    choose_compatible v10 red ⟨by decide, e30⟩
  exact c0 c red blue v11

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1.H1 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 62 (by decide)).symm.trans p62)
    ((hc 30 (by decide)).symm.trans p30)

end Heap3963

namespace Heap7929

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 7929 ≤ i ∧ i < 7930 then (0x2e >>> (8*(i-7929))) % 256 else
  if 15859 ≤ i ∧ i < 15861 then (0x2f15 >>> (8*(i-15859))) % 256 else
  if 31719 ≤ i ∧ i < 31723 then (0x303d1944 >>> (8*(i-31719))) % 256 else
  if 63439 ≤ i ∧ i < 63447 then (0x321b474625124546 >>> (8*(i-63439))) % 256 else
  if 126879 ≤ i ∧ i < 126895 then (0x3455204365255e1e291b1b0949385557 >>> (8*(i-126879))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := erase prefix7 50

private def prefix9 : State := erase prefix8 56

private def prefix10 : State := choose prefix9 62

private def prefix11 : State := erase prefix10 30

private def prefix12 : State := choose prefix11 34

private def s0 : State := prefix12

private def s1 : State := choose s0 45

private def s60 : State := erase s0 45

private def s61 : State := choose s60 46

private def s78 : State := erase s60 46

private def s79 : State := choose s78 47

private def s106 : State := erase s78 47

private def packet106 : Nat := 0xf7d7f8003df5fd0a93912c800f7d7f0007bebf8001efafdc1d4a137401efafd8007bebf50a9003df5f90a1007bebf2001efafc445400f7d7dc4249d354007bebe8001efaf909d003df5f2000f7d7c4184007bebdc12495344007bebd8003df5ec000f7d7ac0e49d007bebd6001efaf541c400f7d7a4184007bebcc14495001efaf20007bebc4464003df5dc454913340f7d77f803df5dfd0a101efaefd06103df5dfa00f7d77e418407bebbec12451007bebbd021bcd0680f7d77b80f7d77ba07bebbdd01efaef730151541efaef6c094f101efaef50a900f7d779061007bebbb04995403df5dd801efaeec00f7d776003df5dd7005004f1007bebb90d1003df5db0a1884003df5d47b4007beba8001efae9055000f7d7302d614001efae00007beb7021544c5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c106 : Closed s106 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet106 s106 (by decide +kernel)

private def packet79 : Nat := 0x7beb78001efadd0cd007beb76001efadd437400f7d6e4284007beb6c14491000f7d6c0003df5ac24405000f7d6a0003df5a41b4001efacc1847d0007beb20001efac4184000f7d5c42469

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c79 : Closed s79 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet79 s79 (by decide +kernel)

private theorem c78 : Closed s78 :=
  splitClosed s78 47 c79 c106

private def packet61 : Nat := 0x3df578000f7d5d2310007bead2090003df551910003df540000f7d4c245190003df520000f7d445d40007be9c454f1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c61 : Closed s61 :=
  validatesPacked_sound (check 218) (check_sound 218) 6 packet61 s61 (by decide +kernel)

private theorem c60 : Closed s60 :=
  splitClosed s60 46 c61 c78

private def packet1 : Nat := 0xf7d3f8003df4fd02d04400800f7d3f0003df4fb02d004f1022000f7d3d0d1000f7d3c0003df4ec34421000f7d3a0003df4e43c4001efa6c2a4a1003df4de000f7d37412400f7d370003df4db0450e400f7d368003df4d9049001efa6b045084001efa64044000f7d2c1a4910007be960001efa54234000f7d241a4000f7d200003df47021114610007be8e0001efa34454000f7d144840007be844440003df3c43451

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 45 c1 c60


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = false)
    (e62 : c 62 = true)
    (e30 : c 30 = false)
    (e34 : c 34 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e56.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    choose_compatible v9 red ⟨by decide, e62⟩
  have v11 : Compatible prefix11 c :=
    erase_compatible v10 (fun hp => Bool.false_ne_true (e30.symm.trans hp.2))
  have v12 : Compatible prefix12 c :=
    choose_compatible v11 red ⟨by decide, e34⟩
  exact c0 c red blue v12

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1H2R1.H1 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 p34 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 62 (by decide)).symm.trans p62)
    ((hc 30 (by decide)).symm.trans p30)
    ((hc 34 (by decide)).symm.trans p34)

end Heap7929

namespace Heap15861

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 15861 ≤ i ∧ i < 15862 then (0x3 >>> (8*(i-15861))) % 256 else
  if 31723 ≤ i ∧ i < 31725 then (0x72e >>> (8*(i-31723))) % 256 else
  if 63447 ≤ i ∧ i < 63451 then (0xf2e2f35 >>> (8*(i-63447))) % 256 else
  if 126895 ≤ i ∧ i < 126903 then (0x13452f4630652f55 >>> (8*(i-126895))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := erase prefix7 50

private def prefix9 : State := erase prefix8 56

private def prefix10 : State := choose prefix9 62

private def prefix11 : State := erase prefix10 30

private def prefix12 : State := erase prefix11 34

private def prefix13 : State := choose prefix12 36

private def s0 : State := prefix13

private def s1 : State := choose s0 2

private def s62 : State := erase s0 2

private def s63 : State := choose s62 6

private def s145 : State := erase s62 6

private def s146 : State := choose s145 14

private def s200 : State := erase s145 14

private def s201 : State := choose s200 18

private def s247 : State := erase s200 18

private def s248 : State := choose s247 22

private def s249 : State := choose s248 3

private def s281 : State := erase s248 3

private def s378 : State := erase s247 22

private def s379 : State := choose s378 26

private def s440 : State := erase s378 26

private def packet440 : Nat := 0x7bedffe03df6fff00f7dbffb0010f40f7dbff40d407bedff40b47081a07bedff603df6ffb00f7dbfeb0150f41efb7fd007bedff30150d407bedfec0b46107bedfee03df6ff700f7dbfdb04d0d40f7dbfd40b40f7dbfd003df6ff314905407bedfe001efb7f70150345103df6fee01efb7f7007bedfdb02d1d407bedfd417403df6fe41440f7dbf9803df6fe507501efb7f106100f7dbf704d114212e40281efb7ef807bedfbd04503df6fdd02d01efb7ed0151c206807bedfb001efb7eb10118407bedfa801efb7e90b900f7dbf30a114400f7dbec084a9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c440 : Closed s440 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet440 s440 (by decide +kernel)

private def packet379 : Nat := 0xf7dbef83df6fbee0f7dbefb40b47bedf7d40943df6fbe40841efb7dec054a10f7dbef603df6fbd40943df6fbd00f7dbef30250841efb7de007bedf770210549507bedf7601efb7dd40b40f7dbee409407bedf6c084710f7dbede03df6fb740f41efb7db40b40f7dbed40940f7dbed003df6fb302d08403df6fac0546500f7dbea003df6fa42f401efb7cc2d44d01efb7ce007bedf3418403df6f9413401efb7c409400f7dbdc04435

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c379 : Closed s379 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet379 s379 (by decide +kernel)

private theorem c378 : Closed s378 :=
  splitClosed s378 26 c379 c440

private def packet281 : Nat := 0x1efb7bf807bedefd1450110083df6f7e80f7dbdf905107bedefb0450043c40a0f7dbdf603df6f7d41741efb7be41443df6f7c80f7dbdf106107bedef704d114350f7dbdee03df6f7b41a41efb7bd41740f7dbde414407bedeec1142d3df6f77e0f7dbddf4ac47bedeef49e43df6f7743c468c0a07bedeed05d03df6f7505103df6f7400f7dbdcc2744500f7dbdb02d0947bededf81efb7b7d0350f7dbdbd02d4550481efb7b744040f7dbdb43b407beded418407beded001efb7b30b91341efb7b3807bedecd14503df6f650f101efb7b10d500f7dbd70650941501efb7ae00f7dbd7003df6f5b0f111407bedeb001efb7ab0150f401efb7a40b403df6f4800f7dbd102d007bede701509411

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c281 : Closed s281 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet281 s281 (by decide +kernel)

private def packet249 : Nat := 0x3df6f3e00f7dbcf40f407bede740d403df6f340b43df6f3780f7dbcdd0f11a30281efb79b41740f7dbcd414407bede6411403df6f2c0b42500f7dbca003df6f2413401efb78c09415007bede2001efb7840b400f7dbbc09411

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c249 : Closed s249 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet249 s249 (by decide +kernel)

private theorem c248 : Closed s248 :=
  splitClosed s248 3 c249 c281

private theorem c247 : Closed s247 :=
  splitClosed s247 22 c248 c378

private def packet201 : Nat := 0x1efb77e007beddf41963280203df6efa00f7dbbe423407beddec195e1007beddd19101efb776007beddd440403df6ee434401efb76c30569007bedda001efb7645a400f7dbac52519007bedd6001efb7542d400f7dba42b4007bedcc2a4f1003df6e6000f7db944c4007bedc446400f7db88003df6e1075001efb6f0612e451

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c201 : Closed s201 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet201 s201 (by decide +kernel)

private theorem c200 : Closed s200 :=
  splitClosed s200 18 c201 c247

private def packet146 : Nat := 0xf7db7e003df6df4566c3052007bedbd29103df6dee00f7db7b43c407bedbd434403df6de430401efb6ec28631003df6dc000f7db6c2860101efb6de007bedb7478403df6db45a401efb6d446400f7db643c4007bedac28571007bedae001efb6b446403df6d6800f7db59035007bedab0052e4007beda4284003df6cc16451001efb660007bed946a4003df6c4524001efb5c42511

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c146 : Closed s146 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet146 s146 (by decide +kernel)

private theorem c145 : Closed s145 :=
  splitClosed s145 14 c146 c200

private def packet63 : Nat := 0x7bed7e001efb5f435401efb5f0007bed7b0953443df6bdf80f7daf7d04507bed7bd00d97b1380f7daf748c407bed7b481403df6bd46b401efb5e43f400f7daec344cd007bed76001efb5d452400f7dae41a4007bed6c124c100f7dade003df6b743d401efb5b435407bed6d801efb5b506100f7dad905d007bed6b05925401efb5a8007bed69039003df6b302521401efb598007bed65071003df6b104d001efb570351d4bd001efb560007bed5433400f7daa8003df6a9051001efb53045254001efb4c174b9000f7da60003df694594001efb44274001efb400007becf09d454b5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c63 : Closed s63 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet63 s63 (by decide +kernel)

private theorem c62 : Closed s62 :=
  splitClosed s62 6 c63 c145

private def packet1 : Nat := 0x7becf8003df67c000f7d9ec254d1007becf6001efb3d45a400f7d9e43c4007becec144cd003df676000f7d9d41f4007bece41c4003df66c164c1003df66e000f7d9b428400f7d9b0003df66b201234003df664144007becc8001efb31059000f7d970350f4bd001efb2e0007becb43c4003df654284001efb24144000f7d8c644b9001efb1e0007bec74494003df634434001efb143d4001efb100007bec30392e40007bebc344b5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 2 c1 c62


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = false)
    (e62 : c 62 = true)
    (e30 : c 30 = false)
    (e34 : c 34 = false)
    (e36 : c 36 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e56.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    choose_compatible v9 red ⟨by decide, e62⟩
  have v11 : Compatible prefix11 c :=
    erase_compatible v10 (fun hp => Bool.false_ne_true (e30.symm.trans hp.2))
  have v12 : Compatible prefix12 c :=
    erase_compatible v11 (fun hp => Bool.false_ne_true (e34.symm.trans hp.2))
  have v13 : Compatible prefix13 c :=
    choose_compatible v12 red ⟨by decide, e36⟩
  exact c0 c red blue v13

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1H2R1.H2 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 p34 p36 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 62 (by decide)).symm.trans p62)
    ((hc 30 (by decide)).symm.trans p30)
    ((hc 34 (by decide)).symm.trans p34)
    ((hc 36 (by decide)).symm.trans p36)

end Heap15861

namespace Heap31725

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 31725 ≤ i ∧ i < 31726 then (0xb >>> (8*(i-31725))) % 256 else
  if 63451 ≤ i ∧ i < 63453 then (0xf41 >>> (8*(i-63451))) % 256 else
  if 126903 ≤ i ∧ i < 126907 then (0x17165f31 >>> (8*(i-126903))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := erase prefix7 50

private def prefix9 : State := erase prefix8 56

private def prefix10 : State := choose prefix9 62

private def prefix11 : State := erase prefix10 30

private def prefix12 : State := erase prefix11 34

private def prefix13 : State := erase prefix12 36

private def prefix14 : State := choose prefix13 40

private def s0 : State := prefix14

private def s1 : State := choose s0 10

private def s55 : State := erase s0 10

private def s56 : State := choose s55 14

private def s160 : State := erase s55 14

private def s161 : State := choose s160 22

private def s204 : State := erase s160 22

private def packet204 : Nat := 0x3df77f803df77fa00f7ddfe417407beefec114a901efbbfa007beefe42341efbbf9807beefe503d03df77f103501efbbf702d1d41900f7ddfa003df77e480401efbbec5c4091c20a80f7ddf7803df77dd21901efbbed1f100f7ddf51c901efbbea00f7ddf5003df77d31f106403df77cc0057900f7ddf2003df77c427401efbbdc1b5011a43df77bf81efbbdfc07beef7ec0344507beef7d03d03df77bd03501efbbdd02d2e402807beef7001efbbdb1712a403df77b000f7ddeb1711a403df77a800f7dde9201007beef317106401efbbc8007beef1201007beef0001efbbbc095710246101efbbbe007beeef4034c180200f7dddd0612e40280f7dddd803df77750b903df777400f7dddcc2e45500f7dddb02d2a401efbbb0007beeeb0611a403df775800f7ddd51c9007beee9179003df77306106401efbb98007beee50a9007beee4001efbb8c1a461003df770000f7ddbc2e41902451

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c204 : Closed s204 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet204 s204 (by decide +kernel)

private def packet161 : Nat := 0x1efbb78007beedd1f100f7ddba003df76e43c41efbb73807beedcd02503df76e502101efbb7101900f7ddb7015305c9007beeda001efbb6406403df76c800f7ddb10c1007beed701900579007beed6001efbb5427400f7dda4214007beecc1b501001efbb2000f7dd90003df763019114003df75c0b461

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c161 : Closed s161 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet161 s161 (by decide +kernel)

private theorem c160 : Closed s160 :=
  splitClosed s160 22 c161 c204

private def packet56 : Nat := 0x7beebfe01efbaff48840f7dd7f46a407beebf460403df75f45651d41a07beebee03df75f700f7dd7db00d3040f7dd7d42a43df75f580f7dd7d520d07beebe918903df75f31051841efbaf9807beebe506103df75f105901efbaf704d004b9007beebc001efbaec1847d00f7dd76003df75d45c401efbae444400f7dd6c0846900f7dd6e003df75b447401efbad42e400f7dd641f4007beeac1a42d00f7dd5e007beeaf001efbabb04547407beeae801efbab905100f7dd5b04d2e400f7dd541f4007beea41a400f7dd48003df751069001efba70510b419003df74e000f7dd3435401efba68007bee99065003df74b06131400f7dd28003df7490a9001efba306930401efba38007bee8d1a9003df745175001efba110d000f7dcf03d2f455

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c56 : Closed s56 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet56 s56 (by decide +kernel)

private theorem c55 : Closed s55 :=
  splitClosed s55 14 c56 c160

private def packet1 : Nat := 0x3df73e003df73e800f7dcf904d007bee7b0395940f7dcf7803df73dd01190a0e807bee7b486407bee7b001efb9eb0117c401efb9e418400f7dcec0e53d00f7dcee003df73b486401efb9d47c400f7dce4184007bee6c0e515001efb9a0007bee6418400f7dcc8003df731055001efb9702d0e4c5000f7dca0003df724304001efb8c2f5790007bee20001efb842f4000f7dbc30501

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 10 c1 c55


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = false)
    (e62 : c 62 = true)
    (e30 : c 30 = false)
    (e34 : c 34 = false)
    (e36 : c 36 = false)
    (e40 : c 40 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e56.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    choose_compatible v9 red ⟨by decide, e62⟩
  have v11 : Compatible prefix11 c :=
    erase_compatible v10 (fun hp => Bool.false_ne_true (e30.symm.trans hp.2))
  have v12 : Compatible prefix12 c :=
    erase_compatible v11 (fun hp => Bool.false_ne_true (e34.symm.trans hp.2))
  have v13 : Compatible prefix13 c :=
    erase_compatible v12 (fun hp => Bool.false_ne_true (e36.symm.trans hp.2))
  have v14 : Compatible prefix14 c :=
    choose_compatible v13 red ⟨by decide, e40⟩
  exact c0 c red blue v14

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1H2R1.H3 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 p34 p36 p40 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 62 (by decide)).symm.trans p62)
    ((hc 30 (by decide)).symm.trans p30)
    ((hc 34 (by decide)).symm.trans p34)
    ((hc 36 (by decide)).symm.trans p36)
    ((hc 40 (by decide)).symm.trans p40)

end Heap31725

namespace Heap31726

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 31726 ≤ i ∧ i < 31727 then (0x2b >>> (8*(i-31726))) % 256 else
  if 63453 ≤ i ∧ i < 63455 then (0x2f15 >>> (8*(i-63453))) % 256 else
  if 126907 ≤ i ∧ i < 126911 then (0x31201955 >>> (8*(i-126907))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := erase prefix7 50

private def prefix9 : State := erase prefix8 56

private def prefix10 : State := choose prefix9 62

private def prefix11 : State := erase prefix10 30

private def prefix12 : State := erase prefix11 34

private def prefix13 : State := erase prefix12 36

private def prefix14 : State := erase prefix13 40

private def s0 : State := prefix14

private def s1 : State := choose s0 42

private def s2 : State := choose s1 20

private def s19 : State := erase s1 20

private def s130 : State := erase s0 42

private def s131 : State := choose s130 46

private def s132 : State := choose s131 31

private def s193 : State := erase s131 31

private def s194 : State := choose s193 33

private def s248 : State := erase s193 33

private def s249 : State := choose s248 35

private def s281 : State := erase s248 35

private def s387 : State := erase s130 46

private def s388 : State := choose s387 48

private def s389 : State := choose s388 31

private def s435 : State := erase s388 31

private def s436 : State := choose s435 33

private def s494 : State := erase s435 33

private def s591 : State := erase s387 48

private def packet591 : Nat := 0x1efbffe007befff427407befff001efbffb04925401efbff423401efbff0007beffb0092147085a00f7dff6003df7fd423401efbfe421400f7dfec1f46907beff7e01efbfdf40a40f7dfef406407beff740249c47a07beff7601efbfdd43340f7dfee42d40f7dfee003df7fb700527495007beff508d01efbfd6007beff542740f7dfea803df7fa901901efbfd300925401efbfcc2348500f7dfe6003df7f9425401efbfc423401efbfc0007befef0952147d18401efbfb801efbfba007befee419403df7f6c1849d003df7f508d007befea001efbfa427400f7dfcc23485003df7f2000f7dfc4234007befdc2147d164d087a

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c591 : Closed s591 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet591 s591 (by decide +kernel)

private def packet494 : Nat := 0x1efbf7807befdee01efbf7b41b40f7dfbd41a41efbf7a807befde905103df7ef304919407befde001efbf771711849d07befdde01efbf7740247084207befddc01efbf76c024610f7dfbb603df7eed41d41efbf7641741efbf76007befdd703d114590f7dfbae03df7eeb40e41efbf7540a40f7dfba40640f7dfba003df7ee70190245107befdce01efbf7341d40f7dfb9417407befdc41441efbf71807befdc518103df7ee10d101efbf6f021114492540f7dfb7803df7edd0091c210807befdb41a41efbf6d807befdb522503df7ed91f101efbf6b1891840f7dfb5803df7ed502901efbf6901900f7dfb30091440f7dfb3803df7ecd09501efbf6507100f7dfb1065007befd704d1248d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c494 : Closed s494 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet494 s494 (by decide +kernel)

private def packet436 : Nat := 0x3df7ebe00f7dfaf406407befd740247084203df7eba00f7dfae419407befd6c0a46907befd6e01efbf5b41c40f7dfad419407befd6413403df7eac0a46103df7eae00f7dfab43c407befd542d40f7dfaa803df7ea902101efbf5301919401efbf4c0f45903df7e9e00f7dfa7416407befd340e407befd3001efbf4b02d0a407befd2801efbf4906900f7dfa302906403df7e8800f7dfa104d007befcf02902451

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c436 : Closed s436 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet436 s436 (by decide +kernel)

private theorem c435 : Closed s435 :=
  splitClosed s435 33 c436 c494

private def packet389 : Nat := 0x3df7e7e00f7df9f414407befcf4124b448200f7df9d0ad01efbf3a007befce414403df7e6c1149d00f7df9a00f7df9a803df7e6901901efbf3300914407befcc801efbf3103d00f7df9702912495007befca001efbf2414400f7df8c1248d003df7e2000f7df8416403df7e1800f7df85029007befc1019003df7df00914485

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c389 : Closed s389 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet389 s389 (by decide +kernel)

private theorem c388 : Closed s388 :=
  splitClosed s388 31 c389 c435

private theorem c387 : Closed s387 :=
  splitClosed s387 48 c388 c591

private def packet281 : Nat := 0x1efbefe007befbf414403df7df41247447201efbefa007befbe40f403df7dec064712b11e87befbdf83df7defc0f7df7bec044510f7df7bd0491d11887befbde81efbef790510f7df7bb0391c43df7dee80f7df7b905107befbdb0491b41efbef6807befbd901103df7deb0011a43df7deb80f7df7ad06907befbd505907befbd401efbef4c0045103df7de800f7df79c084491940f7df79803df7de510501efbef10cd00f7df7705d1849d01efbeee01efbeee807befbb911903df7ddb0291840f7df76803df7dd902101efbeeb01116407befba803df7dd400f7df74c164c100f7df730611441efbee7807befb9d0c107befb9c01efbee6c0f46101efbee505107befb9601efbee541840f7df72417407befb8c1642100f7df70003df7dbc0f41112495

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c281 : Closed s281 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet281 s281 (by decide +kernel)

private def packet249 : Nat := 0x3df7dbe00f7df6f406407befb740347084201efbedc007befb6c00469007befb505901efbed6007befb5430403df7da406401efbecc0045100f7df66003df7d9414403df7d9000f7df6305104401efbec0007befaf01100449

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c249 : Closed s249 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet249 s249 (by decide +kernel)

private theorem c248 : Closed s248 :=
  splitClosed s248 35 c249 c281

private def packet194 : Nat := 0x3df7d7e00f7df5f423407befaf41d403df7d741147084200f7df5c003df7d6c0046903df7d6e00f7df5b41d407befad41a40f7df5a803df7d6902901efbeb300517401efbeac1146101efbeae007befab41c403df7d5418401efbea408400f7df4c00459007befa6007befa6801efbe9901900f7df4b01518400f7df4408403df7d1800f7df45071007befa1061003df7cf02100449

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c194 : Closed s194 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet194 s194 (by decide +kernel)

private theorem c193 : Closed s193 :=
  splitClosed s193 33 c194 c248

private def packet132 : Nat := 0xf7df3803df7cee00f7df3b41d407bef9d41a403df7ce41740f7df39803df7ce522d01efbe711f900f7df371c50e461007bef9a001efbe6408400f7df2c04459007bef9600f7df2d803df7cb505501efbe5903d00f7df2b00d30400f7df24184007bef8c0645101efbe3e03df7c7d80f7df1f500d07bef8f900903df7c7b00530403df7c741c401efbe3418400f7df1414400f7df10003df7c3051084007bef80001efbdf0ad04449

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c132 : Closed s132 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet132 s132 (by decide +kernel)

private theorem c131 : Closed s131 :=
  splitClosed s131 31 c132 c193

private theorem c130 : Closed s130 :=
  splitClosed s130 46 c131 c387

private def packet19 : Nat := 0x3df7bf800f7defd07500f7defc003df7bec1345d00f7defa003df7be419401efbdec0f4451c20c807bef7b803df7bdc00f7def6c0f47100f7def502100f7def4003df7bcc0841101efbde6007bef79411403df7bc40f401efbddc0b4011a40f7deef803df7bbd06501efbddd03d3040080f7deee803df7bb906501efbddb03d1c401efbdd40841efbdd7807bef75d0454040880f7deeb43c407bef75430403df7ba41c401efbdcc0841101efbdce007bef73430407bef73001efbdcb03d1c401efbdc408401efbdc0007bef6f0710440112401efbdb8007bef6d02930400800f7ded408401efbda8007bef690c1003df7b302104401efbd98007bef650c1003df7b1021001efbd701100439003df7ae000f7deb4484007bef54404003df7a4304007bef48001efbd1065000f7de703d1c461

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c19 : Closed s19 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet19 s19 (by decide +kernel)

private def packet2 : Nat := 0xf7de78003df79d241001efbcd219000f7de51c90007bef1179001efbc60007bef147a4003df784724001efbbc5a551

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c2 : Closed s2 :=
  validatesPacked_sound (check 218) (check_sound 218) 6 packet2 s2 (by decide +kernel)

private theorem c1 : Closed s1 :=
  splitClosed s1 20 c2 c19

private theorem c0 : Closed s0 :=
  splitClosed s0 42 c1 c130


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = false)
    (e62 : c 62 = true)
    (e30 : c 30 = false)
    (e34 : c 34 = false)
    (e36 : c 36 = false)
    (e40 : c 40 = false)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e56.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    choose_compatible v9 red ⟨by decide, e62⟩
  have v11 : Compatible prefix11 c :=
    erase_compatible v10 (fun hp => Bool.false_ne_true (e30.symm.trans hp.2))
  have v12 : Compatible prefix12 c :=
    erase_compatible v11 (fun hp => Bool.false_ne_true (e34.symm.trans hp.2))
  have v13 : Compatible prefix13 c :=
    erase_compatible v12 (fun hp => Bool.false_ne_true (e36.symm.trans hp.2))
  have v14 : Compatible prefix14 c :=
    erase_compatible v13 (fun hp => Bool.false_ne_true (e40.symm.trans hp.2))
  exact c0 c red blue v14

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1H2R1.H4 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p30 p34 p36 p40 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 62 (by decide)).symm.trans p62)
    ((hc 30 (by decide)).symm.trans p30)
    ((hc 34 (by decide)).symm.trans p34)
    ((hc 36 (by decide)).symm.trans p36)
    ((hc 40 (by decide)).symm.trans p40)

end Heap31726

namespace Heap3965

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 3965 ≤ i ∧ i < 3966 then (0x1f >>> (8*(i-3965))) % 256 else
  if 7931 ≤ i ∧ i < 7933 then (0x2343 >>> (8*(i-7931))) % 256 else
  if 15863 ≤ i ∧ i < 15867 then (0x2b43473d >>> (8*(i-15863))) % 256 else
  if 31727 ≤ i ∧ i < 31735 then (0x2f43473d4f572f29 >>> (8*(i-31727))) % 256 else
  if 63455 ≤ i ∧ i < 63471 then (0x2929470f4f38833a532f7f733587115f >>> (8*(i-63455))) % 256 else
  if 126911 ≤ i ∧ i < 126943 then (0x254315344f411735572f322f792f3838573d353c66877b87295f7b3c0530535c >>> (8*(i-126911))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := erase prefix7 50

private def prefix9 : State := erase prefix8 56

private def prefix10 : State := erase prefix9 62

private def prefix11 : State := choose prefix10 68

private def s0 : State := prefix11

private def s1 : State := choose s0 30

private def s60 : State := erase s0 30

private def s61 : State := choose s60 34

private def s121 : State := erase s60 34

private def s122 : State := choose s121 42

private def s165 : State := erase s121 42

private def s166 : State := choose s165 46

private def s290 : State := erase s165 46

private def packet290 : Nat := 0x7bf7e000f7efd800f7efda003dfbf6442401efdfac1a459001efdf9051003dfbf2000f7efc41a4007bf7dc16449304003dfbe8000f7ef90f1000f7ef80003dfbdc164c1244007bf7b8007bf7ba001efdee44e400f7ef6c46469001efdec0007bf7ac1a459007bf7ae001efdeb41753905a003dfbd5119001efde9069000f7ef3059124007bf798007bf79a001efde6415400f7ef2c00449001efde40007bf78c04429001efde20007bf784104003dfbbc0a419424a1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c290 : Closed s290 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet290 s290 (by decide +kernel)

private def packet166 : Nat := 0x1efddfe007bf77f446403dfbbf43c401efddf40a49084200f7eefa003dfbbe43c401efddec0a46900f7eef6003dfbbd464401efdde43c400f7eeec0a45903dfbbbe00f7eeef43163282a03dfbbbc00f7eeeec0460900f7eeed191007bf775119007bf774001efddcc004f1001efddb02912407bf76f801efddbd0cd8ca0a807bf76f001efddbb08582401efddb464401efddb0007bf76b07546403dfbb5800f7eed508d007bf76908501efdda6007bf769424403dfbb4423401efdd9c214753c401efdd98007bf7650dd003dfbb10d1001efdd70cd0a441001efdd60007bf754724003dfba46a4003dfba0000f7ee70dd52451007bf73e001efdcf43c400f7ee743b400f7ee70003dfb9b04537401efdcd8007bf7350f1003dfb990ed001efdcb0dd31400f7ee58003dfb950ed001efdc90dd000f7ee30c530400f7ee38003dfb8d08d001efdc5069000f7ee105d0007bf6f051334a1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c166 : Closed s166 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet166 s166 (by decide +kernel)

private theorem c165 : Closed s165 :=
  splitClosed s165 46 c166 c290

private def packet122 : Nat := 0x7bf6f800f7edf6007bf6fb001efdbeb0cd28401efdbe416400f7edec0a559000f7edd149001efdba0007bf6e4564003dfb6c524b9003dfb6e001efdb70007bf6db011394007bf6d4344003dfb64334003dfb60000f7ed7029315390007bf6a0001efda4544000f7ecc405190001efd800007bf5c0e509

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c122 : Closed s122 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet122 s122 (by decide +kernel)

private theorem c121 : Closed s121 :=
  splitClosed s121 42 c122 c165

private def packet61 : Nat := 0x1efd7e0007bf5f4285790ba000f7ebd149000f7ebc0003dfaec524b9000f7eba000f7eba8003dfae90e5001efd730d12a4007bf5c8001efd710dd000f7eb70d128559001efd6e0007bf5b4344003dfad42a4001efd64284007bf598001efd65219000f7eb11590007bf570692e5390007bf560001efd542d4000f7ea43140007bf4c37519000f7e9e0003dfa74284001efd340a4000f7e947840007bf448240003df9c3c509

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c61 : Closed s61 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet61 s61 (by decide +kernel)

private theorem c60 : Closed s60 :=
  splitClosed s60 34 c61 c121

private def packet1 : Nat := 0x1efcf8000f7e7c0003df9ec22579000f7e7a0003df9e42a4003df9e0000f7e7709d28559001efcee0007bf3b42e4003df9d42a4001efce4284000f7e6c3c5490003df9a0000f7e64344007bf338001efccd0dd000f7e650d10007bf310cd0007bf300001efcbc004ed2e5390003df960000f7e546540007bf247e40003df8c565190003df8e0000f7e342840007bf143440007bf100001efc32192e40001efbc3c509

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 30 c1 c60


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = false)
    (e62 : c 62 = false)
    (e68 : c 68 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e56.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    erase_compatible v9 (fun hp => Bool.false_ne_true (e62.symm.trans hp.2))
  have v11 : Compatible prefix11 c :=
    choose_compatible v10 red ⟨by decide, e68⟩
  exact c0 c red blue v11

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1.H3 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p68 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 62 (by decide)).symm.trans p62)
    ((hc 68 (by decide)).symm.trans p68)

end Heap3965

namespace Heap3966

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 3966 ≤ i ∧ i < 3967 then (0x57 >>> (8*(i-3966))) % 256 else
  if 7933 ≤ i ∧ i < 7935 then (0x5d35 >>> (8*(i-7933))) % 256 else
  if 15867 ≤ i ∧ i < 15871 then (0x15033143 >>> (8*(i-15867))) % 256 else
  if 31735 ≤ i ∧ i < 31743 then (0x92a09362f434750 >>> (8*(i-31735))) % 256 else
  if 63471 ≤ i ∧ i < 63487 then (0xf2a423d0f413c7b2b49473c4f3c5542 >>> (8*(i-63471))) % 256 else
  if 126943 ≤ i ∧ i < 126975 then (0x81813c813660354d1b3c432f42633c4729494d4649424629493c426b47c92a60 >>> (8*(i-126943))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := choose prefix3 83

private def prefix5 : State := erase prefix4 32

private def prefix6 : State := erase prefix5 38

private def prefix7 : State := erase prefix6 44

private def prefix8 : State := erase prefix7 50

private def prefix9 : State := erase prefix8 56

private def prefix10 : State := erase prefix9 62

private def prefix11 : State := erase prefix10 68

private def s0 : State := prefix11

private def s1 : State := choose s0 86

private def s86 : State := erase s0 86

private def s87 : State := choose s86 92

private def s88 : State := choose s87 2

private def s147 : State := erase s87 2

private def s148 : State := choose s147 8

private def s180 : State := erase s147 8

private def s283 : State := erase s86 92

private def s284 : State := choose s283 98

private def s285 : State := choose s284 20

private def s335 : State := erase s284 20

private def s336 : State := choose s335 8

private def s417 : State := erase s335 8

private def s418 : State := choose s417 14

private def s521 : State := erase s417 14

private def packet521 : Nat := 0x7bffff807bffffa01effffe43c40f7fffec344b900f7fffd0a9007bfffd091003dfffd08900f7fff6003dfffd42e401efffe42a400f7ffec24479b0c08801efffd8007bfff50ed003dfff90a500f7ffe6003dfff943b401efffc42f400f7ffdc2945da4400f7ffd8003dfff50d1001efff90c1000f7ffb0b998401efff78007bffdd105003dffed0ed003dffec000f7ffac3b4d5001efff40007bffcc3b4bd001efff20007bffc4824003dffdc734a580469822

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c521 : Closed s521 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet521 s521 (by decide +kernel)

private def packet418 : Nat := 0x7bffbf807bffbfa01effefe43c40f7ff7ec344b900f7ff7d0a901effefa00f7ff7d003dffdf30453c403dffdec3449100f7ff7a003dffde42e401effeec2a489007bffba001effee42a400f7ff6c24479b0c08803dffdb800f7ff6d0dd01effeda007bffb643b403dffdac294d5003dffd90cd001effeb0c5a4407bffaf801effebd0754732680f7ff5e803dffd7907501effebb05d4141effebb807bffaed29d03dffd751e901effeb904500f7ff5b0093b400f7ff5435407bffab801effead0f100f7ff550ed007bffa90e5003dffd30dd2f400f7ff48003dffd11d5001effe71cd29631003dffce003dffce800f7ff39045007bff9b0093b400f7ff30003dffcb0ed354007bff90001effe30ed2f4003dffc0000f7fef11929601

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c418 : Closed s418 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet418 s418 (by decide +kernel)

private theorem c417 : Closed s417 :=
  splitClosed s417 14 c418 c521

private def packet336 : Nat := 0x1effdf8007bff7d1e92331a800f7fef41d400f7fef0003dffbb1e91a51cc9a007bff76001effdd40e656482003dffb9231001effdb17d41401effdb8007bff6d0158c920800f7fed4834007bff647a4003dffac5f4bd007bff5e001effd74226c3052003dffad291001effd526100f7feae003dffab41d401effd5417400f7fea4114007bff4c0e63100f7fe9e003dffa741d401effd341a400f7fe94174007bff44114003dff9c0e6013b400f7fe78003dff9d089b0c14800f7fe70003dff9b089a44003dff94984001effc48c4003dff88000f7fe10c10007bfef0a1804a5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c336 : Closed s336 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet336 s336 (by decide +kernel)

private theorem c335 : Closed s335 :=
  splitClosed s335 8 c336 c417

private def packet285 : Nat := 0x1effbe001effbe8007bfef9039003dff7b0151d4003dff741a51cc9a003dff76000f7fdd47a4007bfee45f400f7fdc8003dff711e9001effb717d174bd003dff6e000f7fdb47a4007bfed45f4003dff640e4001effac054d5000f7fd60007bfeb0001effab05d0e4003dff50000f7fd3039054000f7fcc5f5050001eff80000f7fc00003dfef1313c4a5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c285 : Closed s285 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet285 s285 (by decide +kernel)

private theorem c284 : Closed s284 :=
  splitClosed s284 20 c285 c335

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c283 : Closed s283 :=
  forceClosed s283 32 6 98 (by decide +kernel) c284

private def packet180 : Nat := 0x7bfdf8007bfdfa001eff7e422400f7fbec1e4f1000f7fbd0d10007bfdd0c114602801eff77800f7fbbc003dfeeec7a45d47326807bfddd801eff7751c500f7fbb917d00f7fbb8003dfeedc5f45d414007bfdd435403dfeeb800f7fbad1e9007bfdd51c5003dfee917d001eff7305d2f400f7fb98003dfee50f1001eff710d1000f7fb70c12946900f7fb7e003dfedf41748cc6a01eff6fa007bfdbe47a403dfedec17475003dfedd06947326807bfdbb801eff6ed07501eff6ec007bfdbac5f46900f7fb74003dfedcc4745d003dfedb05141403dfedb800f7fb6d0dd007bfdb50d1003dfed90cd001eff6b0c52f401eff6b8007bfdad0dd003dfed50d1001eff690cd000f7fb30c5294003dfec8000f7fb11650007bfd70453b439

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c180 : Closed s180 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet180 s180 (by decide +kernel)

private def packet148 : Nat := 0x1eff5e0007bfd74285188c2000f7fad0d10007bfd50c1001eff560007bfd5430400f7faa8003dfea90bd001eff530a5244001eff4c1c509000f7fa60003dfe94284001eff44224003dfe88000f7fa111d0007bfcf1192e501

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c148 : Closed s148 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet148 s148 (by decide +kernel)

private theorem c147 : Closed s147 :=
  splitClosed s147 8 c148 c180

private def packet88 : Nat := 0x7bfcf8003dfe7c000f7f9ec0e475000f7f9d06947326801eff3b8007bfced0c5003dfe750c1001eff390b9000f7f9b0b5294007bfcd8001eff350c1000f7f990b90007bfcb0b5414003dfe58000f7f950450007bfc9021001eff260007bfc94174003dfe44114001eff1c0e5893b4003dfe38000f7f8d0a5003dfe36000f7f8d40b63243a001eff1917d000f7f8b0a5054001eff100007bfc31893b40007bfbc7a4d5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c88 : Closed s88 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet88 s88 (by decide +kernel)

private theorem c87 : Closed s87 :=
  splitClosed s87 2 c88 c147

private theorem c86 : Closed s86 :=
  splitClosed s86 92 c87 c283

private def packet1 : Nat := 0xf7f780007bfbc000f7f79800f7f79a003dfde648c401efef2c08561001efef1151000f7f77121424a1000f7f760003dfdd4185188b2001efeea0007bfba4244003dfdcc1c509001efee60007bfb94354003dfdc4334001efedc315212a4001efed80007bfb5061462308001efed00007bfb30514c4000f7f600003dfd7115484b90003dfd60000f7f54484003dfd58000f7f550f50007bfa90dd0003dfd3105464000f7f480003dfd11150001efe70ed424c10003dfce0000f7f344840007bf944e4000f7f280003dfc91050001efe30ed4640007bf880003dfc40000f7f0cc85510000f7ef13d424d1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 86 c1 c86


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = false)
    (e62 : c 62 = false)
    (e68 : c 68 = false)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    choose_compatible v3 red ⟨by decide, e83⟩
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e56.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    erase_compatible v9 (fun hp => Bool.false_ne_true (e62.symm.trans hp.2))
  have v11 : Compatible prefix11 c :=
    erase_compatible v10 (fun hp => Bool.false_ne_true (e68.symm.trans hp.2))
  exact c0 c red blue v11

def endpointCase : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1.H4 := by
  intro r p74 p77 p80 p83 p32 p38 p44 p50 p56 p62 p68 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 62 (by decide)).symm.trans p62)
    ((hc 68 (by decide)).symm.trans p68)

end Heap3966

namespace Heap123

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 123 ≤ i ∧ i < 124 then (0x39 >>> (8*(i-123))) % 256 else
  if 247 ≤ i ∧ i < 249 then (0x4347 >>> (8*(i-247))) % 256 else
  if 495 ≤ i ∧ i < 499 then (0x452a4946 >>> (8*(i-495))) % 256 else
  if 991 ≤ i ∧ i < 999 then (0x47442d504a5a5060 >>> (8*(i-991))) % 256 else
  if 1983 ≤ i ∧ i < 1999 then (0x493c52383c315f354c435f335f776c7d >>> (8*(i-1983))) % 256 else
  if 3967 ≤ i ∧ i < 3999 then (0x4d463a35603c776b33314678736031384d46334646432b933c7e805b747d915e >>> (8*(i-3967))) % 256 else
  if 7935 ≤ i ∧ i < 7999 then (0x4f3742373e332d4c7c4636607e3a7d7a364645535b5d5d3e78466c76453e5ba04f4644442b465f6037606b8d93939b87327d6034895b436872444c635f7c3a44 >>> (8*(i-7935))) % 256 else
  if 15871 ≤ i ∧ i < 15999 then (0x313533403a5a3860402d3646295940368a6140483a506c2b851c3c2b865f8678425f373129292b29235d654766793c607d3c2860748a3e495921342b93787f8150464026435a3022635f3c7d3738785f32785c7d2b7e79618d8d9b60ab607dc14c78874d3a806060a45b43634c616c8f5e4450223e875e4a78a0803aaf7e2680 >>> (8*(i-15871))) % 256 else
  if 31743 ≤ i ∧ i < 31999 then (0x5d4633402f3c46363e2d5f7c40335c734231314942505f6025595b2b3a5b4a4d913646765e4d492b3e32733174633a5e3a23232d36522760355a63929b497c63482137315f49294825592b385d528d671c7735786178533c27735b8740327649463c375232475e477244594c3749473161292b38372621107e65425248996a604643405c3e502b7c3e35505b3a8a592f6b1f9646404c747e323131146c659145777882605e6c7e338d9b4660ab37457e1f677945608d68798723687f37603a67445b4d4c78437e80305e7c7f44526c439e9e439163877b7260666088006a30824c784c883c312778314463894a448a0031769643787b268e8a63856c3a747400 >>> (8*(i-31743))) % 256 else
  if 63487 ≤ i ∧ i < 63999 then (0x6146487c5959443c313c3e4c3e30485b402d3378372b76603a332d6067786b3a353435462930315f30605f6c32316c312f2f6146467b25465b5b4d68402f9a667428217440654a8d4937473c4a23373c406c2d782328239b665d5d783523947e52491c37159b9b662f2b2f6c2d2d66474fa13c4c5ec38053a1a412375d00667d6037243732823547324c4a2925654c29335d613825093a2650525029792c524649777e4965787b8f29781e3c230034878a7350604a0093912c262c60a23c2b854787464532634c5e3c608d6061594a316a4448937c7848a25249147c358f2c3429292538523c236c2b262b7c7c6c1a7c859b89681e72446888607d2900006337436c464443506767423a3c2b307e6c20403a215037667e67216c592f5e432319131f374d6a46776c445a40256b8726882a7d26262a33327e723863448e294486938d5c524d5c447e7444785e2d6b797e979f61609387443e87ad2200232300001597777e976037607c7f1f2f5c8d948a23674d60667c8aab9b2368b400005c003e5277307e806052683a4c232323006300000000000089a53a234343447f5200008530344c316a004c4c7f3131006c850000001f443ab4000000960027008878005d7a4c7c3080978a3078305e6389634a6330285e975e8a000000800000000034306163a53e317f7e4477000076897e92180026886c0000246c6c0000000000 >>> (8*(i-63487))) % 256 else
  if 126975 ≤ i ∧ i < 127999 then (0x2929447c4a406748296629663e3c305b3c5b4246424646463c3633603067651d372d2a73305a5a6032822f60826068853e3331602b235c7d5e5a6c6b7b78b8b8495b3568335b5f30494953465d536614503168763531684c61787e145e4449344c192b614690777b4c2b8f685d46403e5e4a61911c60742f282f285b5b280040804c364c28406c4c4c976378b872473c3a3a314d487737354d372b3e2f49375a313174506c7873942a7e32292a2b87235e785e316646668e30311b803a7d85a1353c525a2b2f354c4c372d5e7a3778802b492d40666600792c232c49612300004c00b323374f407866379c23a10049275c5c3737664f23970000000000000093525038211b5950488d7d73682538654c317d481e483131384c4c444847212c268d4c47462c8d465227260d23325228284866481729678d936c6c3e787c46007e655f85657834654426261e8f723c4768533a743c93343a533e4c0000337b7b2c937350473c268a948f8f00002300994c2e462b52001a2b521e521e2b004747474c2d6080326159662d38243547267c292d295235339163355d8d34484800611778817c7c4c8a7e5344785d4c387d7f85497c4a2400313a473a428735221d3e001d441d4421797e3a130000230000817c001021460047748100961d2e007c002281657f652629619134937e000074008e94726a61946600160000000072000022445f7480442b266142505a3563746b5a4f3a4f5078303a7c3a6c9f6c5c8a3a5a233535501750322a7778727877636300176c5a7c677838281d182329295d13880b4637402f46385a80463c297e9b7c9b5e4c37375e312438867837673c6080601d44383829341d780060793761006c6c744418445e1d1a00002e5961000011007e61442f66675c5e233e667b7c232d937244676c7b6b008aab6b760038936c931f0b2f7e3e8d6c7e389772000074453a007e877e007d000000933860000000008f00ab678f6800aa1f0b678a612c788a44788f7e15979f23447c6a9ba68d7e7d2fa500001760447f7878408d857c8a94608d3a5c44233a4a0000000044000000304943638543006323232c2330245963743a4c9161592a88433a157b0000000000000000000000000000000000630030876c158e0000970000145e00009700000000876172343a604563000000000000600052722731000061610000009791000000000000002d9100000076800000000000000000000000005200002300000000000000004ca41280261280785e993300634a4a0000520000725f97970000a87a00007a0031198e00008f8900000028000000000000009d0000000000000000007e7e003e63438f763e3014af8900007644a443000000000000008e857e80767b0000630000008a00928e0000000000236c0088000000000000000000000000 >>> (8*(i-126975))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := choose prefix4 86

private def prefix6 : State := choose prefix5 85

private def s0 : State := prefix6

private def s1 : State := choose s0 56

private def s62 : State := erase s0 56

private def s63 : State := choose s62 66

private def s131 : State := erase s62 66

private def s132 : State := choose s131 68

private def s196 : State := erase s131 68

private def packet196 : Nat := 0x1f3f800007cfd0c1362349488e200007cfc00003e7e00000f9f70fd345390003e7de0000f9f743b4d08b20007cfba0001f3ee4004000f9f6c5a4c10000f9f50b90000f9f400003e7cc3b4c90000f9f200003e7c44540001f3dc3f4d94c4000f9ef80003e7bd0d9431388003e7bd8000f9ef50c90007cf790bd0003e7bb0b13f4003e7bb8000f9eed0d50007cf750bd0007cf740001f3dcc2a4a5000f9ee60003e7b94364001f3dc4314000f9edc724b13d4000f9ed80003e7b50bd0001f3d90c90000f9eb0b13940003e7a80000f9e917900007cf3165414000f9e780003e79d0f50001f3cd0e50000f9e50fd00007cf10dd00003e770d94552100007cee00007cee80001f3b90d10000f9db0c13f40001f3b000007ceb0b13d400007ce439400007ce000001f370d13b519

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c196 : Closed s196 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet196 s196 (by decide +kernel)

private def packet132 : Nat := 0xf9be00007cdf00003e6f80000f9bdc4b49d904007cdef8001f37bd0dd000f9bdd0d90007cded0d12e720800f9bdb8003e6f6d0ed001f37b50dd000f9bd90d90007cdeb0d1274000f9bd00003e6f30fd2040003e6ec356250000f9ba00003e6e44540001f36c605ed00007cda00001f3643f40000f9ac4557d00003e6a00000f9a435400007ccc3b54500007cce00003e6700000f99b0898440001f33000007ccb06d7d400007cc476400003e5c3750d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c132 : Closed s132 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet132 s132 (by decide +kernel)

private theorem c131 : Closed s131 :=
  splitClosed s131 68 c132 c196

private def packet63 : Nat := 0x3e5fe0000f97f45140007cbf45f510ca60001f2fc00007cbec3651d0003e5f60000f97d41a40007cbe42340003e5ec2050500007cbc00001f2ec5e4d50000f97600003e5d45e40001f2e43640000f96c454c900003e5a00000f96444400007cac304ed0000f95e0000f95e80003e5792110001f2bb1d91b40001f2b42240000f9545a400007ca445400003e4c304b100003e4e00000f9347740001f26800007c9909d00003e4b11572400003e445e400003e4000000f8f0d14f4a5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c63 : Closed s63 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet63 s63 (by decide +kernel)

private theorem c62 : Closed s62 :=
  splitClosed s62 66 c63 c131

private def packet1 : Nat := 0x1f1f80003e3f60000f8fd44340007c7e44540007c7e00001f1f710d4253d0000f8fa00003e3e43f40001f1ec4553900007c7a00001f1e43f40001f1e000007c77095455310000f8ee00003e3b43d40001f1d44240000f8e443400007c6c4552d00007c6e00001f1b46240003e3680000f8d925500007c6b1792a400007c6432400003e2c4252500000f8a000003e245e400001f0c59521000007c2000001f044f400000f7c45519

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 56 c1 c62


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = true)
    (e85 : c 85 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    choose_compatible v4 red ⟨by decide, e86⟩
  have v6 : Compatible prefix6 c :=
    choose_compatible v5 red ⟨by decide, e85⟩
  exact c0 c red blue v6

def endpointCase : OMA.W315Gap112CasesH4R1H3R1.H1 := by
  intro r p74 p77 p80 p83 p86 p85 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 85 (by decide)).symm.trans p85)

end Heap123

namespace Heap249

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 249 ≤ i ∧ i < 250 then (0x28 >>> (8*(i-249))) % 256 else
  if 499 ≤ i ∧ i < 501 then (0x2f7d >>> (8*(i-499))) % 256 else
  if 999 ≤ i ∧ i < 1003 then (0x362d7e84 >>> (8*(i-999))) % 256 else
  if 1999 ≤ i ∧ i < 2007 then (0x443132497f84857e >>> (8*(i-1999))) % 256 else
  if 3999 ≤ i ∧ i < 4015 then (0x5233334937804c388072853c8c356693 >>> (8*(i-3999))) % 256 else
  if 7999 ≤ i ∧ i < 8031 then (0x6031395a3549455f3c4484874839461f84878446873bbe68877a395b7279875b >>> (8*(i-7999))) % 256 else
  if 15999 ≤ i ∧ i < 16063 then (0x674a394545495f49373b4d444d635379464d6042857a639c4a37453e2a47375f85768d667a668547893839872f506687807e7e93454747477a63608e9195384d >>> (8*(i-15999))) % 256 else
  if 31999 ≤ i ∧ i < 32127 then (0x13454d3b454747503b384a4773534d23395b4f3a4f464d5a393c97504d7329535a394f5a674a395b8778765290396866523945554766800d233960401c8d553e87787aa6895f76657c7b6a92385a3b878d5f9ba94573939849735f426a445a4772904d937692975b49471f63605e442d5a7461469a4da638957ba09a60796160 >>> (8*(i-31999))) % 256 else
  if 63999 ≤ i ∧ i < 64255 then (0x215a4653493e475a49464a46495f533e372d375a4c374c6b78474c37395e53403b1f464d49232e503b654421533c734d374697813c2353724a335a661f6b6b975584454953456a447c874d39364c384f88787a397785985a4878314cc3667655534745464746457e3b3e78726a460c221c3e404733443e333446291e3287441e7a787a8c77664c3e857878605e916a46747b6c525a369a87875a6660398f2dc38c3955932d8d918c496363479b506766635f5f935552468c765f4d186a914d550093969a46769bad66784a448f7b79634d2d1f25159760524c4d52784a3c3c5260926c795f5b8e39a66b49924d9300929f7b9fab00969498424aab602db74aa0 >>> (8*(i-63999))) % 256 else
  if 127999 ≤ i ∧ i < 128511 then (0x5a5a4a654a393b5a4847469245464672353c5079503b50793b5f5063475a425d35423c5d354d3c4c52372b464223732d462d4d4c4a3b2d2d534a66874d372c79455523504d4c39394d1f2b3e2b4a5a42374644553e5a253a465a3866464c5327005342652246a53e22382b3a485f664c6b607946667900001b6b72a1638400861e93863949384c794845355c6673483a917493653e7445423c664d3a23493900897b798f766c31337866904c918fae4836727d6729474a7247858447a6427d4d47454546474637473b4034655324930037553c5d30805ea146474a0d0a1e2a464777407e3e78445e3e404a335e193e196066445e4a1e30733e47796b401e96607278798c76728e76786646917985425084788460507a786a6a688584605044a666878e60907c8c6c7492603c9e60734660745f93674c67004550275f8e55618e7f7b495078939b7a17b1a9689598928e4d73732f5b5050a7978d483a919b3995cb4a73935593874a5a934844443689a63e4465384538009a7f004f4f385a00000000a560787e6600389274609797b1975e80665b529347909579a5667e6300002d3b373815ab2d6342abab6b5e6b4c7e387e456b4a7839914d3b4fb7b100383874748e745c794f930046744700004579166b729f000000ab9391873800000093ab94949aab63b78000000000006c0000a6a64d85a19a66000000009100000000 >>> (8*(i-127999))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := choose prefix4 86

private def prefix6 : State := erase prefix5 85

private def prefix7 : State := choose prefix6 87

private def s0 : State := prefix7

private def s1 : State := choose s0 39

private def s78 : State := erase s0 39

private def s79 : State := choose s78 46

private def s165 : State := erase s78 46

private def s166 : State := choose s165 53

private def s241 : State := erase s165 53

private def s242 : State := choose s241 67

private def s297 : State := erase s241 67

private def packet297 : Nat := 0x7d7f80003ebfc0000fafec594810001f5fc00007d7ec594497b7278000fafd80007d7ec0001f5fac3a5250001f5f91150003ebf20000fafc43a40007d7dc52511664003ebef8000fafbd115541478001f5f744b4000fafb44740007d7d44840007d7d00001f5f30f54c4001f5f38000faf9c0003ebe6c1e4e10003ebe51110001f5f11190001f5f000007d7bc594e94957d0003ebde0000faf743440007d7b44840003ebd44440007d7a80001f5e91250000faf3119384000faf380003ebcd0e90001f5e51210000faf111900007d7711130545

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c297 : Closed s297 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet297 s297 (by decide +kernel)

private def packet242 : Nat := 0x1f5df80007d77d1190007d77c0001f5dec464d10001f5dd0d90007d7760001f5dd4294000faee43b40007d76c2c4e90007d76e0001f5db4334000faed43440007d7643640003ebac375110003ebae0000faeb4514000faeb00003ebab0d94b40003eba44940007d7480001f5d112d0000fae7119484e10001f5ce00007d7347740003eb947240001f5c45e40001f5c000007d6f121594c9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c242 : Closed s242 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet242 s242 (by decide +kernel)

private theorem c241 : Closed s241 :=
  splitClosed s241 67 c242 c297

private def packet166 : Nat := 0x1f5bf8000fadfc0003eb7ec104a94822e8007d6fd8001f5bf50592c2268003eb7e42a4007d6fc8001f5bf1089000fadf7035285110007d6fa0001f5be4444001f5be00007d6f7001544e9000fadee0003eb7b42a4001f5bd4264000fade42240007d6ec1e4e10007d6ee0001f5bb41b4000fadd44c40007d6e44540003eb6c5a4d90001f5b600007d6d44840003eb644e40001f5ac3a4d100007d6a00001f5a44c40000facc484c900007d6600001f5944c40007d6580001f5950ed0000fac925900007d6318944400007d5c484c1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c166 : Closed s166 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet166 s166 (by decide +kernel)

private theorem c165 : Closed s165 :=
  splitClosed s165 53 c166 c241

private def packet79 : Nat := 0x3eafe0000fabf41d57949e0001f57d151000fabee0007d5f70001f57db2197d4001f57d47c4007d5f58001f57d504d000fabe90390007d5f3025854001f57c80007d5f10c90003eaf70e1835650007d5ee0001f57b43a4000fabd44840007d5e4444001f57980007d5e51250007d5e40001f578c0c52d0001f577121385150001f57600007d5d45240003eae44e40001f56c4c4ed0007d5be0001f56f4354000fab749040007d5b47b40003ead46640001f5645f40000faac434d900007d5600001f5548440001f55000007d531e583400007d4c7f4c500003ea600000fa9447400007d444b400003e9c484b1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c79 : Closed s79 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet79 s79 (by decide +kernel)

private theorem c78 : Closed s78 :=
  splitClosed s78 46 c79 c165

private def packet1 : Nat := 0x1f4f800007d3d2110001f4f600007d3d47640003e9e47940003e9e00000fa772957560d0000fa7600003e9d48840001f4e48c40000fa6c865fd00000fa51f90001f4be0000fa5f00003e97b1e98b4001f4bd80007d2f50e90003e9791210001f4bb0e18c40007d2e80001f4b91510000fa5b179884000fa5b80003e96d0590001f4b50b10001f4b400007d2cc8c66900007d2b0dd8640001f4a800007d290e100003e930e98440001f49800007d250b900003e912f500001f470ed835f500000fa2000007d1000001f430d184400001f3c835f1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 39 c1 c78


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = true)
    (e85 : c 85 = false)
    (e87 : c 87 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    choose_compatible v4 red ⟨by decide, e86⟩
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e85.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    choose_compatible v6 red ⟨by decide, e87⟩
  exact c0 c red blue v7

def endpointCase : OMA.W315Gap112CasesH4R1H3R1.H2 := by
  intro r p74 p77 p80 p83 p86 p85 p87 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 85 (by decide)).symm.trans p85)
    ((hc 87 (by decide)).symm.trans p87)

end Heap249

namespace Heap501

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 501 ≤ i ∧ i < 502 then (0x35 >>> (8*(i-501))) % 256 else
  if 1003 ≤ i ∧ i < 1005 then (0x3748 >>> (8*(i-1003))) % 256 else
  if 2007 ≤ i ∧ i < 2011 then (0x3946493b >>> (8*(i-2007))) % 256 else
  if 4015 ≤ i ∧ i < 4023 then (0x3b4948484d333f67 >>> (8*(i-4015))) % 256 else
  if 8031 ≤ i ∧ i < 8047 then (0x3f314a3349444c604a5b60444d73593f >>> (8*(i-8031))) % 256 else
  if 16063 ≤ i ∧ i < 16095 then (0x453145464c4c634d4a4c67824f387c5c4c4f4c444c3a427e4533638d215c3187 >>> (8*(i-16063))) % 256 else
  if 32127 ≤ i ∧ i < 32191 then (0x4927454a4d3a483a4d4440337360447d4c4c42736031614d497978456765387c4f3f375b5e60425e6a3a725c3c4d4c774f2b153a6b60334fbb3126602a426397 >>> (8*(i-32127))) % 256 else
  if 64255 ≤ i ∧ i < 64383 then (0x4d332b3849294840554655554a87265c4f463f3346651d302b8d4c4a4a2387604d3f5e3f446063877c3a497c8d3f555e4d60825c60a14d5c2f5c5f983e42768f504045443b3f4c684f445e333e6b636b744072732c444485404d5c8760772f68493e1b600b97424f7b85747c2940525c60603765609b6b4c9b602485ab528dab >>> (8*(i-64255))) % 256 else
  if 128511 ≤ i ∧ i < 128767 then (0x59332d422f3e3a534d2915494953462f594a3f264c4c254c4c332d4c3f48387c50424f60465028c24f60796712ac448c9393152c4223441f2f2f9b40736668934f44444d4060444d3c60684a7b4495598a2f493e45538e3e98493b29495e68005379784a3a5c63383044334d4f3063263e9878786a498d304daa3a0074208c9f4445505b445f50363f33455b743b637c606a4260666b6b1f3c603a60603a8e7e8d423c59872c7b5c448e3e2c682f8c735c4a593959779c607476738d4a735e00655c3a6a27736a152b97a14c3c4c1878330b828d654f76401531285c4c006863522d527c252a154c5e7e7474004c313187ab657e7e65687e8185000000ab7e98 >>> (8*(i-128511))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := choose prefix4 86

private def prefix6 : State := erase prefix5 85

private def prefix7 : State := erase prefix6 87

private def prefix8 : State := choose prefix7 89

private def s0 : State := prefix8

private def s1 : State := choose s0 52

private def s64 : State := erase s0 52

private def s65 : State := choose s64 54

private def s118 : State := erase s64 54

private def s119 : State := choose s118 56

private def s170 : State := erase s118 56

private def s171 : State := choose s170 58

private def s244 : State := erase s170 58

private def s245 : State := choose s244 62

private def s316 : State := erase s244 62

private def s317 : State := choose s316 68

private def s379 : State := erase s316 68

private def packet379 : Nat := 0x1f6fe0001f6fe8001f6fea0007dbfa4354003edfcc334b901f6fe7e007dbf9f41f403edfcf4055044d2007dbf9d0f5003edfcd0ed001f6fe50e5003edfca000fb7f24124007dbf8c054dd0007dbf70d532531003edfbe000fb7ef43b4007dbf74394c08aa007dbf76001f6fdd439400fb7ee4354007dbf6c334b9003edfb6000fb7ed43b4007dbf64354003edfac334a9001f6fd60007dbf543b4003edfa4394001f6fcc354b1007dbf3e001f6fcf42e400fb7e742b4fc4d2003edf9c000fb7e6c024ed000fb7e50e50007dbf10d5001f6fc60007dbf148c4003edf84144001f6fbc0850532521

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c379 : Closed s379 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet379 s379 (by decide +kernel)

private def packet317 : Nat := 0x7dbefe001f6fbf41e400fb7df41a4007dbef4164c089a007dbef6001f6fbd41e400fb7de41a4007dbeec164b1003edf76000fb7dd41a4007dbee4164003edf6c124a1003edf6e000fb7db43b4007dbed4374003edf64354007dbec8001f6fb10dd000fb7d70d5334b9000fb7d60003edf54354001f6fa4334007dbe98001f6fa5105000fb7d10b50007dbe70a13d4a9000fb7ce0003edf343b4001f6f94334000fb7c43940007dbdc37499

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c317 : Closed s317 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet317 s317 (by decide +kernel)

private theorem c316 : Closed s316 :=
  splitClosed s316 68 c317 c379

private def packet245 : Nat := 0x7dbdf8001f6f7d181001f6f7c0007dbdec1c5610007dbdd151001f6f760007dbdd4544003edee44e4003edee0000fb7b70814b531000fb7b60003eded4184003eded0000fb7b3089144000fb7ac28521001f6f5e0007dbd74244007dbd70001f6f5b065204007dbd68001f6f59079000fb7ab065084001f6f500007dbd30811440007dbcc285110007dbce0001f6f34414000fb794484001f6f280007dbc90f50003ede3149474003ede38000fb78d12d0007dbc51210003ede11150001f6ef0fd494c1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c245 : Closed s245 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet245 s245 (by decide +kernel)

private theorem c244 : Closed s244 :=
  splitClosed s244 62 c245 c316

private def packet171 : Nat := 0x3eddf8000fb77d0a1644308007dbbe8003eddf4000fb77cc204a1000fb77b091604007dbbd8001f6ef50a1000fb7790910007dbbb081584001f6ee80007dbb910d0003eddb125544003eddb8000fb76d1050007dbb50f50003edd90f90001f6eb1154c4000fb7580007dbac0001f6eac2052d0001f6e91510000fb730e5444000fb7380003edcd12d0003edcc0000fb72c32525000fb72e0003edcb4a44628120007db950390003edc90b10001f6e3219474000fb7180003edc50f90001f6e10950000fb6f0e5454c1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c171 : Closed s171 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet171 s171 (by decide +kernel)

private theorem c170 : Closed s170 :=
  splitClosed s170 58 c171 c244

private def packet119 : Nat := 0xfb6f80003edbd13d0003edbc0000fb6ec415390001f6dc00007db6c455310001f6da00007db643e4000fb6c8000fb6ca0003edb24b64001f6d8cab49d000fb6c60003edb14b64001f6d84ab4000fb6bcc14c94352d0001f6d600007db544540007db500001f6d31913f40001f6cc4b5250001f6ce00007db342a40003ed947240001f6c46240000fb5c32521

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c119 : Closed s119 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet119 s119 (by decide +kernel)

private theorem c118 : Closed s118 :=
  splitClosed s118 56 c119 c170

private def packet65 : Nat := 0x7daf80003ed7c0000fb5ec435310003ed7a0001f6bd00007daf30e14340007daec3e52d0003ed760000fb5d43f40007dae45d40003ed6c4b5250003ed6e0000fb5b43b40007dad44340003ed644140001f6ac4b5210001f6ae00007dab47b40003ed545f40001f6a46640000fb4c4351d0001f69e00007da744c40003ed344840001f6944e40000fb444b400007d9c47515

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c65 : Closed s65 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet65 s65 (by decide +kernel)

private theorem c64 : Closed s64 :=
  splitClosed s64 54 c65 c118

private def packet1 : Nat := 0x7d9f80003ecfc0000fb3ec4453d0000fb3d1390007d9ee0001f67b43f4000fb3d44340007d9e44440007d9e00001f67710d3e52d0003ecee0003ecee8000fb3b90c10007d9db0b53e4000fb3b00003eceb0c93a40003ece43640001f66c4e52500003ecc00000fb2c5a53100003eca00000fb245f400007d8c3252100007d8e00001f6344440000fb144c40000fb1000003ec31c93e40001f61800007d8508100003ec116100001f5f1993a51d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 52 c1 c64


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = true)
    (e85 : c 85 = false)
    (e87 : c 87 = false)
    (e89 : c 89 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    choose_compatible v4 red ⟨by decide, e86⟩
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e85.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e87.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    choose_compatible v7 red ⟨by decide, e89⟩
  exact c0 c red blue v8

def endpointCase : OMA.W315Gap112CasesH4R1H3R1.H3 := by
  intro r p74 p77 p80 p83 p86 p85 p87 p89 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 85 (by decide)).symm.trans p85)
    ((hc 87 (by decide)).symm.trans p87)
    ((hc 89 (by decide)).symm.trans p89)

end Heap501

namespace Heap502

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 502 ≤ i ∧ i < 503 then (0x5c >>> (8*(i-502))) % 256 else
  if 1005 ≤ i ∧ i < 1007 then (0x5e5e >>> (8*(i-1005))) % 256 else
  if 2011 ≤ i ∧ i < 2015 then (0x6060664c >>> (8*(i-2011))) % 256 else
  if 4023 ≤ i ∧ i < 4031 then (0x665268556a4c5b78 >>> (8*(i-4023))) % 256 else
  if 8047 ≤ i ∧ i < 8063 then (0x684c66476c55464472606a466a4d7259 >>> (8*(i-8047))) % 256 else
  if 16095 ≤ i ∧ i < 16127 then (0x6a5250786a503b2674443c52734a4746763e6c5560465078747248466637678d >>> (8*(i-16095))) % 256 else
  if 32191 ≤ i ∧ i < 32255 then (0x52504a5b4a65505272504c4c39502b38784452743748445b784a4daa4d4049727a3a365f725950466546506c5560849a79596c554a553737814644822f467946 >>> (8*(i-32191))) % 256 else
  if 64383 ≤ i ∧ i < 64511 then (0x72654c5b505d657868686a5268886750764646464a4a467f3f505f4a30558561804c3c724a475b8232784a7e4a7e74787d3c4839497d28743e42488e4d7b7e3046464a7842556549845036505f4c4845794649764a598436378c677f8860825d8838677866465f483f553b375548336c7b5f73829197346a288a2d3988462d53 >>> (8*(i-64383))) % 256 else
  if 128767 ≤ i ∧ i < 129023 then (0x4a655d506c5f5f526a6a5b8259556c767865786547524480883c8c67448828797e424a764a4a437c4d46444643841c72434a5f434a4a453535729487a6733e46724c3c4a4c787e464c594a484c557d9f2d787d4c4c676a37488a6c5b6c786c474a372d4a4c47452d4c448c74b7746c8e4548403e427f7f68472b937e6c292d296c6c42653e7884604a965f76605543607b3655592f8a4a43734943764c87369388384f505040845540556043804a2f842d824d6b367a1c728c82883688009f4478784246367872467b8248294d484d8a3b7435433f783f7b327d444414227899767a468a82827a985930922e978a3442798a917b3745459f8787343b37a0262d >>> (8*(i-128767))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := choose prefix4 86

private def prefix6 : State := erase prefix5 85

private def prefix7 : State := erase prefix6 87

private def prefix8 : State := erase prefix7 89

private def s0 : State := prefix8

private def s1 : State := choose s0 91

private def s128 : State := erase s0 91

private def s129 : State := choose s128 93

private def s130 : State := choose s129 95

private def s175 : State := erase s129 95

private def s274 : State := erase s128 93

private def s275 : State := choose s274 95

private def s276 : State := choose s275 81

private def s378 : State := erase s275 81

private def s379 : State := choose s378 101

private def s402 : State := erase s378 101

private def s403 : State := choose s402 105

private def s443 : State := erase s402 105

private def s563 : State := erase s274 95

private def s564 : State := choose s563 101

private def s642 : State := erase s563 101

private def packet642 : Nat := 0x7dfff8001f7ffd1f5000fbffd1e54543d8001f7ff43d4000fbff4494000fbff00003effb1917153c936001f7fde0007dff74464003effb42d58856e000fbfec0003effac465810007dff40001f7fcc285710003eff80000fbfdc4f591515ac94e0007dfee0001f7fb43f4000fbfd46b54492e0007dfea0003eff50000fbfd30f55c400fbfd38003eff4d201001f7fa51f5000fbfd11ad0007dfe71715e52d0007dfe60001f7f94604003eff28000fbfc91c50007dfe31ad5e40007dfdc5a53d6940007dfd80003efec0000fbfac6953d001f7f5e0007dfd74754003efeb46959055e0007dfd5181001f7f560007dfd547d4003efea4754001f7f4c695690001f7f31714940007dfc80001f7f11910001f7f000007dfbc775695159d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c642 : Closed s642 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet642 s642 (by decide +kernel)

private def packet564 : Nat := 0x3efde0000fbf747740007dfb46754491e0003efda0000fbf647740007dfac67525003efd7e000fbf5f47d4007dfaf4785054b6001f7ebc0007dfaec414dd0007dfad0b50007dfac0001f7eac355190003efd40000fbf4c515a50001f7e800007df9c515914f400fbf3f8003efcfd115001f7e7d0ed000fbf3d0d98344f8001f7e746b4003efce8000fbf3909d0007df9b081874000fbf300003efcb0ed674000fbf280003efc922d0001f7e321d4f4001f7e380007df8d09d000fbf1a0003efc642c4001f7e2c2750d0001f7e11990000fbef1457752d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c564 : Closed s564 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet564 s564 (by decide +kernel)

private theorem c563 : Closed s563 :=
  splitClosed s563 101 c564 c642

private def packet443 : Nat := 0x1f7dfe000fbeff0003efbfb085774003efbf4734001f7df46b61513649449800fbefb8007df7dc001f7df6c994e5003efbec000fbefac2c4b5000fbef909d49441803efbe7800fbef9d0c5007df7cd0a5b6d0080fbef9b803efbe6d23501f7df3521d00fbef991ed007df7cb12da94007df7c427401f7df1800fbef8c003efbe2c136d900fbef8a003efbe245c401f7df0c266a5001f7def09d005157d400fbef78003efbdd085001f7ded06545439800fbef68003efbd9085001f7deb0653d400fbef58007df7ac001f7deac47685001f7de9265000fbef3245394007df798001f7de5221000fbef120d0007df77181415d5001f7dde001f7dde8007df77910d003efbbb1053d4003efbb4394001f7dd4354001f7dd00007df7313d49400fbee78003efb9d265003efb9c000fbee6c00635001f7dcc0007df72c3161d0007df711ed0003efb71d5455c5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c443 : Closed s443 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet443 s443 (by decide +kernel)

private def packet403 : Nat := 0x1f7dbe0007df6f43152c906000fbedd11d0007df6d105000fbeda0003efb645e4001f7dac3b525000fbed60003efb54314001f7da4254000fbecc49515000fbece0003efb34544001f7d944b400fbecb8003efb2d2c1001f7d9528d000fbec90ed0007df630854240007df5c4553d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c403 : Closed s403 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet403 s403 (by decide +kernel)

private theorem c402 : Closed s402 :=
  splitClosed s402 105 c403 c443

private def packet379 : Nat := 0x1f7d780007df5d1210003efad1310003efac0000fbeac455250003efaa0000fbea44340007df4c4952d0003efa60000fbe944240007df444540003ef9c4b53d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c379 : Closed s379 :=
  validatesPacked_sound (check 218) (check_sound 218) 6 packet379 s379 (by decide +kernel)

private theorem c378 : Closed s378 :=
  splitClosed s378 101 c379 c402

private def packet276 : Nat := 0xfbe7e0003ef9f43d5208da001f7cfa0007df3e4494007df3e0001f7cf71253d511001f7cf60007df3d4494003ef9e43d4001f7cec37509000fbe760007df3b0001f7ceb0c14f4001f7ce43d4003ef9c8000fbe710d10007df370c1494f90003ef9a0000fbe645e4000fbe600003ef971094f4e10003ef960000fbe544940007df245e4003ef938000fbe4d1090007df251050003ef911110003ef900000fbe3c345254f4e9000fbe3e0007df1f0001f7c7b0593e4001f7c7439400fbe3b8007df1dc001f7c76c0453d001f7c750c5000fbe390b10007df1b09d344001f7c680007df191950003ef8b1c52f4001f7c580007df150c10003ef8924d0001f7c31512a4000fbe180003ef852950001f7c12110000fbdf0dd25519

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c276 : Closed s276 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet276 s276 (by decide +kernel)

private theorem c275 : Closed s275 :=
  splitClosed s275 81 c276 c378

private theorem c274 : Closed s274 :=
  splitClosed s274 95 c275 c563

private def packet175 : Nat := 0x7def80007defa0003ef7d0000fbdf3195434000fbdec4b5fd0007def60007def68001f7bd91e1000fbdeb1693f4001f7bd00007def322d3b4007def38001f7bcd149000fbde51310007def11190003ef771254b5dd0007deee0003ef770000fbddb0fd374000fbdd44b40007dee43b40007dee00001f7b71c5435cd000fbdbe0007dedf0001f7b7b119454001f7b743f4007dedd8001f7b75149000fbdb91310007dedb1194b4000fbdb00003ef6b1614940003ef64514001f7b380007decd1190003ef6512d0001f7b11690000fbd71cd435ad0003ef5e0000fbd742c40007deb4314000fbd680003ef591f10001f7ab1dd3640007dea80001f7a91250000fbd311d3b40001f7a000007de71455459d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c175 : Closed s175 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet175 s175 (by decide +kernel)

private def packet130 : Nat := 0x7de780003ef3c0003ef3c8000fbcf11210007de7711d365f10003ef3a0000fbce42c40007de6c3b5dd0000fbcc0000fbcc80003ef311110001f7970e1495c90000fbca00003ef244c40007de480001f79109d0000fbc72a54951500007de200003ef100000fbc30fd4640003ef080000fbc112100007ddf11543551

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c130 : Closed s130 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet130 s130 (by decide +kernel)

private theorem c129 : Closed s129 :=
  splitClosed s129 95 c130 c175

private theorem c128 : Closed s128 :=
  splitClosed s128 93 c129 c274

private def packet1 : Nat := 0x7ddf80007ddfa0001f77e4734000fbbec6b5158144d80007ddf00001f77b115794003eef78000fbbdd17d0007dded179454398007dded8001f77b5085000fbbd90650007ddeb0253d40007dde4494000fbbc80003eef120d0001f7771dd395d50003eeee0001f77700007dddb1d54940007ddd44140003eee4354000fbb980003eee517d0001f7711910000fbb71793d5c50003eede0000fbb747a4003eedd8000fbb750ed0007ddb90bd0007ddb80001f76dc3b4d58340003eed47140007dda80001f7690d50000fbb31616b40007dd980001f7651790000fbb113d00007dd71515f5a50001f75e0000fbaf00003eebb0dd7840003eeb46440003eeb00000fbab1155f40001f7500000fba800003ee9c6b5156940007dd380001f74d0d90000fba515100007dd113d00003ee71154b5950000fb9e00007dcf00001f73b0dd7840001f7347340000fb9469400007dc45a400007dc000001f6f1dd4b575

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 91 c1 c128


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = true)
    (e85 : c 85 = false)
    (e87 : c 87 = false)
    (e89 : c 89 = false)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    choose_compatible v4 red ⟨by decide, e86⟩
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e85.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e87.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  exact c0 c red blue v8

def endpointCase : OMA.W315Gap112CasesH4R1H3R1.H4 := by
  intro r p74 p77 p80 p83 p86 p85 p87 p89 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 85 (by decide)).symm.trans p85)
    ((hc 87 (by decide)).symm.trans p87)
    ((hc 89 (by decide)).symm.trans p89)

end Heap502

namespace Heap251

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 251 ≤ i ∧ i < 252 then (0x3f >>> (8*(i-251))) % 256 else
  if 503 ≤ i ∧ i < 505 then (0x4563 >>> (8*(i-503))) % 256 else
  if 1007 ≤ i ∧ i < 1011 then (0x5d4d7b4d >>> (8*(i-1007))) % 256 else
  if 2015 ≤ i ∧ i < 2023 then (0x634f4f4f814d4f73 >>> (8*(i-2015))) % 256 else
  if 4031 ≤ i ∧ i < 4047 then (0x7b4d53465346534c87534f6553737d65 >>> (8*(i-4031))) % 256 else
  if 8063 ≤ i ∧ i < 8095 then (0x814f4f48413742335f7762566346562f8d4f5b5b536183554c46415c914c4c4c >>> (8*(i-8063))) % 256 else
  if 16127 ≤ i ∧ i < 16191 then (0x8727533353413c4f555b4146483b3b3e634c7e527756537c3b2f52316a5035a1994f4d734f527e5f55446b5c60664c995045403d914c50744139521f74977848 >>> (8*(i-16127))) % 256 else
  if 32255 ≤ i ∧ i < 32383 then (0x33332d4d5b37426241413d3939272f3d3d485f523d46487f403d375b35424a835537503b8c5f556a7e564c5041348a5c006b2b8f58652b65421f3c7c39396a4278725378556b835c55834f5f8c5f65415948457f7f5c4a6a6a555e6c3d879d7c5b5b5b6652452e2c37505b1d3539004c194c993d61608b8f503d74640048783d >>> (8*(i-32255))) % 256 else
  if 64511 ≤ i ∧ i < 64767 then (0x4f4f4f4f4f534f5b4d4d4d46483b61554a5b3d46394a3050304f814627875b3352376b5b634c486b5f5f487f445b89794a333b62335362ab394c5b683b39787e5d372f504a3d238746383e3d407b42648515427b425f407c3e68364283783e26000065271f1f872b349f6a6425340b7f638342835c6882632341361f34583c7b666b78784c786c675973733d3b4d62744d736b6a50626841a18368976897318b5b4a465c463d6b65256a646a594c8d3b7e686197608e844f3a5e72aca5b1608e5c4845486b6178785e7948783348002e23af34392e50123439483589000046003d784f4fbd7b835e3d3d508faf749f7244004f0f926448810000008e763d8a0f >>> (8*(i-64511))) % 256 else
  if 129023 ≤ i ∧ i < 129535 then (0x419f53464d734d734d5b554148415397553b412f412f4831303d3d62664d3d4248584c4837467e893546487a3650348333412f41664f448217878f654c391b73405f2750444429446b4c52336b2f502f77467f4644408933425b406b253e7e9d503d395b395b5b3b393e5077238333913e3e5b3929ab482c537e3b4c6c796a003b3b2f6b2b4c4c5e465858232f6b636b3daf317f6a67463e465c9fa76c796686232323536a5087153d50a1414c7c6c61352e5c422f2f2e2f2f684061397a18680000000077771752258765879f65623638427b41427b7281272f368b2f383881875074502e50739f283a90826a746128322e2c833a5c132800414800586366007e53738f7e849c8b505b845c848a616b4550777f55654c9142ab896468746a64416b83487367a15c4c6b50416a48394865658b9f5e6b31166b6b9f482d44169f4c5250464c7f4465487f6a6b2faf6a3e1b9d795c686a41a1624242a03b3b6c8a97685c4f6b3d338e624c606c5c4f59505e5e6a877381a52cad5ca58644787248448f7878005241395c19524a8a6b845e3d44444844318a653131403100005c003561c3813e534c4c507400348aac502a000000004c5b1dab000000007c3500004f787b603a341983c9838f60974c346b748f348f00185072008383618b506476005e00003a3310484f644f81787cb7740000000000002c34008f002c39000038 >>> (8*(i-129023))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := choose prefix5 89

private def prefix7 : State := choose prefix6 32

private def s0 : State := prefix7

private def s1 : State := choose s0 62

private def s99 : State := erase s0 62

private def s100 : State := choose s99 68

private def s153 : State := erase s99 68

private def s154 : State := choose s153 92

private def s175 : State := erase s153 92

private def packet175 : Nat := 0x7e7f8001f9fee0007e7fb41a4007e7fb0001f9feb0690e4003f3fd0000fcff3039024000fcfec9e5393863280007e7f00007e7f20001f9fc4414000fcfdc45539326318fa0001f9fa0001f9fa80007e7e90a90003f3f31c94e4e18b20003f3f20001f9f900007e7e30e94c4003f3f18000fcfc50e90007e7e10950003f3ef1c94e4c98640007e7d80007e7da0001f9f642a4000fcfac5a5393862680003f3e42c40007e7c80001f9f11390000fcf7131266010001f9ee00007e7b44c40007e7b00001f9eb1315a40007e7a80001f9e91310000fcf30d9524000fcf380007e79c0001f9e6c3c4bd0001f9e511d0001f9e400007e78c3a5050000fcf000003f3bc614c94e5e900007e7600001f9d45240007e7580001f9d50e10000fce90f100007e731014e4000fce780003f39d0c90007e73a0001f9ce43a4000fce6c404bd0000fce50e100007e710ed0000fce200003f3842e40001f9bc4e51d4c589

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c175 : Closed s175 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet175 s175 (by decide +kernel)

private def packet154 : Nat := 0xfcd800007e6c00001f9ac5a50100007e6a00001f9a44040000fccc3654900007e6600001f9944740001f99000007e630e941400007e5c45539

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c154 : Closed s154 :=
  validatesPacked_sound (check 218) (check_sound 218) 5 packet154 s154 (by decide +kernel)

private theorem c153 : Closed s153 :=
  splitClosed s153 92 c154 c175

private def packet100 : Nat := 0x3f2f80000fcbd1510000fcbc00003f2ec3658900007e5c00003f2e00000fcb70e94b5790001f96e0000fcb700003f2db2b94540007e5b00001f96b0dd8b40001f9647d40000fcac765490001f95e00007e574844001f95d8000fcaec0003f2bac0046d0003f2b90890001f95b0517d40001f9547640000fca461400007e4c4553900001f92000007e4452400003f1c4e531

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c100 : Closed s100 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet100 s100 (by decide +kernel)

private theorem c99 : Closed s99 :=
  splitClosed s99 68 c100 c153

private def packet1 : Nat := 0x3f1fe0000fc7f47d40007e3f46540003f1f47767992a44644801f8fbf8007e3efd225003f1f7d105001f8fbd0e18335c8003f1f74654001f8fb45f4000fc7d47d40007e3e47740003f1ec716610003f1ee0000fc7b44f4000fc7b00003f1eb1694b40003f1e4524000fc7980007e3cc0001f8f2c8960d0001f8f11ad0000fc771dd4e63100007e3a00001f8e44c40000fc6c4e6190000fc6e00003f1b45440001f8d44e40003f1a80000fc6913900007e331455a400007e2c5260100007e2e00001f8b45440003f1680000fc5911100007e2b10d52400007e244e400007e2000001f871914c5e900001f86000007e1452400003f044e40000fc1800003f0524100001f811f100000fbf1c94c589

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 16 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 62 c1 c99


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = true)
    (e32 : c 32 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    choose_compatible v5 red ⟨by decide, e89⟩
  have v7 : Compatible prefix7 c :=
    choose_compatible v6 red ⟨by decide, e32⟩
  exact c0 c red blue v7

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H1R1.H1 := by
  intro r p74 p77 p80 p83 p86 p89 p32 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 32 (by decide)).symm.trans p32)

end Heap251

namespace Heap505

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 505 ≤ i ∧ i < 506 then (0x44 >>> (8*(i-505))) % 256 else
  if 1011 ≤ i ∧ i < 1013 then (0x454d >>> (8*(i-1011))) % 256 else
  if 2023 ≤ i ∧ i < 2027 then (0x465d5063 >>> (8*(i-2023))) % 256 else
  if 4047 ≤ i ∧ i < 4055 then (0x484d7b5252495387 >>> (8*(i-4047))) % 256 else
  if 8095 ≤ i ∧ i < 8111 then (0x495d4f63814f4f53535b53635b7b973d >>> (8*(i-8095))) % 256 else
  if 16191 ≤ i ∧ i < 16223 then (0x4d816356535d7b97874f537e53836b6a4945653f454553606b7b815b3f7b4666 >>> (8*(i-16191))) % 256 else
  if 32383 ≤ i ∧ i < 32447 then (0x4f3f634f7b4d523d553f8135815b4f5e934f5383552f6a68502f7e50503f2e6c48553f406a533d5d415f3f525f6565487b3f8179455b65795e3d607c5233a765 >>> (8*(i-32383))) % 256 else
  if 64767 ≤ i ∧ i < 64895 then (0x414142527b505356812d4f3d4f50415b493f415b63553938395b4f3787828b7499535f835f656a674d525249794d667f484028406a3d5c384f743b3d6b7473403f5556673740496b42534545539f6b843f3d3b3d415b406567816a7b937e397255553338376b489f9952839f5e8e8e373160525e337e78784965605e18767e5e >>> (8*(i-64767))) % 256 else
  if 129535 ≤ i ∧ i < 129791 then (0x535342813e63427b873f58605f566a6287608153535b4f87533d535b5540592f52563b5c495d42557b49411533385b796b87539753683d608f832848317478b478535f7e5550736155505667565f6238616b7c5c286531a78362465c62586bab7c56585f1a83553174732f5053873d613f6a7e737e3d29508381007e836479793b5b5b3f635f3b3b417b466b55935c5c3d7e5f7b4967497e5d5d5f5d48783c6c3d5b56373f3d4023376a523158656a31653b45155e7b93317e4872398984007b659365423887412b9fa74831338e3792378b58426b38485e686c7297b15e23a7285b007eaf4264603c83785e7a86465b745e42725e97a4745e817e8684000000 >>> (8*(i-129535))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := choose prefix5 89

private def prefix7 : State := erase prefix6 32

private def prefix8 : State := choose prefix7 38

private def s0 : State := prefix8

private def s1 : State := choose s0 67

private def s42 : State := erase s0 67

private def s43 : State := choose s42 68

private def s79 : State := erase s42 68

private def s80 : State := choose s79 69

private def s111 : State := erase s79 69

private def s112 : State := choose s111 71

private def s194 : State := erase s111 71

private def packet194 : Nat := 0xfd7e000fd7ef8003f5fbd0e1001fafdd0d9000fd7ed0d10007ebf50c93f13f8001fafd00007ebf30c9414000fd7e00003f5f7201405390003f5f60007ebed8001fafb50d5000fd7d90c90007ebeb0bd3d4000fd7d00003f5f3189414001faf980007ebe50ed0003f5f11050001faf71453e5310003f5ee0003f5ee8000fd7b90e10007ebdb0c9864001faf680007ebd90d90003f5eb0f97a4000fd7a80003f5e915d0001faf313d624000fd7980003f5e51790001faf11490000fd7713980521

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c194 : Closed s194 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet194 s194 (by decide +kernel)

private def packet112 : Nat := 0x3f5dfe000fd77f4714007ebbf465661912000fd77d2493e6388001faef4384001faef00007ebbb0c986400fd7778003f5ddd1c5007ebbba001faeee419400fd776c124ed007ebbb6001faeed49b401faeed0007ebbb30ed7d4007ebbac144a5001faeea0007ebba4194003f5dcc1245d0003f5db17d80401faedf8007ebb7d105003f5dbd0bdb0c08801faede8007ebb79215003f5dbb20da44003f5db498400fd76d8003f5db52c1003f5db4000fd76cc39691000fd76b261084000fd7648040007ebac2c5e90000fd7400003f5cc4c5890000fd7200003f5c45140001fadc55571

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c112 : Closed s112 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet112 s112 (by decide +kernel)

private theorem c111 : Closed s111 :=
  splitClosed s111 71 c112 c194

private def packet80 : Nat := 0x7eb780001fadd1210000fd6d1510001fada00007eb644040003f5ac3e5490003f5ae0000fd6b47a40007eb546240003f5a48040001facc5c5390000fd6600003f5948040001fac47a40001fac000007eaf25962531

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c80 : Closed s80 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet80 s80 (by decide +kernel)

private theorem c79 : Closed s79 :=
  splitClosed s79 69 c80 c111

private def packet43 : Nat := 0x3f57fe000fd5ff47d4007eaff46b4003f57f4654001fabf45f4000fd5f47767992a0001fabd2610003f57a0000fd5e45e40007eaec526490000fd5c00003f56c4e61900007eac00001faac4e60100007eaa00001faa45240000fd4c4e5e900000fd3171

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c43 : Closed s43 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet43 s43 (by decide +kernel)

private theorem c42 : Closed s42 :=
  splitClosed s42 68 c43 c79

private def packet1 : Nat := 0x1fa7800007e9d1210001fa760000fd3b00003f4eb1e93640003f4e43e40003f4e00000fd370fd445490000fd3600003f4d46940001fa646440000fd2c5a54500007e9600001fa544440000fd2452400007e8c4853d00007e8e00001fa346a40000fd145a400007e8452400003f3c62531

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 67 c1 c42


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    choose_compatible v5 red ⟨by decide, e89⟩
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    choose_compatible v7 red ⟨by decide, e38⟩
  exact c0 c red blue v8

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H1R1.H2 := by
  intro r p74 p77 p80 p83 p86 p89 p32 p38 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)

end Heap505

namespace Heap1013

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 1013 ≤ i ∧ i < 1014 then (0x44 >>> (8*(i-1013))) % 256 else
  if 2027 ≤ i ∧ i < 2029 then (0x4545 >>> (8*(i-2027))) % 256 else
  if 4055 ≤ i ∧ i < 4059 then (0x49534953 >>> (8*(i-4055))) % 256 else
  if 8111 ≤ i ∧ i < 8119 then (0x4a63554253635558 >>> (8*(i-8111))) % 256 else
  if 16223 ≤ i ∧ i < 16239 then (0x4c537b535f3b5638553f53375f48497e >>> (8*(i-16223))) % 256 else
  if 32447 ≤ i ∧ i < 32479 then (0x483f553d81535093634c6b4a652f463a593f373d5f7b5f53634c522f522f6a66 >>> (8*(i-32447))) % 256 else
  if 64895 ≤ i ∧ i < 64959 then (0x4653415d3f3b3f588d533f2f4c3f897461505048674a4c6b6a46774623683467413f37483b7b55526781812f67234c89615250614c3f296b55427f2365664263 >>> (8*(i-64895))) % 256 else
  if 129791 ≤ i ∧ i < 129919 then (0x4153553f555f5b5041596b7b3746646b3f3f5f5656597f46584a37607e74425c506b523f563b61813f5c522f525c77837466527f5f363d9f1c77586b460d835c4c5f3b4a7b48527b3d63633146425e63593393232f567f4653332b3d50393e3e4c3f4c3f56235c784a2f2f4c38003f343d673d23931f2a3d74314284813a0f67 >>> (8*(i-129791))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := choose prefix5 89

private def prefix7 : State := erase prefix6 32

private def prefix8 : State := erase prefix7 38

private def prefix9 : State := choose prefix8 44

private def s0 : State := prefix9

private def s1 : State := choose s0 67

private def s38 : State := erase s0 67

private def packet38 : Nat := 0x3f6fe0003f6fe8003f6fea000fdbfa4224007edfcc1e5690007edfb1494053c50a0007edfa0001fb7e4514007edf98003f6fcc000fdbf2c2e4f1000fdbf10e90007edf70d952515000fdbee0007edf70001fb7db0e9514001fb7d44f4000fdbe4544000fdbe00003f6f70f95251d0001fb7a00007ede44040007ede00001fb771713e52d0003f6ee0000fdbb4404000fdbb0000fdbb20003f6ec46a4001fb75c5e5613e40003f6e45440003f6e00000fdb70f1525250000fdb600003f6d48040001fb647a40000fdac625210000fdae00007ed700001fb5b13d6240003f6b00000fdab12d5e40000fda4544000fda780003f69d1cd0001fb4d1a50000fda519100007ed115500003f6710552511

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c38 : Closed s38 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet38 s38 (by decide +kernel)

private def packet1 : Nat := 0x7ecf80001fb3d1010000fd9d16100007ecd1510003f66e0003f66e8000fd9b90890007ecdb0793c40007ecd43a40007ecd00001fb331e93640003f6600000fd970f13e54900003f6400000fd8c6252100001fb000001fb0800007ec112100003f5f15d52511

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 67 c1 c38


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    choose_compatible v5 red ⟨by decide, e89⟩
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    choose_compatible v8 red ⟨by decide, e44⟩
  exact c0 c red blue v9

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H1R1.H3 := by
  intro r p74 p77 p80 p83 p86 p89 p32 p38 p44 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)

end Heap1013

namespace Heap2029

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 2029 ≤ i ∧ i < 2030 then (0x46 >>> (8*(i-2029))) % 256 else
  if 4059 ≤ i ∧ i < 4061 then (0x484c >>> (8*(i-4059))) % 256 else
  if 8119 ≤ i ∧ i < 8123 then (0x49634d45 >>> (8*(i-8119))) % 256 else
  if 16239 ≤ i ∧ i < 16247 then (0x4a637b4d4f634d60 >>> (8*(i-16239))) % 256 else
  if 32479 ≤ i ∧ i < 32495 then (0x4c207b4d87424f4f53677b4f4f63285c >>> (8*(i-32479))) % 256 else
  if 64959 ≤ i ∧ i < 64991 then (0x4d457b128d3f534c8d4f668d53623f83557b2839874f2f28555c7b4f785c4a42 >>> (8*(i-64959))) % 256 else
  if 129919 ≤ i ∧ i < 129983 then (0x4f453f4d954d175e87534f4d4f5c443f45665f73787899594c3f5c742f977442563f5d7f367c898d454f37681787825c413f4a784f152f26585c4a7a26848f22 >>> (8*(i-129919))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := choose prefix5 89

private def prefix7 : State := erase prefix6 32

private def prefix8 : State := erase prefix7 38

private def prefix9 : State := erase prefix8 44

private def prefix10 : State := choose prefix9 50

private def s0 : State := prefix10

private def s1 : State := choose s0 69

private def s68 : State := erase s0 69

private def s69 : State := choose s68 71

private def s165 : State := erase s68 71

private def s166 : State := choose s165 72

private def s181 : State := erase s165 72

private def s182 : State := choose s181 73

private def s290 : State := erase s181 73

private def packet290 : Nat := 0x3f77f8000fddfd0dd44142801fbbfb8007eefed0f9003f77f50f1001fbbf90e9001fbbf80007eefdc1f4d943548516000fddfa001fbbf58007eefd5161003f77e9155001fbbf3149414007eefc8001fbbf1169000fddf71553f539003f77de007eefbd803f77dec00fddf7ac145e900fddf79189007eefbb0e1414007eefb440400fddf68007eefb4001fbbecc33505001fbbeb0ed3e401fbbeb8007eefad1e9003f77d5189001fbbe90f9000fddf30e13d4007eef98001fbbe50f5000fddf10e50007eef70dd44531003f77be001fbbdf0007eef7b0e941403f77bd800fddef5169007eef79151003f77bb131404003f77b43f4007eef68001fbbd9131000fddeb1013c400fddeb8003f77ad151001fbbd5139000fdde91310007eef31013e400fdde78003f779d179001fbbcd171000fdde51510007eef11390007eef00001fbbbc4e5314452d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c290 : Closed s290 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet290 s290 (by decide +kernel)

private def packet182 : Nat := 0x3f777fe00fdddff462407eeeff45c40fdddfe803f777f906901fbbbfb06544401fbbbf43e400fdddf4386ef41601fbbbee007eeefb45f403f777d457401fbbbe42f403f777c800fdddf10cd007eeef70b92768500fdddee003f777b44b75747e00fdddec003f777ac4b721003f77792ed007eeef2001fbbbc42f400fddddc276851241fbbbbf807eeeefd08d7781f80fddddf467407eeeef457403f777743f401fbbbb43772344a007eeeec001fbbbac376ed001fbbb928500fdddce003f77734a15de07e007eeee519d003f777115d001fbbb70dd12415000fddda0003f77643e4001fbbac38651000fddd60003f7754334001fbba42e4001fbba00007eee712d4c5e9001fbb9e0007eee742f4003f77342a4003f7730000fddcb09d254000fddc41640007eedc1147d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c182 : Closed s182 :=
  validatesPacked_sound (check 218) (check_sound 218) 15 packet182 s182 (by decide +kernel)

private theorem c181 : Closed s181 :=
  splitClosed s181 73 c182 c290

private def packet166 : Nat := 0xfddb80003f76d2190001fbb52310003f76a0000fdda44e40007eecc3e5e90000fdd800003f75c4c589

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c166 : Closed s166 :=
  validatesPacked_sound (check 218) (check_sound 218) 5 packet166 s166 (by decide +kernel)

private theorem c165 : Closed s165 :=
  splitClosed s165 72 c166 c181

private def packet69 : Nat := 0x3f75fe000fdd7f4714007eebf45f661912000fdd7d2493e6388001fbaf4384007eebd8003f75ec000fdd7ac384099e64a8007eebd0001fbaf3009984001fbaec92511001fbaee000fdd770003f75db0517d4003f75d4774001fbae4714000fdd6c65631000fdd6e0003f75b46a4001fbad4664000fdd645e4001fbac80007eeb10950003f7571c94e619003f757e000fdd5f4a44007eeaf4924003f7574894be40a000fdd5c0003f756c2f4090003f7551dd0001fba9195007eea7e001fba9f417400fdd4f4114007eea740e4003f7534056c3022000fdd4c0003f752c02691001fba960007eea540e4003f7524054001fba8c026610001fba7231415e900007ee800001fb9c4c589

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c69 : Closed s69 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet69 s69 (by decide +kernel)

private theorem c68 : Closed s68 :=
  splitClosed s68 71 c69 c165

private def packet1 : Nat := 0x7ee780003f73c0000fdcec3e551001fb9de0007ee774624007ee770001fb9db015444003f73b0000fdceb1113e4000fdce45c40007ee6c7a549000fdcde0003f7374194001fb9b4124000fdcd4354001fb9a80007ee691a50003f7331ed2740003f72c665390001fb960000fdcb00003f72b139864001fb9580007ee550e90003f7290d90001fb931397a40003f7200000fdc7139625310001fb8e00007ee345440003f7144e40003f7100000fdc31894c40000fdbc4452d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 69 c1 c68


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    choose_compatible v5 red ⟨by decide, e89⟩
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    choose_compatible v9 red ⟨by decide, e50⟩
  exact c0 c red blue v10

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H1R1H4R1.H1 := by
  intro r p74 p77 p80 p83 p86 p89 p32 p38 p44 p50 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)

end Heap2029

namespace Heap4061

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 4061 ≤ i ∧ i < 4062 then (0x48 >>> (8*(i-4061))) % 256 else
  if 8123 ≤ i ∧ i < 8125 then (0x492b >>> (8*(i-8123))) % 256 else
  if 16247 ≤ i ∧ i < 16251 then (0x4d632f4d >>> (8*(i-16247))) % 256 else
  if 32495 ≤ i ∧ i < 32503 then (0x4f634f4f37204f5b >>> (8*(i-32495))) % 256 else
  if 64991 ≤ i ∧ i < 65007 then (0x4c454f4f5f8d4c3d3b4d224f495b6393 >>> (8*(i-64991))) % 256 else
  if 129983 ≤ i ∧ i < 130015 then (0x505b40635b873f3c675687734d37424d3f294f1b24454d42505f383b4f836337 >>> (8*(i-129983))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := choose prefix5 89

private def prefix7 : State := erase prefix6 32

private def prefix8 : State := erase prefix7 38

private def prefix9 : State := erase prefix8 44

private def prefix10 : State := erase prefix9 50

private def prefix11 : State := choose prefix10 56

private def s0 : State := prefix11

private def s1 : State := choose s0 71

private def s93 : State := erase s0 71

private def s94 : State := choose s93 72

private def s119 : State := erase s93 72

private def s120 : State := choose s119 76

private def s143 : State := erase s119 76

private def packet143 : Nat := 0x3f7bf8001fbdfc0007ef7ec3a50d511468001fbdf4494007ef7d8001fbdf510d000fdef9105001fbdf2000fdef90003f7be30795a4003f7bdc445014f4007ef7b8003f7bdc000fdef6c624f95c2428003f7bd4584001fbde4444001fbde00007ef770f95a52d003f7bbe003f7bbe800fdeef90ed007ef77b0e94941fbddef807ef77bd0098c63e80fdeef7486407ef77b480403f7bbd462401fbdde45c400fdeeec3e51501fbddde007ef77745c403f7bbb43e60e416007ef7750ed00fdeeea003f7bba483401fbddcc3b43900fdeee6007ef773001fbddcb0f983401fbddc43b400fdeedc0e41541400fdeed8003f7bb5219001fbdd9201000fdeeb189404007ef758001fbdd51c5000fdee90ed001fbdd20007ef7445c4003f7b9c3e4a53f4003f7b98000fdee51a90007ef710a90003f7b718944539

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c143 : Closed s143 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet143 s143 (by decide +kernel)

private def packet120 : Nat := 0x3f7b78000fdedd1910007ef6d1610007ef6c0001fbdac805690003f7b40000fdecc86539000fdece0003f7b341e4001fbd94164000fdec43e40007ef5c4e589

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c120 : Closed s120 :=
  validatesPacked_sound (check 218) (check_sound 218) 6 packet120 s120 (by decide +kernel)

private theorem c119 : Closed s119 :=
  splitClosed s119 76 c120 c143

private def packet94 : Nat := 0xfdeb80003f7ad199000fdeb60003f7ad4514001fbd644f4000fdeac555790001fbd400007ef4c8c5390007ef4e0001fbd344f4000fde944c40007ef444b40003f79c4e589

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c94 : Closed s94 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet94 s94 (by decide +kernel)

private theorem c93 : Closed s93 :=
  splitClosed s93 72 c94 c119

private def packet1 : Nat := 0x7ef3e0001fbcf41253907a003f79ee000fde7b4714007ef3d45f4003f79e40e401fbcf38007ef3cd20d003f79e51c5001fbcf117d000fde77039054f9000fde760003f79d41c4003f79d0000fde730291a4000fde6c284e90003f79a0000fde644e40007ef2c4c4d9000fde5e000fde5e8003f7979065001fbcbb06127401fbcbb8007ef2ed285003f7975251001fbcb90e5000fde5b015254007ef2d8001fbcb5111000fde590ed0007ef2b01523400fde578003f795d1c5001fbcad17d000fde550390007ef290150003f7931112140003f78c1f4b90001fbc600007ef14484001fbc580007ef1508d0003f7890dd0001fbc31694e40001fbbc4c4a9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 71 c1 c93


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    choose_compatible v5 red ⟨by decide, e89⟩
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    erase_compatible v9 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v11 : Compatible prefix11 c :=
    choose_compatible v10 red ⟨by decide, e56⟩
  exact c0 c red blue v11

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H1R1H4R1.H2 := by
  intro r p74 p77 p80 p83 p86 p89 p32 p38 p44 p50 p56 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)

end Heap4061

namespace Heap8125

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 8125 ≤ i ∧ i < 8126 then (0x4a >>> (8*(i-8125))) % 256 else
  if 16251 ≤ i ∧ i < 16253 then (0x4c4c >>> (8*(i-16251))) % 256 else
  if 32503 ≤ i ∧ i < 32507 then (0x4d414d4d >>> (8*(i-32503))) % 256 else
  if 65007 ≤ i ∧ i < 65015 then (0x4f424d124f3d5c99 >>> (8*(i-65007))) % 256 else
  if 130015 ≤ i ∧ i < 130031 then (0x50423c7b45630f44533d4f81664f9463 >>> (8*(i-130015))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := choose prefix5 89

private def prefix7 : State := erase prefix6 32

private def prefix8 : State := erase prefix7 38

private def prefix9 : State := erase prefix8 44

private def prefix10 : State := erase prefix9 50

private def prefix11 : State := erase prefix10 56

private def prefix12 : State := choose prefix11 62

private def s0 : State := prefix12

private def s1 : State := choose s0 73

private def s35 : State := erase s0 73

private def s36 : State := choose s35 75

private def s124 : State := erase s35 75

private def s125 : State := choose s124 76

private def s197 : State := erase s124 76

private def s198 : State := choose s197 78

private def s254 : State := erase s197 78

private def s255 : State := choose s254 79

private def s297 : State := erase s254 79

private def packet297 : Nat := 0x3f7dfe001fbeff0007efbfb10d47403f7dfd800fdf7f51c9007efbf9199003f7dfb16945550526007efbf600fdf7ed803f7dfb50b501fbefd90a100fdf7eb06545401fbefd0007efbf30ed44403f7df9807efbf3601fbefcd41c40fdf7e6418407efbf2c124cd01fbefca007efbf241e403f7df8c194c103f7df8e00fdf7e3417407efbf1414403f7df8411401fbefbc0e49d43549007efbee003f7df7000fdf7db0e947403f7df6800fdf7d916d007efbeb0f5454007efbe444407efbe7801fbef9d10500fdf7cd0f100fdf7cc003f7df2c184dd00fdf7ca003f7df2452401fbef8c444a1007efbe2001fbef8430400fdf7bc2f47943545

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c297 : Closed s297 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet297 s297 (by decide +kernel)

private def packet255 : Nat := 0x1fbef7e007efbdf45e403f7def45852050203f7def600fdf7bd458407efbde452403f7deec4851d007efbdc001fbef6c4851100fdf7b6003f7ded458401fbef6452400fdf7ac4450d000fdf79105007efbce007efbce801fbef390cd00fdf79b0c15a400fdf794524007efbc4484003f7ddc44501

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c255 : Closed s255 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet255 s255 (by decide +kernel)

private theorem c254 : Closed s254 :=
  splitClosed s254 79 c255 c297

private def packet198 : Nat := 0x7efbbe003f7ddf001fbeef8007efbbdc174a147400fdf77445400fdf770003f7ddb0f544400fdf768003f7dd90f5001fbeeb0ed404007efba8001fbee90dd000fdf730b53f403f7dcf800fdf73d051007efb9d04583905801fbee70007efb9b02d7a4007efb9417401fbee58007efb9520d003f7dc91e9001fbee305d0e401fbee38007efb8d20d003f7dc51e9001fbee105d000fdf6f03905505

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c198 : Closed s198 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet198 s198 (by decide +kernel)

private theorem c197 : Closed s197 :=
  splitClosed s197 78 c198 c254

private def packet125 : Nat := 0x7efb7e003f7dbf000fdf6fb079335448ee007efb7c001fbedec3153d00fdf6f6003f7dbd42d401fbede419401fbede0007efb770651451d003f7dba000fdf6e436401fbedc8007efb71065003f7db70513350d003f7db6000fdf6d41e4007efb6419400fdf6c8003f7db1079001fbed7065144f5003f7dae000fdf6b42d400fdf6b0003f7dab0091e400fdf6a8003f7da902d001fbed3009194003f7da0000fdf671e9144ed000fdf660003f7d94174003f7d90000fdf6305d0e4001fbec00007efaf0517a505

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c125 : Closed s125 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet125 s125 (by decide +kernel)

private theorem c124 : Closed s124 :=
  splitClosed s124 76 c125 c197

private def packet36 : Nat := 0x3f7d7fe00fdf5ff443407efaff437403f7d7f434403f7d7f000fdf5fb0d12e570902007efafc001fbebec24569001fbebd151003f7d7a000fdf5e45b4007efaec4f5390007efad121003f7d6e000fdf5b43a4007efad4374003f7d64344001fbeac2e511003f7d5e000fdf574644007efab4604003f7d54544001fbea44e4007efa98001fbea5089000fdf510790007efa707162531003f7d3e001fbe9f0007efa7b0bd29400fdf4f0003f7d3b0651d4003f7d341a4003f7d30000fdf4b05517400fdf4b8003f7d2d0a5001fbe95075000fdf49069000fdf480003f7d1c0645d0e4001fbe880007efa10490003f7cf10d11501

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c36 : Closed s36 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet36 s36 (by decide +kernel)

private theorem c35 : Closed s35 :=
  splitClosed s35 75 c36 c124

private def packet1 : Nat := 0x3f7cfe000fdf3f46a4007ef9f4664003f7cf45e56052a0007ef9d13d0003f7cd1490007ef9a0001fbe64284000fdf2c3c5390001fbe400007ef8c3c5310007ef8e0001fbe342e4000fdf146540007ef845b40007ef800001fbdf2614c52d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 73 c1 c35


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = false)
    (e62 : c 62 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    choose_compatible v5 red ⟨by decide, e89⟩
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    erase_compatible v9 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v11 : Compatible prefix11 c :=
    erase_compatible v10 (fun hp => Bool.false_ne_true (e56.symm.trans hp.2))
  have v12 : Compatible prefix12 c :=
    choose_compatible v11 red ⟨by decide, e62⟩
  exact c0 c red blue v12

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H1R1H4R1.H3 := by
  intro r p74 p77 p80 p83 p86 p89 p32 p38 p44 p50 p56 p62 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 62 (by decide)).symm.trans p62)

end Heap8125

namespace Heap8126

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 8126 ≤ i ∧ i < 8127 then (0x45 >>> (8*(i-8126))) % 256 else
  if 16253 ≤ i ∧ i < 16255 then (0x5d2b >>> (8*(i-16253))) % 256 else
  if 32507 ≤ i ∧ i < 32511 then (0x15482f4f >>> (8*(i-32507))) % 256 else
  if 65015 ≤ i ∧ i < 65023 then (0x930421b374c5356 >>> (8*(i-65015))) % 256 else
  if 130031 ≤ i ∧ i < 130047 then (0xf303649300f0f7b3b1b4d6363774228 >>> (8*(i-130031))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := choose prefix5 89

private def prefix7 : State := erase prefix6 32

private def prefix8 : State := erase prefix7 38

private def prefix9 : State := erase prefix8 44

private def prefix10 : State := erase prefix9 50

private def prefix11 : State := erase prefix10 56

private def prefix12 : State := erase prefix11 62

private def s0 : State := prefix12

private def s1 : State := choose s0 68

private def s2 : State := choose s1 42

private def s35 : State := erase s1 42

private def s36 : State := choose s35 46

private def s104 : State := erase s35 46

private def s105 : State := choose s104 54

private def s144 : State := erase s104 54

private def s257 : State := erase s0 68

private def s258 : State := choose s257 92

private def s341 : State := erase s257 92

private def s342 : State := choose s341 98

private def s343 : State := choose s342 20

private def s365 : State := erase s342 20

private def s366 : State := choose s365 8

private def s402 : State := erase s365 8

private def packet402 : Nat := 0x3f7fffe00fdffff40b51ccb201fbfffd10500fdfffd0ed01fbfffa007efffe41d403f7ffec0b4d5003f7ffd0bdb0c08800fdfff0003f7ffb101a44007efff0001fbffb0f18c401fbffb800fdffdc003f7ff6c0550500fdffda003f7ff6411401fbffac024ed001fbff90d5003f7ff2000fdffc429400fdffc0003f7fef0a5174bd804698220fdffbfe03f7feff42341fbff7f41d40fdffbf41a51ccb201fbff7d10501fbff7c007effdec0b4ed03f7fef600fdffbd4c5407effde4a7403f7feec7a4d501fbff76007effdd43b407effdd001fbff7319529403f7fee000fdffb7105174bdb0c08800fdffb0003f7feb0f198400fdffa8003f7fe9101001fbff30f18c400fdff98003f7fe50ed001fbff10d5001fbff00007effbc294bd80439

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c402 : Closed s402 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet402 s402 (by decide +kernel)

private def packet366 : Nat := 0x7effbe001fbfef423400fdff741d4007effb41a51ccb2001fbfec0007effac17505000fdff4001fbfe9800fdff4c003f7fd2c41469007effa4001fbfe8c4145d001fbfe70450b4ed000fdff20003f7fc4484007eff88001fbfe1231000fdfef201404bd

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c366 : Closed s366 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet366 s366 (by decide +kernel)

private theorem c365 : Closed s365 :=
  splitClosed s365 8 c366 c402

private def packet343 : Nat := 0x3f7fbe000fdfef4234007eff741d4003f7fb41a51ccb2000fdfec0003f7fac5f5050007eff40001fbfcc3c4d50007eff20001fbfc43c4000fdfdc484bd

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c343 : Closed s343 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet343 s343 (by decide +kernel)

private theorem c342 : Closed s342 :=
  splitClosed s342 20 c343 c365

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c341 : Closed s341 :=
  forceClosed s341 32 6 98 (by decide +kernel) c342

private def packet258 : Nat := 0xfdfdf8003f7f7d039001fbfbd021000fdfdd0093b32c8007efee8001fbfb9021000fdfdb009354007efed8001fbfb5051000fdfd90390007efeb0212f400fdfd78003f7f5d1251a6028007efeb4144003f7f54084003f7f50000fdfd30fd024001fbfa00007efe710d0e505000fdfce000fdfce8003f7f390d1001fbf9b0c1084007efe68007efe6a001fbf9a429401fbf9a0007efe670a51748d001fbf980007efe5c1747502400fdfcb8003f7f2d0e9001fbf950d9000fdfc90d10007efe30c10e4007efe38001fbf8d231000fdfc520d000fdfc40003f7f0c834a50003f7ef1e91a51d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c258 : Closed s258 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet258 s258 (by decide +kernel)

private theorem c257 : Closed s257 :=
  splitClosed s257 92 c258 c341

private def packet144 : Nat := 0x7efdff801fbf7fd0c100fdfbfd0a100fdfbfc003f7efec284911e416803f7efe800fdfbf909100fdfbf8003f7efdc244791a407efdfb801fbf7ed0653021c803f7efd428401fbf7e424401fbf7e0007efdf70911e45952422801fbf7d801fbf7da007efdf6416407efdf6001fbf7d71a9124a1007efdf4001fbf7cc28491007efdf2001fbf7c428400fdfbdc244794e400fdfbd8003f7ef51215e426803f7ef5800fdfbd50f100fdfbd4003f7ef4c1e4c1007efde8001fbf79c514a152401fbf79801fbf79a007efde6410403f7ef2c044f1003f7ef10d1001fbf770a14e489003f7eee001fbf770007efddb04928401fbf768007efdd9059003f7eeb019244003f7ee422400fdfb98003f7ee50cd003f7ee4000fdfb8c0c4b500fdfb8e003f7ee34ac401fbf71490400fdfb84664007efdbc3c4ad1e4e9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c144 : Closed s144 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet144 s144 (by decide +kernel)

private def packet105 : Nat := 0xfdfb7800fdfb7a003f7ede410403f7ede000fdfb770a50a491003f7edc000fdfb6c4c489000fdfb5079003f7ed6001fbf6b0007efdab05d244007efda4224003f7ecc1e459003f7ece000fdfb344b4007efd94494003f7ec4484007efd88001fbf61065000fdfaf04947469

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c105 : Closed s105 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet105 s105 (by decide +kernel)

private theorem c104 : Closed s104 :=
  splitClosed s104 54 c105 c144

private def packet36 : Nat := 0x7efd7e001fbf5f455400fdfaf45440fdfaf7803f7ebdd0a592737807efd7b48b403f7ebd47d407efd7a801fbf5e907500fdfaf30514540fdfaf3803f7ebcd06d01fbf5e505900fdfaf1045007efd7703137549003f7eba000fdfae4524007efd6c3a545003f7eb6000fdfad4614007efd6445400fdfac8003f7eb1045001fbf57031375390007efd40001fbf4c4e531003f7e9e000fdfa745e400fdfa70003f7e9b0314e4003f7e943a4001fbf44364001fbf400007efcf0316252d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c36 : Closed s36 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet36 s36 (by decide +kernel)

private theorem c35 : Closed s35 :=
  splitClosed s35 46 c36 c104

private def packet2 : Nat := 0x3f7e78000fdf9d0d90007efcd0b9000fdf9a0003f7e644f4001fbf2c4c589001fbf2e0007efcb4664007efcb0001fbf2b1152e4007efca8001fbf29199000fdf930b91e4000fdf8c765490003f7e20000fdf844140007efbc55539

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c2 : Closed s2 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet2 s2 (by decide +kernel)

private theorem c1 : Closed s1 :=
  splitClosed s1 42 c2 c35

private theorem c0 : Closed s0 :=
  splitClosed s0 68 c1 c257


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = true)
    (e32 : c 32 = false)
    (e38 : c 38 = false)
    (e44 : c 44 = false)
    (e50 : c 50 = false)
    (e56 : c 56 = false)
    (e62 : c 62 = false)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    choose_compatible v5 red ⟨by decide, e89⟩
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e32.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e38.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e44.symm.trans hp.2))
  have v10 : Compatible prefix10 c :=
    erase_compatible v9 (fun hp => Bool.false_ne_true (e50.symm.trans hp.2))
  have v11 : Compatible prefix11 c :=
    erase_compatible v10 (fun hp => Bool.false_ne_true (e56.symm.trans hp.2))
  have v12 : Compatible prefix12 c :=
    erase_compatible v11 (fun hp => Bool.false_ne_true (e62.symm.trans hp.2))
  exact c0 c red blue v12

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H1R1H4R1.H4 := by
  intro r p74 p77 p80 p83 p86 p89 p32 p38 p44 p50 p56 p62 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 32 (by decide)).symm.trans p32)
    ((hc 38 (by decide)).symm.trans p38)
    ((hc 44 (by decide)).symm.trans p44)
    ((hc 50 (by decide)).symm.trans p50)
    ((hc 56 (by decide)).symm.trans p56)
    ((hc 62 (by decide)).symm.trans p62)

end Heap8126

namespace Heap507

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 507 ≤ i ∧ i < 508 then (0x4c >>> (8*(i-507))) % 256 else
  if 1015 ≤ i ∧ i < 1017 then (0x4f30 >>> (8*(i-1015))) % 256 else
  if 2031 ≤ i ∧ i < 2035 then (0x503e338b >>> (8*(i-2031))) % 256 else
  if 4063 ≤ i ∧ i < 4071 then (0x523b53553f4f8c3f >>> (8*(i-4063))) % 256 else
  if 8127 ≤ i ∧ i < 8143 then (0x533f3f5261665f83364f53668d664752 >>> (8*(i-8127))) % 256 else
  if 16255 ≤ i ∧ i < 16287 then (0x5564455b4752603f68646447463d8a623943503555475c788f415c5343605050 >>> (8*(i-16255))) % 256 else
  if 32511 ≤ i ∧ i < 32575 then (0x594368473943606053393d5b7c3d3d5b76665039683f3d3d5033396291686436454f47465239297359473f557a72689191843f5b60764f47535b595053392d73 >>> (8*(i-32511))) % 256 else
  if 65023 ≤ i ∧ i < 65151 then (0x564347835e473f77304353876a735e732b3d483d405b6060835c47454545606084667e47463935875250333d4250293c3c3f3f2129797e6c6a2f6233687733643c4347464f465f4f5341522a256483435b43412f5f6b25368464785588559f3f948788864350507a62523684507f3f363300591736395b6160665c602873a01f >>> (8*(i-65023))) % 256 else
  if 130047 ≤ i ∧ i < 130303 then (0x474347463b367c8766786b553d743f83364341763b777f603d735f91627878918f5f2b36612b466b465940483d6b6278913d6c3f3f3a472e5360362e386b62915c30625076503d3d826c3547293f9180616c477e363429436a50643f253a112f645b3d29395b6c8325337e5c7758647f6233368766743c7e66338682422f000043474752435050135339722d64385b2560645f786b312c46395350365b9139285643475f6b5b3683916a3e462d462f297f646a3e367a643e64738c7e9784151f95877b43867266834746521b583f6bba6a8461436a727273554795834350552d0041000052460060289f436c587246665e786a1a6673367378737884786c3939 >>> (8*(i-130047))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := erase prefix5 89

private def prefix7 : State := choose prefix6 92

private def prefix8 : State := choose prefix7 73

private def s0 : State := prefix8

private def s1 : State := choose s0 75

private def s56 : State := erase s0 75

private def s57 : State := choose s56 78

private def s84 : State := erase s56 78

private def packet84 : Nat := 0xfe7fe000fe7fe8003f9ff90a9001fcffb079404001fcff43c4000fe7f44655c52a0007f3fa0001fcfe43c4000fe7ec425550007f3f60001fcfd43c4001fcfd00007f3f3091464001fcfc80007f3f104d0003f9f7115425610003f9f60000fe7d43a4007f3eb8001fcfad09d000fe7d50650007f3e90490003f9f30d54640007f3e00001fcf7209425510000fe7a00003f9e4674000fe7980003f9e50f10001fcf10f90000fe77119635490007f3be0001fcef43b4000fe774354000fe7700003f9db1092f40003f9d43840001fce4444000fe7380003f9cd0f10001fce51a50000fe7117d00007f371693e54500007f360000fe6d80003f9b51810001fcd911d0000fe6b0e14640003f9a80000fe690f10000fe6800003f99c5a5453e40007f3380003f99c0000fe66c3c6090000fe651ed00007f3117d00003f971453a53d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c84 : Closed s84 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet84 s84 (by decide +kernel)

private def packet57 : Nat := 0x7f2f8000fe5f60003f97d4214001fcbe41a4000fe5ec2f60d0000fe5d1d500007f2d19d00003f9518100001fc91490000fe4e00003f9344f40001fc944540000fe445e400007f1c544f5

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c57 : Closed s57 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet57 s57 (by decide +kernel)

private theorem c56 : Closed s56 :=
  splitClosed s56 78 c57 c84

private def packet1 : Nat := 0x7f1f80003f8fc0000fe3ec464ed0000fe3d1110000fe3c00003f8ec4e4e10000fe3a00003f8e44640001fc6c424d50000fe360001fc6d80007f1b509d0003f8d91790001fc6b1015140007f1a80001fc691450000fe330e14f40000fe2c4e4f900007f1600001fc545440000fe2452400007f0c4e4c90000fe1e00003f8749040001fc348e40000fe148c400007f048b400003f7c8a4bd

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 75 c1 c56


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = false)
    (e92 : c 92 = true)
    (e73 : c 73 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    choose_compatible v6 red ⟨by decide, e92⟩
  have v8 : Compatible prefix8 c :=
    choose_compatible v7 red ⟨by decide, e73⟩
  exact c0 c red blue v8

def endpointCase : OMA.W315Gap112CasesH4R1H4R1.H2 := by
  intro r p74 p77 p80 p83 p86 p89 p92 p73 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 92 (by decide)).symm.trans p92)
    ((hc 73 (by decide)).symm.trans p73)

end Heap507

namespace Heap508

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 508 ≤ i ∧ i < 509 then (0x4c >>> (8*(i-508))) % 256 else
  if 1017 ≤ i ∧ i < 1019 then (0x4f4f >>> (8*(i-1017))) % 256 else
  if 2035 ≤ i ∧ i < 2039 then (0x5050505c >>> (8*(i-2035))) % 256 else
  if 4071 ≤ i ∧ i < 4079 then (0x52415242523f6646 >>> (8*(i-4071))) % 256 else
  if 8143 ≤ i ∧ i < 8159 then (0x53434537585f4766533f476b7a446266 >>> (8*(i-8143))) % 256 else
  if 16287 ≤ i ∧ i < 16319 then (0x5548455f47373b3d5c7e623d45666283553f435f373939626162504677667844 >>> (8*(i-16287))) % 256 else
  if 32575 ≤ i ∧ i < 32639 then (0x4747466648537f8d42393b473f77604848465b5f5c643942483d6236646179395947375c535f5360534536365263667e7f506a733e3d50333f667650487a5033 >>> (8*(i-32575))) % 256 else
  if 65151 ≤ i ∧ i < 65279 then (0x43464648445c5646443f3f42873d7953483f48803f3d5f7747463f8d445b368246623e6a77735542446a466a35424364463d386246483d80687a483b7e6332295b433f36473366722f41874244645c73233d536b45342c805c7f73845e7e768984626439645f7b7e4762833e643f3f35388c3e503e72552e368a826135363f34 >>> (8*(i-65151))) % 256 else
  if 130303 ≤ i ∧ i < 130559 then (0x415f5f3c3f3f5660455664426443556a3f3f3b533b6b56808f7379733d8f3e64443f3b4661557746473d46463b46387b53393a5b872989527c5b6b614221629f646466644062792438666c6a3744485953647446286c74483b30465848625877405b5b622e3652793a6c3983442ea17e6c7e728d8484477788917b29363f3b735641477f375b452d4333306b5e84664223413c487f623c7e5c415e3e62368f36415f3c3c4136632330662a2d45667746666389735bb172a060728389663d8d993e3e6a48626235625846537e5b648a885362688836353677373f3783362929182a9a9a365f5f648300728483373e2a827a7a842663638d7b3e36838c00341882 >>> (8*(i-130303))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := erase prefix5 89

private def prefix7 : State := choose prefix6 92

private def prefix8 : State := erase prefix7 73

private def s0 : State := prefix8

private def s1 : State := choose s0 75

private def s2 : State := choose s1 78

private def s31 : State := erase s1 78

private def s32 : State := choose s31 79

private def s69 : State := erase s31 79

private def s188 : State := erase s0 75

private def s189 : State := choose s188 78

private def s254 : State := erase s188 78

private def s255 : State := choose s254 79

private def s256 : State := choose s255 64

private def s305 : State := erase s255 64

private def s306 : State := choose s305 68

private def s341 : State := erase s305 68

private def s435 : State := erase s254 79

private def s436 : State := choose s435 81

private def s518 : State := erase s435 81

private def packet518 : Nat := 0x7f7fe0001fdff43c4003fbfe8000feff90a90007f7fb099404001fdfe80007f7f91c90003fbfb1794251c51a0007f7f60001fdfd4774000fefe45e40007f7ec45519551488001fdfb8000fefdc0003fbf6c424d90003fbf50f9471458003fbf58000fefd51010007f7e90e90003fbf30f945400fefcf8003fbf3d11500fefcf6003fbf3d45d401fdf9e457400fefcec4550d000fefcd105003fbf36000fefcd4454007f7e64434003fbf2c414fd0007f7e40001fdf8c455550003fbf00000fefbc5f51d465510003fbee0001fdf700007f7db15544400fefb78003fbedd1ad001fdf6d19d000fefb518d5d2458001fdf645b4000fefac5550d000fefae0003fbeb44357491e0007f7d5155001fdf560007f7d54694003fbea4654001fdf4c5d58d000fefa60003fbe94354001fdf44324000fef9c4156d4540007f7c80003fbe40000fef8c425550000fef719547549

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c518 : Closed s518 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet518 s518 (by decide +kernel)

private def packet436 : Nat := 0x1fdefe0007f7bf43a4003fbdf4384001fdef4344001fdef00007f7bb0c53e51450a001fdeee0007f7bb43b4003fbdd4384001fdee42f4007f7b98001fdee50bd000fef710a10007f7b70853e50d0003fbda0000fef643a4001fdec80007f7b11010003fbd71493e51d0003fbd60000fef543a40007f7a43e4001fde980007f7a50a10003fbd11550001fde7105525110007f79e0001fde742e4000fef348e4000fef300007f7980001fde5c1e5c98640007f7900003fbc80000fef1c724f17e4000fef180003fbc50f10001fde11e10003fbc20000fef043d40007f77c526315e509

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c436 : Closed s436 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet436 s436 (by decide +kernel)

private theorem c435 : Closed s435 :=
  splitClosed s435 81 c436 c518

private def packet341 : Nat := 0x7f77fe001fddff45a400feeff43c4f8cbe001fddfd0e1001fddfc0007f77ec3a4d5000feefc0003fbbec3c4bd451408007f77d8001fddf50f9001fddf40007f77cc3e4f10007f77b0e9434001fdde80007f7790e9001fdde60007f77943c4003fbbc4374001fdddc284f9474000feee80007f7740001fddcc3c4e90007f7720001fddc43f4001fddc00007f76f0e1454f9414007f76f8001fddbd07d6a52e800feede8003fbb7907d001fddbb069654007f76e8001fddb90d5000feedb0bd334003fbb68000feed90d50007f76b0bd604001fdda80007f7691690003fbb3151474001fdd98000feecc0003fbb2c174950003fbb11d90003fbb00000feebc455fd38519

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c341 : Closed s341 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet341 s341 (by decide +kernel)

private def packet306 : Nat := 0x1fdd78001fdd7a0007f75e4284003fbaec265490003fbad1190003fbac0000feeac3c4f9000feeae0003fbab4514001fdd54334000feea4454000feea00003fba71153c4e90007f74e0001fdd34164000fee943a40007f7445e40003fb9c464d9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c306 : Closed s306 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet306 s306 (by decide +kernel)

private theorem c305 : Closed s305 :=
  splitClosed s305 68 c306 c341

private def packet256 : Nat := 0xfee78000fee7a0003fb9e4264001fdcec1e5490007f73a0001fdce4334001fdce00007f7370b538519000fee6e0003fb9b42a4003fb9b0000fee6b0c1274000fee643940007f72c454f90003fb960000fee548640007f7243e40007f7200001fdc7231764e90007f71e0001fdc74274000fee347b40007f7144340003fb845f40001fdbc3c4d9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c256 : Closed s256 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet256 s256 (by decide +kernel)

private theorem c255 : Closed s255 :=
  splitClosed s255 64 c256 c305

private theorem c254 : Closed s254 :=
  splitClosed s254 79 c255 c435

private def packet189 : Nat := 0xfedf80003fb7d18d6124590c90e0003fb7c0001fdbe00007f6f7055635150001fdbc0000fede00003fb7718d6151d0003fb760000fedd43f40007f6e43d40007f6e00003fb700000fedbc235a54556d00007f6c00001fdac7d55d0001fdae00007f6b44340003fb545b40001fda46140001fda000007f670f15e5450003fb3e0000fecf43f40007f6744540003fb344740001fd944440000fec44640001fd8800007f6118500007f6000001fd7c825954153d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c189 : Closed s189 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet189 s189 (by decide +kernel)

private theorem c188 : Closed s188 :=
  splitClosed s188 78 c189 c254

private def packet69 : Nat := 0x1fd7f8000febfc0003fafec225015714c8007f5fd8003fafec000febfac22511007f5fd6001fd7f5445400febfa4374007f5fcc30509000febf80003fafdc36501554001fd7e80007f5f90f90007f5f80001fd7dc455015a4000febe80003faf91190003faf80000febdc7e509584000febd80003faf50d90001fd790f90001fd7800007f5dc35519544003faef8000febbd07940234800febbd8003faef50d5001fd7790c9000febbb0bd3c4000febb4424001fd7680007f5d90bd0003faeb0c9464003faeb8000febad0ed003faeb6000febad47a4007f5d64624003faeac024d50003fae90bd0007f5d20001fd744334000feb9c6a4c9364000feb980003fae51750001fd711950000feb716d3e5490000feb600007f5b00001fd6b1015240007f5a80001fd692190000feb31794240007f5980001fd6510d0000feb114900007f571793e545

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c69 : Closed s69 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet69 s69 (by decide +kernel)

private def packet32 : Nat := 0x3fab80000fead1490001fd5a00007f5645240003faac444d90000feaa00003faa43540001fd4c385190003fa9e0000fea746540007f5345b4003fa9b8000fea6d0690007f5350190003fa992210001fd4b1f95140003fa900000fea31893840000fe9c6a4f9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c32 : Closed s32 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet32 s32 (by decide +kernel)

private theorem c31 : Closed s31 :=
  splitClosed s31 79 c32 c69

private def packet2 : Nat := 0x7f4f80001fd3d20d0001fd3c0000fe9e00003fa7711d615f900007f4d18100007f4c00001fd2c615e500007f4a00001fd244f40001fd2000007f471154359500003fa200000fe8461400007f3c4556d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c2 : Closed s2 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet2 s2 (by decide +kernel)

private theorem c1 : Closed s1 :=
  splitClosed s1 78 c2 c31

private theorem c0 : Closed s0 :=
  splitClosed s0 75 c1 c188


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = false)
    (e92 : c 92 = true)
    (e73 : c 73 = false)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    choose_compatible v6 red ⟨by decide, e92⟩
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e73.symm.trans hp.2))
  exact c0 c red blue v8

def endpointCase : OMA.W315Gap112CasesH4R1H4R1.H3 := by
  intro r p74 p77 p80 p83 p86 p89 p92 p73 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 92 (by decide)).symm.trans p92)
    ((hc 73 (by decide)).symm.trans p73)

end Heap508

namespace Heap509

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 509 ≤ i ∧ i < 510 then (0x49 >>> (8*(i-509))) % 256 else
  if 1019 ≤ i ∧ i < 1021 then (0x4a50 >>> (8*(i-1019))) % 256 else
  if 2039 ≤ i ∧ i < 2043 then (0x4c595245 >>> (8*(i-2039))) % 256 else
  if 4079 ≤ i ∧ i < 4087 then (0x4d504d3f55633f5f >>> (8*(i-4079))) % 256 else
  if 8159 ≤ i ∧ i < 8175 then (0x5063523f525b437b56453f5f398d5562 >>> (8*(i-8159))) % 256 else
  if 16319 ≤ i ∧ i < 16351 then (0x52453f5055454555565b52634739997d58453f5f455f6476365f635f52676a48 >>> (8*(i-16319))) % 256 else
  if 32639 ≤ i ∧ i < 32703 then (0x554547554555525259453f47395f5b7b5847473f566333413d39337b875b87465963395f337b67933967678d464a7e3e3c6352937b5e597e5663733b723e6b7e >>> (8*(i-32639))) % 256 else
  if 65279 ≤ i ∧ i < 65407 then (0x4748476355635f933967527b56645e7e5b7b3f5c633e6355426355625f39877f5045456145633641586367642f81462f5b33337b42879373936b6b7d91464064634a5f61335f65432d7b935c735c87292d5f553b558793803c873e80783c389863632d5256636337935552785c5c78845e61673f933b3f874a4646a5437e7d34 >>> (8*(i-65279))) % 256 else
  if 130559 ≤ i ∧ i < 130815 then (0x4363463f433f5547593f3f526343875f337b6b52506b937d5c4646805672723f583f875e337b665f39475c784d5c638136637b5e523b6a6b5e43417399734d2d3f5b4761435f63634363617e48633193636743466b3f4680438f5e7d3c72677d333339877b7b8384365032735f5f917e6b8f43785f788f932d50645e3a663a6667764c3f6b396b4a2d8764936b432393817b8743405f4d66563b4462814397a17b7b679365432f87617b8db298987eab2d8773274747788a7c86393e3593353927522d5e7b7b5e275c6161478d3e438d6c5f59a55c84968b5263430080724c9f63634343653f3b7881293f2c66001b7f567e3e392e319a98007c7c3472260026 >>> (8*(i-130559))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := erase prefix5 89

private def prefix7 : State := erase prefix6 92

private def prefix8 : State := choose prefix7 95

private def s0 : State := prefix8

private def s1 : State := choose s0 72

private def s96 : State := erase s0 72

private def s97 : State := choose s96 73

private def s163 : State := erase s96 73

private def s164 : State := choose s163 75

private def s209 : State := erase s163 75

private def s210 : State := choose s209 76

private def s296 : State := erase s209 76

private def s297 : State := choose s296 79

private def s298 : State := choose s297 68

private def s319 : State := erase s297 68

private def s430 : State := erase s296 79

private def s431 : State := choose s430 81

private def s507 : State := erase s430 81

private def packet507 : Nat := 0x3fdfe0000ff7f44251c51a000ff7f60003fdfd45e4001fefe4584003fdfc8000ff7f11a90007fbf718162519551488007fbf78001fefdd109001fefdc0007fbf6c2c4f5000ff7ec0003fdfac3d4cd46145800ff7eb8003fdfad16d00ff7eb6003fdfad47a401fefd6444400ff7eac3e509003fdfaa000ff7ea43b400ff7ea0003fdfa708d324f5000ff7e80003fdf9c3e4cd454007fbf38003fdf9c000ff7e6c26601000ff7e51e90007fbf1111001fefc60007fbf14864003fdf847a4001fefbc444f947551

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c507 : Closed s507 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet507 s507 (by decide +kernel)

private def packet431 : Nat := 0x7fbee0007fbee8001fefb9151000ff7db10145400ff7db8003fdf6d0e1001fefb50b15e2448003fdf645a4003fdf60000ff7d708154509001fefae000ff7d70003fdf5b099414007fbeb0003fdf58000ff7d5c6058938400ff7d58003fdf550e100ff7d56003fdf5545e401fefaa45a400ff7d4c544b1001fefa80007fbe9c2c49935400ff7d38003fdf4d181001fefa5179000ff7d11690007fbe71513e5190007fbe60001fef94464001fef900007fbe3119544007fbe38001fef8d0f5000ff7c50e90007fbe10d10003fdef11962511

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c431 : Closed s431 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet431 s431 (by decide +kernel)

private theorem c430 : Closed s430 :=
  splitClosed s430 81 c431 c507

private def packet319 : Nat := 0xff7bf8003fdefd0c13e23c803fdefd800ff7bf5115007fbdf910d003fdefb1053c568902003fdefa003fdefa801fef7d4007fbdf4c2b4e1007fbdf30b15e400ff7be0007fbdf0001fef7bc364e15a509007fbdee003fdef7000ff7bdb07938400ff7bd42c400ff7bd0003fdef30e12056890a000ff7bb109404007fbdd800ff7bb6003fdeed443401fef76442400ff7bac414f9007fbdd6001fef75438400ff7ba42c4007fbdcc264f10007fbdb0e9584003fded8000ff7b50990007fbd9081001fef66003fdecd800ff7b35109007fbd99105003fdecb101924003fdec4864003fdec0000ff7af0697a4f954400ff7af8003fdebd201001fef5d1e9386208007fbd70001fef5b1512c4007fbd68001fef590e1000ff7ab0b1264001fef500007fbd31513e4000ff7a00003fde714562519

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c319 : Closed s319 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet319 s319 (by decide +kernel)

private def packet298 : Nat := 0xff7980007fbcc0003fde60000ff7970a9515890007fbca0001fef24364001fef200007fbc70b5425790003fde20000ff7848640007fbbc92551

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c298 : Closed s298 :=
  validatesPacked_sound (check 218) (check_sound 218) 6 packet298 s298 (by decide +kernel)

private theorem c297 : Closed s297 :=
  splitClosed s297 68 c298 c319

private theorem c296 : Closed s296 :=
  splitClosed s296 79 c297 c430

private def packet210 : Nat := 0x1feefe0007fbbf4546018b2003fddfa000ff77e43b400ff77e0003fddf70e9355e9266208003fddf0000ff77b099204003fdde8000ff779201003fdde6000ff7794464007fbbc4424003fdddc3a5e9324003fddd8000ff7750e99263e8001feee4804000ff76c7a4e10003fdda0000ff7646a4000ff7600003fdd7145665110003fdd60000ff7544f4000ff7500003fdd31a9514000ff7480007fba40001fee8c426490007fba20001fee84784000ff73c7c5e9544f90003fdce0000ff7345b4001fee680007fb990c50003fdcb115554000ff7280003fdc91150001fee318d5140003fdc00000ff6f1454f589

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c210 : Closed s210 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet210 s210 (by decide +kernel)

private theorem c209 : Closed s209 :=
  splitClosed s209 76 c210 c296

private def packet164 : Nat := 0xff6f80007fb7c0001fedec4055d0007fb7a0001fede4404000ff6ec3e5690000ff6d1610003fdb60000ff6d4324000ff6d00007fb680001fed9c1a5e93e40003fdac445510001fed600007fb546240003fda43e40001fecc445450000ff6600003fd943840001fec44440003fd880000ff6116900007faf1513e53d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c164 : Closed s164 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet164 s164 (by decide +kernel)

private theorem c163 : Closed s163 :=
  splitClosed s163 75 c164 c209

private def packet97 : Nat := 0x1febe0007fafb8003fd7dc000ff5f6c385095e1508003fd7d45d4001febe45b4001febe00007faf70815a53d0003fd7a0000ff5e44640007faec4455d0000ff5c00003fd6c465550001feb60000ff5b00003fd6b1894440007fad00001feb31894640003fd600003fd620000ff5843040007fabc404f95a54500007faa00001fea45140000ff4c5a53100007fa600001fe944640000ff444240007fa380001fe8d2490000ff4521900007fa126100003fcf1e93e561

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c97 : Closed s97 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet97 s97 (by decide +kernel)

private theorem c96 : Closed s96 :=
  splitClosed s96 73 c97 c163

private def packet1 : Nat := 0x3fcf80001fe7c00007f9ec495610001fe7a00007f9e45e40003fcec6255d0001fe7600007f9d43240003fce43840003fce00003fce20000ff3842240007f9bc42579445550001fe6e00007f9b42c40007f9b00001fe6b1e93240003fcd00000ff331e93e40000ff2c445510001fe5e0001fe5e80007f9792010003fcbb1e92c40007f9700001fe5b1793840001fe544440003fca80000ff2919900007f931793e40007f9380001fe4d0ed0000ff2511500007f9118d00003fc7179625450000ff1e00003fc743b40003fc700000ff1b1893540001fe3000007f8b1793840007f8b80001fe2d2490000ff151e900007f8918900003fc32313e400007f8000001fdf1794453d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c1 : Closed s1 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet1 s1 (by decide +kernel)

private theorem c0 : Closed s0 :=
  splitClosed s0 72 c1 c96


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = false)
    (e92 : c 92 = false)
    (e95 : c 95 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e92.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    choose_compatible v7 red ⟨by decide, e95⟩
  exact c0 c red blue v8

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H4R1.H1 := by
  intro r p74 p77 p80 p83 p86 p89 p92 p95 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 92 (by decide)).symm.trans p92)
    ((hc 95 (by decide)).symm.trans p95)

end Heap509

namespace Heap2043

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 2043 ≤ i ∧ i < 2044 then (0x4c >>> (8*(i-2043))) % 256 else
  if 4087 ≤ i ∧ i < 4089 then (0x4d56 >>> (8*(i-4087))) % 256 else
  if 8175 ≤ i ∧ i < 8179 then (0x4f565889 >>> (8*(i-8175))) % 256 else
  if 16351 ≤ i ∧ i < 16359 then (0x53565c505c45664d >>> (8*(i-16351))) % 256 else
  if 32703 ≤ i ∧ i < 32719 then (0x525658625e5b3c475e7249666b785b50 >>> (8*(i-32703))) % 256 else
  if 65407 ≤ i ∧ i < 65439 then (0x504558455c625b7c5250654f41784f805b5076504f375c506178947e7e473c39 >>> (8*(i-65407))) % 256 else
  if 130815 ≤ i ∧ i < 130879 then (0x564549565c37475f52657e507e5c747a5b5b5b7474766728325c827c274589355f505278664d648c533933666172445e5c9d7e506c7e85948545436c32330047 >>> (8*(i-130815))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := erase prefix5 89

private def prefix7 : State := erase prefix6 92

private def prefix8 : State := erase prefix7 95

private def prefix9 : State := choose prefix8 98

private def prefix10 : State := choose prefix9 53

private def s0 : State := prefix10

private def packet0 : Nat := 0x1ff3f8001ff3fa0007fcfe42a4003fe7ec265215714a8003fe7e8000ff9f911d0007fcfb119554007fcfb8001ff3ed119007fcfb6001ff3ed42256890a003fe7d9121001ff3eb119404001ff3e43e4001ff3e00007fcf71554453d000ff9ee0007fcf70001ff3db155464001ff3d4424000ff9e4484000ff9e00007fcf00001ff3bc2a555445450007fcee0007fcee8001ff3b9111000ff9db10d5d4000ff9d45b4001ff3a80007fce90e90003fe730d95740003fe6c555490001ff360001ff3680007fcd91690003fe6b1915b40003fe64574001ff3380007fccd0dd0003fe651f50001ff311690000ff97185555390000ff9600003fe545d40007fca80001ff291910001ff2800007fc9c4e5695b40003fe480000ff910ed00007fc713d555310000ff8e00003fe345d40001ff145b40000ff845740000ff8000003fdf2215552d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c0 : Closed s0 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet0 s0 (by decide +kernel)


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = false)
    (e92 : c 92 = false)
    (e95 : c 95 = false)
    (e98 : c 98 = true)
    (e53 : c 53 = true)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e92.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e95.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    choose_compatible v8 red ⟨by decide, e98⟩
  have v10 : Compatible prefix10 c :=
    choose_compatible v9 red ⟨by decide, e53⟩
  exact c0 c red blue v10

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H4R1.H2 := by
  intro r p74 p77 p80 p83 p86 p89 p92 p95 p98 p53 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 92 (by decide)).symm.trans p92)
    ((hc 95 (by decide)).symm.trans p95)
    ((hc 98 (by decide)).symm.trans p98)
    ((hc 53 (by decide)).symm.trans p53)

end Heap2043

namespace Heap2044

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 2044 ≤ i ∧ i < 2045 then (0x39 >>> (8*(i-2044))) % 256 else
  if 4089 ≤ i ∧ i < 4091 then (0x3c56 >>> (8*(i-4089))) % 256 else
  if 8179 ≤ i ∧ i < 8183 then (0x3f4c5845 >>> (8*(i-8179))) % 256 else
  if 16359 ≤ i ∧ i < 16367 then (0x42524d6652494791 >>> (8*(i-16359))) % 256 else
  if 32719 ≤ i ∧ i < 32735 then (0x451a535b4f5c4252505b4f524d2a5289 >>> (8*(i-32719))) % 256 else
  if 65439 ≤ i ∧ i < 65471 then (0x9562889505e5c5c535c5683785256564f5c5c5c4a5b44474f4f33507c878ea0 >>> (8*(i-65439))) % 256 else
  if 130879 ≤ i ∧ i < 130943 then (0x154158662f5693444f5c5c3d5e4c6c355261583d5b646576815e6150586753434d5c5e7c5e656c4f4c4762503d5f657e435b2f7d3c7a5880835f7d43936ca7ab >>> (8*(i-130879))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := erase prefix5 89

private def prefix7 : State := erase prefix6 92

private def prefix8 : State := erase prefix7 95

private def prefix9 : State := choose prefix8 98

private def prefix10 : State := erase prefix9 53

private def s0 : State := prefix10

private def s1 : State := choose s0 56

private def s2 : State := choose s1 85

private def s53 : State := erase s1 85

private def s142 : State := erase s0 56

private def s143 : State := choose s142 59

private def s249 : State := erase s142 59

private def s250 : State := choose s249 62

private def s290 : State := erase s249 62

private def s291 : State := choose s290 65

private def s292 : State := choose s291 25

private def s327 : State := erase s291 25

private def s425 : State := erase s290 65

private def s426 : State := choose s425 68

private def s539 : State := erase s425 68

private def s540 : State := choose s539 71

private def s541 : State := choose s540 8

private def s558 : State := erase s540 8

private def s559 : State := choose s558 20

private def s572 : State := erase s558 20

private def s573 : State := choose s572 14

private def s617 : State := erase s572 14

private def s618 : State := choose s617 26

private def s686 : State := erase s617 26

private def packet686 : Nat := 0x1ff7fffe07fdffff41743feffff41147fdfffe81ff7fff90a50ffbfffb0450560240a0ffbfffa03fefffe41141ff7ffec055dd01ff7ffd19507fdfff601ff7ffd42341ff7ffd007fdfff32011143fefff980ffbffe526107fdfff123103fefff7201054bd07fdffee01ff7ffb48040ffbffd477407fdffe465407fdffe001ff7ff72012f42d3260883feffef80ffbffbd0d107fdffdd091b0c088ffbffbb83feffeed1c51ff7ff750c91ff7ff7407fdffdcc324a50ffbffb803feffedc2945da4407fdffd498403feffe48c407fdffc801ff7ff10a501ff7ff0007fdffbc2945d8049901ff7fee007fdffb44c403feffd442403feffd000ffbff313140400ffbfec3c481

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c686 : Closed s686 :=
  validatesPacked_sound (check 218) (check_sound 218) 12 packet686 s686 (by decide +kernel)

private def packet618 : Nat := 0x1ff7fdfe0ffbfeff03feffbfb0a52f5ff7fdfd8ffbfefec3feffbfac235c53feffbf90a51ff7fdfb05d2643feffbf00ffbfefb0a51d43feffbe80ffbfef90c907fdff7b05d0b6c30221ff7fdee0ffbfef703feffbdb0157143feffbd4324ffbfef583feffbd50991ff7fde90750ffbfef30092943feffbc80ffbfef102d0ffbfef003feffbbc0b4091769100ffbfed26103feffb600ffbfed42640ffbfed003feffb30151d403feffac0b631007fdff4001ff7fcc31601001ff7fb081

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c618 : Closed s618 :=
  validatesPacked_sound (check 218) (check_sound 218) 14 packet618 s618 (by decide +kernel)

private theorem c617 : Closed s617 :=
  splitClosed s617 26 c618 c686

private def packet573 : Nat := 0x7fdfefe01ff7fbf49b41ff7fbf007fdfefb02d92407fdfef477403feff74656c302203feff7600ffbfdd437407fdfee436403feff6c33691003feff526101ff7fae007fdfeb42f403feff5426401ff7fa41d407fdfe9803feff4c00ffbfd2c2648d00ffbfd1075007fdfe70690b631001ff7f80007fdfdc3c481

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c573 : Closed s573 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet573 s573 (by decide +kernel)

private theorem c572 : Closed s572 :=
  splitClosed s572 14 c573 c617

private def packet559 : Nat := 0xffbfb8003fefed131001ff7f5121001ff7f40007fdfcc24519000ffbf80003fefdc464f1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c559 : Closed s559 :=
  validatesPacked_sound (check 218) (check_sound 218) 5 packet559 s559 (by decide +kernel)

private theorem c558 : Closed s558 :=
  splitClosed s558 20 c559 c572

private def packet541 : Nat := 0xffbf78003fefdd131001ff7ed121000ffbf51190007fdf9109001ff7e60007fdf948c4003fefc4804001ff7dc20501

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c541 : Closed s541 :=
  validatesPacked_sound (check 218) (check_sound 218) 6 packet541 s541 (by decide +kernel)

private theorem c540 : Closed s540 :=
  splitClosed s540 8 c541 c558

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c539 : Closed s539 :=
  forceClosed s539 53 3 71 (by decide +kernel) c540

private def packet426 : Nat := 0xffbef8003fefbd14500ffbef6003fefbd45b401ff7de452400ffbeec5153d001ff7dc0007fdf6c4f539003fefb6000ffbed45b4007fdf64524003fefac5153100ffbebe003fefaf4175de42e00ffbebc003fefaec1159500ffbeba003fefae424401ff7d6c104bd007fdf5a001ff7d6465400ffbeac4747500ffbeae003fefab4a6401ff7d5492400ffbea4884007fdf4c60451003fefa6000ffbe946b4007fdf44654003fef9c4742d57401ff7cf801ff7cfa007fdf3e423403fef9ec1d5dd007fdf3c001ff7cec1d5c5003fef9c000ffbe6c145ad01ff7cde007fdf3741a5de40a00ffbe6d07501ff7cda007fdf36477403fef9ac1d451003fef9902d007fdf32001ff7cc41a400ffbe5c1740947400ffbe58003fef951c5001ff7c91ad000ffbe311d2f4003fef88000ffbe118d0007fdef13d65555

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c426 : Closed s426 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet426 s426 (by decide +kernel)

private theorem c425 : Closed s425 :=
  splitClosed s425 68 c426 c539

private def packet327 : Nat := 0x3fef7e000ffbdf45b599c4a00ffbdf6003fef7d44f401ff7be445401ff7be0007fdef71092c545007fdef6001ff7bd446403fef7a800ffbde9079007fdef305144403fef79801ff7bcc007fdef2c0a4a9007fdef1099003fef770894050d007fdeee001ff7bb46a400ffbdd4654007fdee460400ffbdc8003fef71131001ff7b712d5b4f100ffbdbe003fef6f452401ff7b7451403fef6e800ffbdb9149007fdedb1454e401ff7b68007fded9101003fef6b0c54c4007fded0001ff7b30314b4003fef60000ffbd712d494b9003fef5e000ffbd74524007fdeb4514003fef544f4001ff7a44e401ff7a78007fde9d131003fef4d111001ff7a5101000ffbd10f1000ffbd00003fef3c464c15549d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c327 : Closed s327 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet327 s327 (by decide +kernel)

private def packet292 : Nat := 0xffbcf8003fef3d195001ff79d181001ff79c0007fde6c6556d0007fde5145001ff7960007fde54514003fef244f400ffbc98003fef25099001ff791079000ffbc70394c649001ff78e0007fde34514003fef142e4001ff784274000ffbbc43621

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c292 : Closed s292 :=
  validatesPacked_sound (check 218) (check_sound 218) 7 packet292 s292 (by decide +kernel)

private theorem c291 : Closed s291 :=
  splitClosed s291 25 c292 c327

private theorem c290 : Closed s290 :=
  splitClosed s290 65 c291 c425

private def packet250 : Nat := 0x7fdde0001ff7744b4007fddd8001ff7750f1000ffbb90dd5b14f8001ff76c5a5390007fdda0001ff7645a4000ffbac5b53d0003feea0000ffba45b4003fee98000ffba50810007fdd10650007fdd00001ff73c364f15d5490003fee60000ffb945d40007fdc45b40003fedc5a545

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c250 : Closed s250 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet250 s250 (by decide +kernel)

private theorem c249 : Closed s249 :=
  splitClosed s249 62 c250 c290

private def packet143 : Nat := 0x1ff6fe0007fdbf43c5205225714a800ffb7e8003fedf911d007fdbf2001ff6fc43c400ffb7dc34519554003fedf0000ffb7b10d4f4007fdbd8001ff6f5121001ff6f40007fdbcc2a5110007fdbb109514007fdbb8003feddc000ffb76c3056d003fedda000ffb7643c4007fdbac3055d001ff6ea0007fdba43c4003fedcc365550007fdb80001ff6dc7a581524001ff6d8001ff6da0007fdb64654003fedac635550007fdb40001ff6cc6355d000ffb660003fed94344001ff6c4244000ffb5c3c56d4e40007fda8001ff6ae0007fdab46b4003fed54654001ff6a4614000ffb4c635550007fda60001ff694554000ffb446440007fd9c8256d4c4003fecf8000ffb3d26d2f9148001ff6741d4000ffb348040007fd947740003fec44140001ff5c6552d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c143 : Closed s143 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet143 s143 (by decide +kernel)

private theorem c142 : Closed s142 :=
  splitClosed s142 59 c143 c249

private def packet53 : Nat := 0xffaf8001ff5f60007fd7d4644003febe44b56c536000ffaf80003febdc5b5694c4000ffaf0001ff5e60007fd794454003febc43f4001ff5dc3d56d4e4001ff5d80007fd751690003feb91750001ff5b16d4f4000ffad8000ffada0003feb64444001ff5ac425750003feb40000ffacc6456d0001ff5800007fd5c5b569514003feaf8000ffabd0f1511488007fd5e8001ff579111000ffabb1014f4001ff5700007fd5b1114b4000ffab00007fd580001ff55c2e519494003feab8000ffaad06d0007fd550510003fea91850001ff531694e4000ffa980003fea50f10007fd4a0001ff5241e4000ffa8c5e50d0000ffa71454855d

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c53 : Closed s53 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet53 s53 (by decide +kernel)

private def packet2 : Nat := 0x7fd38001ff4ee0007fd3b4374003fe9d4294001ff4e4144000ffa6c5a5390007fd360001ff4d4264000ffa642e4000ffa600003fe971f14e5310007fd2e0001ff4b4174000ffa543b40007fd243240007fd200001ff4713d29519000ffa3e0003fe8f4434001ff4743c4000ffa348240007fd147b40003fe845140007fd080001ff412350000ff9f22190511

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c2 : Closed s2 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet2 s2 (by decide +kernel)

private theorem c1 : Closed s1 :=
  splitClosed s1 85 c2 c53

private theorem c0 : Closed s0 :=
  splitClosed s0 56 c1 c142


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = false)
    (e92 : c 92 = false)
    (e95 : c 95 = false)
    (e98 : c 98 = true)
    (e53 : c 53 = false)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e92.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e95.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    choose_compatible v8 red ⟨by decide, e98⟩
  have v10 : Compatible prefix10 c :=
    erase_compatible v9 (fun hp => Bool.false_ne_true (e53.symm.trans hp.2))
  exact c0 c red blue v10

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H4R1.H3 := by
  intro r p74 p77 p80 p83 p86 p89 p92 p95 p98 p53 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 92 (by decide)).symm.trans p92)
    ((hc 95 (by decide)).symm.trans p95)
    ((hc 98 (by decide)).symm.trans p98)
    ((hc 53 (by decide)).symm.trans p53)

end Heap2044

namespace Heap1022

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
  if 1022 ≤ i ∧ i < 1023 then (0x66 >>> (8*(i-1022))) % 256 else
  if 2045 ≤ i ∧ i < 2047 then (0x6c45 >>> (8*(i-2045))) % 256 else
  if 4091 ≤ i ∧ i < 4095 then (0x45453f7b >>> (8*(i-4091))) % 256 else
  if 8183 ≤ i ∧ i < 8191 then (0x3f7b3f5f397b8155 >>> (8*(i-8183))) % 256 else
  if 16367 ≤ i ∧ i < 16383 then (0x395c8161427b619f3c7b81598d535362 >>> (8*(i-16367))) % 256 else
  if 32735 ≤ i ∧ i < 32767 then (0x337b5e8d875f654f39398159655281614233815987555579935355564f5c5c52 >>> (8*(i-32735))) % 256 else
  if 65471 ≤ i ∧ i < 65535 then (0x2d81815b62507b4f8d4f5e675e5c3f56337b337b875b5b645356584f877c5c5033332d7b87584f4793595c5c535c7e6899534f5c585c5c64615858565836366c >>> (8*(i-65471))) % 256 else
  if 130943 ≤ i ∧ i < 131071 then (0x27818d56875b4f78645955788183538793535f835c537c586253564d43525c782d818d5b2d7b8d5b8d555f5255505e794f5e58535c47477b8d55449b7a5358732d7b2d7b277b81534f59564f4d584f4f5353554f5e4f5e675c616436835084506155555661585877564f62675842587f65525c415e476a3a6436288c2158507e >>> (8*(i-130943))) % 256 else
  0

private def fallback (s : State) (row : Nat × Nat) (i : Nat) : Nat :=
  match splitHint i with
  | 0 => readPoint (remaining s row.1 row.2)
  | p+1 => p

private def selectedRow (s : State) : Nat × Nat := readRow (selectRows s)

private def nextAction (s : State) (i : Nat) : Action :=
  actionFromRow s (selectedRow s) (fallback s (selectedRow s) i)

private def nextAction_sound (s : State) (i : Nat) (c : Nat → Bool)
    (hc : Compatible s c) (hb : NoBlueRuns c) : (nextAction s i).Sound c :=
  actionFromRow_sound s (selectedRow s) (fallback s (selectedRow s) i) c hc hb

private def check (n : Nat) (s : State) (i : Nat) : Bool := checkWith nextAction n s i

private def check_sound (n : Nat) (s : State) (i : Nat)
    (ok : check n s i = true) : Closed s :=
  checkWith_sound nextAction nextAction_sound n s i ok

private def prefix0 : State := initial

private def prefix1 : State := erase prefix0 74

private def prefix2 : State := erase prefix1 77

private def prefix3 : State := erase prefix2 80

private def prefix4 : State := erase prefix3 83

private def prefix5 : State := erase prefix4 86

private def prefix6 : State := erase prefix5 89

private def prefix7 : State := erase prefix6 92

private def prefix8 : State := erase prefix7 95

private def prefix9 : State := erase prefix8 98

private def s0 : State := prefix9

private def s1 : State := choose s0 101

private def s2 : State := choose s1 68

private def s69 : State := erase s1 68

private def s70 : State := choose s69 62

private def s136 : State := erase s69 62

private def s137 : State := choose s136 56

private def s183 : State := erase s136 56

private def s184 : State := choose s183 59

private def s227 : State := erase s183 59

private def s313 : State := erase s0 101

private def s314 : State := choose s313 107

private def s315 : State := choose s314 68

private def s367 : State := erase s314 68

private def s368 : State := choose s367 62

private def s434 : State := erase s367 62

private def s435 : State := choose s434 65

private def s485 : State := erase s434 65

private def s588 : State := erase s313 107

private def s589 : State := choose s588 113

private def s590 : State := choose s589 68

private def s644 : State := erase s589 68

private def packet644 : Nat := 0x3fffe0003fffe8000ffff91558062c8003fffe0003fffe2000ffff842f4007fffbc215097a4990007fffa0001fffe47a4003fffc8000ffff11210007fff7119804b1001fffde0007fff74204003fffb4146198e2007fff6e001fffdb498400fffed42c4007fff6420401fffd98007fff6509900fffeca003fffb242f401fffd8c2642d00fffec6003fffb142f401fffd8426400fffebc0b409085e9001fffd60007fff544b4003fffa4494001fffcc486310001fffb201324001fffb8001fffba0007ffee44e4003fff6c466310007ffec0001fffac426190001fff92010000fffb1e9384000fffb80007ffdc0001fff6c5458d0001fff51850000fff91750003ffe60000fff948040007ffc47a40003ffdc8c56d3e51cd12

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c644 : Closed s644 :=
  validatesPacked_sound (check 218) (check_sound 218) 13 packet644 s644 (by decide +kernel)

private def packet590 : Nat := 0x1ffefe0007ffbf45d4003ffdf45b4001ffef45566192a001ffef6000fff7b0003ffdeb13d5e401ffef58007ffbd515d003ffde9155001ffef3151524001ffeec426490007ffba0001ffee44e4000fff6c526310003ffda0000fff645e40007ffac4e6190001ffea00007ffa45d4000fff480003ffd11ed0001ffe71995e6010001ffe600007ff945d40003ffc46440001ffdc605e9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c590 : Closed s590 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet590 s590 (by decide +kernel)

private theorem c589 : Closed s589 :=
  splitClosed s589 68 c590 c644

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c588 : Closed s588 :=
  forceClosed s588 74 3 113 (by decide +kernel) c589

private def packet485 : Nat := 0xffeff8003ffbfd0a5001ffdfd05d8062c87ff7f7f81ffdfdfd3210ffefefd2e507ff7f7d2a903ffbfbd26d01ffdfdd1f5a4c08803ffbfb498401ffdfd48c400ffefe480407ff7f3801ffdfcd29100ffefe5261007ff7f1231003ffbf7201085e926620801ffdfb801ffdfba007ff7ee480403ffbf6c774bd03ffbf6e00ffefdb49b407ff7ed492403ffbf6480401ffdfac77475001ffdf902d7a6268003ffbec26481000ffefa0003ffbe4804001ffdec7a4b1007ff7be001ffdef426400ffef74144007ff7b40b6318e2000ffef5219001ffdea0007ff7a4264007ff7a0001ffde70990b5e90007ff780001ffddc4e601324003ffbb8000ffeed2190007ff75201000ffeea0003ffba4584001ffdcc4e6310001ffdb1e93851ccfa

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c485 : Closed s485 :=
  validatesPacked_sound (check 218) (check_sound 218) 18 packet485 s485 (by decide +kernel)

private def packet435 : Nat := 0x1ffdbe0007ff6f4296018b200ffedee003ffb7b498401ffdbd48c400ffede4804007ff6ec145e9266208007ff6e8001ffdb90d97a6268007ff6e0003ffb70000ffedbc365e9264810007ff6c0001ffdac7a4b1000ffed60003ffb54864001ffda4804000ffecc7a4c9000ffece0003ffb34864001ffd94804001ffd900007ff631398c40007ff5c7a4e1

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c435 : Closed s435 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet435 s435 (by decide +kernel)

private theorem c434 : Closed s434 :=
  splitClosed s434 65 c435 c485

private def packet368 : Nat := 0x3ffafe000ffebf451401ffd7e8007ff5f9151003ffafb1494f4003ffaf44c4001ffd7449649912007ff5de003ffaef000ffebbb14951403ffaee800ffebb9161007ff5db1494f4007ff5d44e4003ffae44b4001ffd6c49631000ffeb60003ffad44e4001ffd644c4000ffeac546190003ffaa0000ffea45e4000ffea00003ffa71455a601000ffe9e0003ffa74524001ffd34514000ffe94544003ffa58000ffe951390007ff4912d0003ffa313d5a40003ff9c585e9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c368 : Closed s368 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet368 s368 (by decide +kernel)

private theorem c367 : Closed s367 :=
  splitClosed s367 62 c368 c434

private def packet315 : Nat := 0x3ff9e0001ffcf00007ff3b16d4e4001ffce80007ff3916d000ffe720003ff9c47a4001ffcdc725755240007ff300001ffcb1556440001ffc4604007ff1f8001ffc7d149000ffe3d13d0007ff1d1399864a8003ff8e8000ffe3913d0007ff1b1398c4000ffe300003ff8b151864000ffe280003ff8910d0001ffc31ed8040007ff080001ffc116d0000ffdf1819e579

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c315 : Closed s315 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet315 s315 (by decide +kernel)

private theorem c314 : Closed s314 :=
  splitClosed s314 68 c315 c367

private theorem c313 : Closed s313 :=
  splitClosed s313 107 c314 c588

private def packet227 : Nat := 0xffdfe001ffbfd8007feff5231003ff7f9201001ffbfb0217a499882001ffbfa0007fefe4425e989a000ffdfb099204001ffbf00007fefb1e92c4003ff7d8001ffbec0007fefac4c6190007fef9201001ffbe60007fef94374003ff7c4304001ffbdc0d5e93251cce2000ffdee003ff7bb800ffdeed261007fef75231003ff7b9201001ffbdb0517a499882001ffbda0007fef64425e989a000ffdeb099204001ffbd0000ffde80003ff79c525e92c4003ff798003ff79a000ffde644e4007fef2c4c619000ffde40003ff78c35601003ff78e000ffde34584007fef14434003ff7843c4001ffbbc355e932505

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c227 : Closed s227 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet227 s227 (by decide +kernel)

private def packet184 : Nat := 0x3ff778000ffddd1310007feed1097a6268818820007feec000ffdd98003ff765149001ffbb1139000ffdd71317a4990007feea0001ffba4804001ffba00007fee71497a4b10007fee60007fee68001ffb99139000ffdcb131864001ffb900007fee3131804001ffb880007fee11310003ff6f1497a4c9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c184 : Closed s184 :=
  validatesPacked_sound (check 218) (check_sound 218) 8 packet184 s184 (by decide +kernel)

private theorem c183 : Closed s183 :=
  splitClosed s183 59 c184 c227

private def packet137 : Nat := 0x3ff6e0007fedd8001ffb7515d000ffdb91550007fedb1454e6318fa003ff6de001ffb6f0007fedbb1315b4007fedb4574003ff6d4554001ffb64514007fed98001ffb65139000ffdb11310007fed7125586190001ffb400007fecc576010001ffb20000ffd900003ff6315d4e4000ffd880003ff611390001ffaf119585e9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c137 : Closed s137 :=
  validatesPacked_sound (check 218) (check_sound 218) 10 packet137 s137 (by decide +kernel)

private theorem c136 : Closed s136 :=
  splitClosed s136 56 c137 c183

private def packet70 : Nat := 0x7febe0001ffaf4514003ff5e8000ffd791610007febb15152661912000ffd760003ff5d44c4001ffae4494000ffd6c526490007feb60001ffad4514000ffd64544003ff598000ffd651310007feb11250003ff57139586190001ffaa00007fea45b40003ff4c546010001ffa60003ff4d8000ffd350c15d1538001ffa645b4000ffd2c605490001ffa400007fe8c5b551000ffd1e0003ff4743c61d51a0007fe8d1190003ff452090001ffa11f50000ffcf1e1585e9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c70 : Closed s70 :=
  validatesPacked_sound (check 218) (check_sound 218) 9 packet70 s70 (by decide +kernel)

private theorem c69 : Closed s69 :=
  splitClosed s69 62 c70 c136

private def packet2 : Nat := 0x7fe7f8001ff9fd16d001ff9fc0007fe7ec4e55d0007fe7d1550003ff3d1819e64a8003ff3d8000ffcf51490007fe791450003ff3b1519840007fe700003ff380000ffcdc555499240003ff300003ff320000ffcc45740007fe5c5b5498c40003ff280000ffc9151000ffc9e0003ff2740e57454e0007fe4d1510003ff2515d0001ff9116d0000ffc7155526010000ffc600003ff144e40007fe280001ff8915d0000ffc316d5240003ff080000ffc116d00007fdf185545e9

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem c2 : Closed s2 :=
  validatesPacked_sound (check 218) (check_sound 218) 11 packet2 s2 (by decide +kernel)

private theorem c1 : Closed s1 :=
  splitClosed s1 68 c2 c69

private theorem c0 : Closed s0 :=
  splitClosed s0 101 c1 c313


private def obstructionFor (c : Nat → Bool)
    (e74 : c 74 = false)
    (e77 : c 77 = false)
    (e80 : c 80 = false)
    (e83 : c 83 = false)
    (e86 : c 86 = false)
    (e89 : c 89 = false)
    (e92 : c 92 = false)
    (e95 : c 95 = false)
    (e98 : c 98 = false)
    (red : NoRedTriples c) (blue : NoBlueRuns c) (v0 : Compatible initial c) : False := by
  have v1 : Compatible prefix1 c :=
    erase_compatible v0 (fun hp => Bool.false_ne_true (e74.symm.trans hp.2))
  have v2 : Compatible prefix2 c :=
    erase_compatible v1 (fun hp => Bool.false_ne_true (e77.symm.trans hp.2))
  have v3 : Compatible prefix3 c :=
    erase_compatible v2 (fun hp => Bool.false_ne_true (e80.symm.trans hp.2))
  have v4 : Compatible prefix4 c :=
    erase_compatible v3 (fun hp => Bool.false_ne_true (e83.symm.trans hp.2))
  have v5 : Compatible prefix5 c :=
    erase_compatible v4 (fun hp => Bool.false_ne_true (e86.symm.trans hp.2))
  have v6 : Compatible prefix6 c :=
    erase_compatible v5 (fun hp => Bool.false_ne_true (e89.symm.trans hp.2))
  have v7 : Compatible prefix7 c :=
    erase_compatible v6 (fun hp => Bool.false_ne_true (e92.symm.trans hp.2))
  have v8 : Compatible prefix8 c :=
    erase_compatible v7 (fun hp => Bool.false_ne_true (e95.symm.trans hp.2))
  have v9 : Compatible prefix9 c :=
    erase_compatible v8 (fun hp => Bool.false_ne_true (e98.symm.trans hp.2))
  exact c0 c red blue v9

def endpointCase : OMA.W315Gap112CasesH4R1H4R1H4R1.H4 := by
  intro r p74 p77 p80 p83 p86 p89 p92 p95 p98 h108 h112 hgap noRed noBlue
  refine endpointTransfer r ?_ h108 h112 hgap noRed noBlue
  intro ext hc
  exact obstructionFor ext
    ((hc 74 (by decide)).symm.trans p74)
    ((hc 77 (by decide)).symm.trans p77)
    ((hc 80 (by decide)).symm.trans p80)
    ((hc 83 (by decide)).symm.trans p83)
    ((hc 86 (by decide)).symm.trans p86)
    ((hc 89 (by decide)).symm.trans p89)
    ((hc 92 (by decide)).symm.trans p92)
    ((hc 95 (by decide)).symm.trans p95)
    ((hc 98 (by decide)).symm.trans p98)

end Heap1022

end OMA.W315Gap112Case4Certificate

theorem OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1H2R1.assembled : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1.H2 :=
  OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1H2R1.main
    OMA.W315Gap112Case4Certificate.Heap7929.endpointCase
    OMA.W315Gap112Case4Certificate.Heap15861.endpointCase
    OMA.W315Gap112Case4Certificate.Heap31725.endpointCase
    OMA.W315Gap112Case4Certificate.Heap31726.endpointCase

theorem OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1.assembled : OMA.W315Gap112CasesH4R1H2R1H3R1H4R1.H3 :=
  OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1.main
    OMA.W315Gap112Case4Certificate.Heap3963.endpointCase
    OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1H2R1.assembled
    OMA.W315Gap112Case4Certificate.Heap3965.endpointCase
    OMA.W315Gap112Case4Certificate.Heap3966.endpointCase

theorem OMA.W315Gap112CasesH4R1H4R1H1R1H4R1.assembled : OMA.W315Gap112CasesH4R1H4R1H1R1.H4 :=
  OMA.W315Gap112CasesH4R1H4R1H1R1H4R1.main
    OMA.W315Gap112Case4Certificate.Heap2029.endpointCase
    OMA.W315Gap112Case4Certificate.Heap4061.endpointCase
    OMA.W315Gap112Case4Certificate.Heap8125.endpointCase
    OMA.W315Gap112Case4Certificate.Heap8126.endpointCase

theorem OMA.W315Gap112CasesH4R1H2R1H3R1H4R1.assembled : OMA.W315Gap112CasesH4R1H2R1H3R1.H4 :=
  OMA.W315Gap112CasesH4R1H2R1H3R1H4R1.main
    OMA.W315Gap112Case4Certificate.Heap1979.endpointCase
    OMA.W315Gap112Case4Certificate.Heap1980.endpointCase
    OMA.W315Gap112CasesH4R1H2R1H3R1H4R1H3R1.assembled

theorem OMA.W315Gap112CasesH4R1H4R1H4R1.assembled : OMA.W315Gap112CasesH4R1H4R1.H4 :=
  OMA.W315Gap112CasesH4R1H4R1H4R1.main
    OMA.W315Gap112Case4Certificate.Heap509.endpointCase
    OMA.W315Gap112Case4Certificate.Heap2043.endpointCase
    OMA.W315Gap112Case4Certificate.Heap2044.endpointCase
    OMA.W315Gap112Case4Certificate.Heap1022.endpointCase

theorem OMA.W315Gap112CasesH4R1H4R1H1R1.assembled : OMA.W315Gap112CasesH4R1H4R1.H1 :=
  OMA.W315Gap112CasesH4R1H4R1H1R1.main
    OMA.W315Gap112Case4Certificate.Heap251.endpointCase
    OMA.W315Gap112Case4Certificate.Heap505.endpointCase
    OMA.W315Gap112Case4Certificate.Heap1013.endpointCase
    OMA.W315Gap112CasesH4R1H4R1H1R1H4R1.assembled

theorem OMA.W315Gap112CasesH4R1H2R1H3R1.assembled : OMA.W315Gap112CasesH4R1H2R1.H3 :=
  OMA.W315Gap112CasesH4R1H2R1H3R1.main
    OMA.W315Gap112Case4Certificate.Heap245.endpointCase
    OMA.W315Gap112Case4Certificate.Heap987.endpointCase
    OMA.W315Gap112Case4Certificate.Heap988.endpointCase
    OMA.W315Gap112CasesH4R1H2R1H3R1H4R1.assembled

theorem OMA.W315Gap112CasesH4R1H1R1H4R1.assembled : OMA.W315Gap112CasesH4R1H1R1.H4 :=
  OMA.W315Gap112CasesH4R1H1R1H4R1.main
    OMA.W315Gap112Case4Certificate.Heap237.endpointCase
    OMA.W315Gap112Case4Certificate.Heap477.endpointCase
    OMA.W315Gap112Case4Certificate.Heap957.endpointCase
    OMA.W315Gap112Case4Certificate.Heap958.endpointCase

theorem OMA.W315Gap112CasesH4R1H4R1.assembled : OMA.W315Gap112CasesH4R1.H4 :=
  OMA.W315Gap112CasesH4R1H4R1.main
    OMA.W315Gap112CasesH4R1H4R1H1R1.assembled
    OMA.W315Gap112Case4Certificate.Heap507.endpointCase
    OMA.W315Gap112Case4Certificate.Heap508.endpointCase
    OMA.W315Gap112CasesH4R1H4R1H4R1.assembled

theorem OMA.W315Gap112CasesH4R1H3R1.assembled : OMA.W315Gap112CasesH4R1.H3 :=
  OMA.W315Gap112CasesH4R1H3R1.main
    OMA.W315Gap112Case4Certificate.Heap123.endpointCase
    OMA.W315Gap112Case4Certificate.Heap249.endpointCase
    OMA.W315Gap112Case4Certificate.Heap501.endpointCase
    OMA.W315Gap112Case4Certificate.Heap502.endpointCase

theorem OMA.W315Gap112CasesH4R1H2R1.assembled : OMA.W315Gap112CasesH4R1.H2 :=
  OMA.W315Gap112CasesH4R1H2R1.main
    OMA.W315Gap112Case4Certificate.Heap59.endpointCase
    OMA.W315Gap112Case4Certificate.Heap121.endpointCase
    OMA.W315Gap112CasesH4R1H2R1H3R1.assembled

theorem OMA.W315Gap112CasesH4R1H1R1.assembled : OMA.W315Gap112CasesH4R1.H1 :=
  OMA.W315Gap112CasesH4R1H1R1.main
    OMA.W315Gap112Case4Certificate.Heap27.endpointCase
    OMA.W315Gap112Case4Certificate.Heap57.endpointCase
    OMA.W315Gap112Case4Certificate.Heap117.endpointCase
    OMA.W315Gap112CasesH4R1H1R1H4R1.assembled

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R2.H4 :=
  OMA.W315Gap112CasesH4R1.main
    OMA.W315Gap112CasesH4R1H1R1.assembled
    OMA.W315Gap112CasesH4R1H2R1.assembled
    OMA.W315Gap112CasesH4R1H3R1.assembled
    OMA.W315Gap112CasesH4R1H4R1.assembled
