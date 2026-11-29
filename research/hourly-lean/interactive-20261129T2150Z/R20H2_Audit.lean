import OMAReductions.R_Erdos142_erdos_142_variants_lower_R20

/-!
Counterexample to the reversed monotonicity hypothesis in reduction R20.

Problem: Erdos142.erdos_142.variants.lower.R20.H2
Credit: @tharunekam

The upstream definition of r_k(N) is the largest cardinality of a subset of
{1, ..., N} containing no nontrivial k-term arithmetic progression.  At N = 3,
the full interval is 4-AP-free, whereas its three elements form a 3-term AP.
Consequently r_4(3) >= 3 and r_3(3) <= 2, contradicting R20.H2 at k = 4.

Sources:
* FormalConjectures/ErdosProblems/142.lean (definition of r).
* FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean (AP and maxCard).
* https://www.erdosproblems.com/142

This refutes one invalid reduction hypothesis. It does not solve Erdős 142.
-/

namespace Erdos142R20Counterexample

lemma interval_three_is_ap :
    ((Finset.Icc 1 3 : Finset ℕ) : Set ℕ).IsAPOfLength 3 := by
  refine ⟨1, 1, ?_, ?_⟩
  · change ((Finset.Icc 1 3 : Finset ℕ) : Set ℕ).encard = 3
    rw [Set.encard_coe_eq_coe_finsetCard]
    decide
  · ext x
    simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq,
      Nat.nsmul_eq_mul, mul_one]
    constructor
    · intro hx
      refine ⟨x - 1, ?_, ?_⟩
      · exact_mod_cast (show x - 1 < 3 by omega)
      · omega
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 3 := by exact_mod_cast hn
      omega

lemma four_lower_bound : 3 ≤ Erdos142.r 4 3 := by
  change 3 ≤ Set.IsAPOfLengthFree.maxCard 4 3
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨3, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  · refine ⟨Finset.Icc 1 3, Finset.Subset.refl _, ?_, by decide⟩
    intro T hT hAP
    have hcard := Set.encard_le_encard hT
    change ENat.card T ≤ ((Finset.Icc 1 3 : Finset ℕ) : Set ℕ).encard at hcard
    rw [hAP.card, Set.encard_coe_eq_coe_finsetCard] at hcard
    norm_num at hcard

lemma three_upper_bound : Erdos142.r 3 3 ≤ 2 := by
  change Set.IsAPOfLengthFree.maxCard 3 3 ≤ 2
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro n ⟨S, hS, hfree, rfl⟩
  by_contra hcard
  have hfull : (Finset.Icc 1 3 : Finset ℕ).card ≤ S.card := by
    norm_num
    omega
  have hEq := Finset.eq_of_subset_of_card_le hS hfull
  subst S
  exact interval_three_is_ap.not_isAPOfLengthFree (by norm_num) hfree

end Erdos142R20Counterexample

theorem OMA.disproof : ¬ (OMA.R_Erdos142_erdos_142_variants_lower_R20.H2) := by
  intro h
  have hbad := h 4 (by decide) 3
  have hlo := Erdos142R20Counterexample.four_lower_bound
  have hhi := Erdos142R20Counterexample.three_upper_bound
  omega

example : ¬ (_root_.OMA.R_Erdos142_erdos_142_variants_lower_R20.H2) := _root_.OMA.disproof
#print axioms OMA.disproof
