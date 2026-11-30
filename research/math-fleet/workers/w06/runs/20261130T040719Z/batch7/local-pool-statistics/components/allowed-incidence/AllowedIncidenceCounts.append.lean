/-!
UNCOMPILED exact counts for the source-specific allowed and residual relations.
The right side is the actual subtype of D. The H2 wrapper retains the original
dependent omitted-leaf domain and derives positivity from an actual token.
Append after FleetLeafTokens; no averaged-count or independence assumption is used.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetAllowedIncidence

private theorem indicator_sum_nat {X : Type*}
    (S : Finset X) (P : X → Prop) [DecidablePred P] :
    (∑ x ∈ S, if P x then (1 : ℕ) else 0) = (S.filter P).card := by
  classical
  rw [← Finset.sum_filter]
  simp

private theorem subtype_filter_card {V : Type*} [Fintype V]
    (D : Finset V) (P : V → Prop) [DecidablePred P] :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter fun y => P y.val).card =
      (D.filter P).card := by
  classical
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    exact Finset.mem_filter.mpr ⟨y.property, (Finset.mem_filter.mp hy).2⟩
  · intro y hy y' hy' heq
    exact Subtype.ext heq
  · intro y hy
    refine ⟨⟨y, (Finset.mem_filter.mp hy).1⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩

private theorem card_label_filter {X K : Type*} [Fintype X] [Fintype K]
    (label : X → K) (P : K → Prop) [DecidablePred P] :
    ((Finset.univ : Finset X).filter fun x => P (label x)).card =
      ∑ k, if P k then
        ((Finset.univ : Finset X).filter fun x => label x = k).card else 0 := by
  classical
  symm
  calc
    (∑ k, if P k then
        ((Finset.univ : Finset X).filter fun x => label x = k).card else 0) =
        ∑ k, ∑ x, if label x = k then (if P k then (1 : ℕ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hP : P k
      · simp only [if_pos hP]
        exact (indicator_sum_nat Finset.univ (fun x => label x = k)).symm
      · simp only [if_neg hP, ite_self, Finset.sum_const_zero]
    _ = ∑ x, ∑ k, if label x = k then (if P k then (1 : ℕ) else 0) else 0 :=
      Finset.sum_comm
    _ = ∑ x, if P (label x) then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      calc
        (∑ k, if label x = k then (if P k then (1 : ℕ) else 0) else 0) =
            (if label x = label x then (if P (label x) then (1 : ℕ) else 0)
              else 0) := by
          apply Finset.sum_eq_single_of_mem (label x) (Finset.mem_univ _)
          intro k hk hne
          simp only [if_neg (Ne.symm hne)]
        _ = (if P (label x) then (1 : ℕ) else 0) := by simp
    _ = ((Finset.univ : Finset X).filter fun x => P (label x)).card :=
      indicator_sum_nat Finset.univ (fun x => P (label x))

/-- A row of the actual destination-subtype relation is the literal allowed
intersection from H2. No bijection to an unrelated destination domain is used. -/
theorem row_card_eq_intersection {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A : K → Finset V) (x : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x)).card = (D ∩ A (label x)).card := by
  classical
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    exact Finset.mem_inter.mpr ⟨y.property, (Finset.mem_filter.mp hy).2⟩
  · intro y hy y' hy' heq
    exact Subtype.ext heq
  · intro y hy
    obtain ⟨hyD, hyA⟩ := Finset.mem_inter.mp hy
    exact ⟨⟨y, hyD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA⟩, rfl⟩

/-- Ordered codegrees, including same-label and diagonal pairs, are counted
by the actual triple intersection. The identity itself needs no inequality. -/
theorem codegree_card_eq_intersection {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A : K → Finset V) (x x' : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x) ∧ y.val ∈ A (label x')).card =
        (D ∩ A (label x) ∩ A (label x')).card := by
  classical
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    obtain ⟨hyA, hyA'⟩ := (Finset.mem_filter.mp hy).2
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨y.property, hyA⟩, hyA'⟩
  · intro y hy y' hy' heq
    exact Subtype.ext heq
  · intro y hy
    obtain ⟨hyDA, hyA'⟩ := Finset.mem_inter.mp hy
    obtain ⟨hyD, hyA⟩ := Finset.mem_inter.mp hyDA
    exact ⟨⟨y, hyD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA, hyA'⟩, rfl⟩

/-- A column count is the eligibility-masked sum of the exact label fibers.
The real casts match the weighted right-degree premise of H2. -/
theorem column_card_eq_sum_label_fibers {X K V : Type*}
    [Fintype X] [Fintype K]
    (label : X → K) (D : Finset V) (A : K → Finset V)
    (y : {y : V // y ∈ D}) :
    (((Finset.univ : Finset X).filter fun x => y.val ∈ A (label x)).card : ℝ) =
      ∑ k, if y.val ∈ A k then
        (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
  classical
  exact_mod_cast card_label_filter label (fun k => y.val ∈ A k)

/-- The lost row edges of R' = allowed AND unused are exactly the allowed
destinations already used by that label. -/
theorem lost_row_card_eq_intersection {X K V : Type*} [Fintype V]
    (label : X → K) (D : Finset V) (A used : K → Finset V) (x : X) :
    ((Finset.univ : Finset {y : V // y ∈ D}).filter
      fun y => y.val ∈ A (label x) ∧
        ¬ (y.val ∈ A (label x) ∧ y.val ∉ used (label x))).card =
      (D ∩ A (label x) ∩ used (label x)).card := by
  classical
  apply Finset.card_bij (fun y _ => y.val)
  · intro y hy
    obtain ⟨hyA, hnot⟩ := (Finset.mem_filter.mp hy).2
    have hyU : y.val ∈ used (label x) := by
      by_contra hyU
      exact hnot ⟨hyA, hyU⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨y.property, hyA⟩, hyU⟩
  · intro y hy y' hy' heq
    exact Subtype.ext heq
  · intro y hy
    obtain ⟨hyDA, hyU⟩ := Finset.mem_inter.mp hy
    obtain ⟨hyD, hyA⟩ := Finset.mem_inter.mp hyDA
    refine ⟨⟨y, hyD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyA, ?_⟩, rfl⟩
    intro hnot
    exact hnot.2 hyU

/-- Lost column edges retain eligibility. A previously used destination
contributes its label fiber only when it is also in that label's allowed set. -/
theorem lost_column_card_eq_sum_label_fibers {X K V : Type*}
    [Fintype X] [Fintype K]
    (label : X → K) (D : Finset V) (A used : K → Finset V)
    (y : {y : V // y ∈ D}) :
    (((Finset.univ : Finset X).filter
      fun x => y.val ∈ A (label x) ∧
        ¬ (y.val ∈ A (label x) ∧ y.val ∉ used (label x))).card : ℝ) =
      ∑ k, if y.val ∈ A k ∧ y.val ∈ used k then
        (((Finset.univ : Finset X).filter fun x => label x = k).card : ℝ) else 0 := by
  classical
  have hfilter : ((Finset.univ : Finset X).filter
      fun x => y.val ∈ A (label x) ∧
        ¬ (y.val ∈ A (label x) ∧ y.val ∉ used (label x))) =
      ((Finset.univ : Finset X).filter
        fun x => y.val ∈ A (label x) ∧ y.val ∈ used (label x)) := by
    ext x
    by_cases hA : y.val ∈ A (label x) <;>
      by_cases hU : y.val ∈ used (label x) <;> simp [hA, hU]
  rw [hfilter]
  exact_mod_cast card_label_filter label (fun k => y.val ∈ A k ∧ y.val ∈ used k)

/-- The generic label-fiber counts above are exactly the source Nat.card
weights on the original omitted leaves. Each actual host token supplies the
positive-weight premise needed by the source's conditional H4 and H6. -/
theorem h2_host_fiber_counts_and_positive (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n) :
    (∀ (u : Fin n) (k : Set.Icc 2 n),
      ((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter fun t => t.val.1 = k).card =
        Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}) ∧
    (∀ (u : Fin n)
      (t : {token : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
        host token.1 token.2 = u}),
      0 < Nat.card
        {x : {v : Fin t.val.1 // v ∉ C t.val.1} // host t.val.1 x = u}) := by
  classical
  have hdata := FleetLeafTokens.h2_token_fibers n C host
  constructor
  · intro u k
    calc
      ((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter fun t => t.val.1 = k).card =
          Nat.card
            {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
              host token.1 token.2 = u} // t.val.1 = k} := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ = Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u} := hdata.2.1 u k
  · intro u t
    have hpos := hdata.2.2.2 t.val.1 t.val.2
    simpa only [t.property] using hpos

end FleetAllowedIncidence

end
