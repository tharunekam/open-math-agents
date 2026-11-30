import Mathlib

/-!
UNCOMPILED complementary helpers for the actual omitted-leaf domain in
Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2.

The cardinality bridge identifies the source's Nat.card weights. The
reconstruction bridge starts from explicit completed-schedule outputs;
it does not assert that such a schedule exists or that H2 is proved.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetLeafTokens

abbrev AtHost {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) :=
  {t : Sigma Leaf // host t.1 t.2 = u}

/-- Host-local tokens are exactly the dependent sum of the original leaf
fibers at that host. No replacement or copying of the leaf domain occurs. -/
def host_fiber_equiv {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) :
    AtHost Leaf host u ≃ (Σ k : K, {x : Leaf k // host k x = u}) where
  toFun t := ⟨t.val.1, ⟨t.val.2, t.property⟩⟩
  invFun t := ⟨⟨t.1, t.2.val⟩, t.2.property⟩
  left_inv := by
    rintro ⟨⟨k, x⟩, hx⟩
    rfl
  right_inv := by
    rintro ⟨k, ⟨x, hx⟩⟩
    rfl

/-- Restricting host-local tokens to one guest recovers that guest's exact
original omitted-leaf host fiber. -/
def guest_fiber_equiv {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) (k : K) :
    {t : AtHost Leaf host u // t.val.1 = k} ≃
      {x : Leaf k // host k x = u} where
  toFun := by
    rintro ⟨⟨⟨l, x⟩, hx⟩, hl⟩
    change l = k at hl
    subst l
    exact ⟨x, hx⟩
  invFun x := ⟨⟨⟨k, x.val⟩, x.property⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨l, x⟩, hx⟩, hl⟩
    change l = k at hl
    subst l
    rfl
  right_inv := by
    rintro ⟨x, hx⟩
    rfl

/-- Total token counts, exact guest fibers, subset fiber bounds, and positive
weight from an actual token. These are the four source-facing count facts. -/
theorem token_fiber_card_data {K H : Type*} [Fintype K]
    (Leaf : K → Type*) [∀ k, Fintype (Leaf k)]
    (host : (k : K) → Leaf k → H) :
    (∀ u, Nat.card (AtHost Leaf host u) =
      ∑ k, Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u k, Nat.card {t : AtHost Leaf host u // t.val.1 = k} =
      Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u (Q : Finset (AtHost Leaf host u)) k,
      (Q.filter fun t => t.val.1 = k).card ≤
        Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ k (x : Leaf k), 0 < Nat.card {y : Leaf k // host k y = host k x}) := by
  classical
  have htotal (u : H) : Nat.card (AtHost Leaf host u) =
      ∑ k, Nat.card {x : Leaf k // host k x = u} := by
    rw [Nat.card_congr (host_fiber_equiv Leaf host u)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hguest (u : H) (k : K) :
      Nat.card {t : AtHost Leaf host u // t.val.1 = k} =
        Nat.card {x : Leaf k // host k x = u} :=
    Nat.card_congr (guest_fiber_equiv Leaf host u k)
  have hsubset (u : H) (Q : Finset (AtHost Leaf host u)) (k : K) :
      (Q.filter fun t => t.val.1 = k).card ≤
        Nat.card {x : Leaf k // host k x = u} := by
    have hsub : Q.filter (fun t => t.val.1 = k) ⊆
        (Finset.univ : Finset (AtHost Leaf host u)).filter (fun t => t.val.1 = k) := by
      intro t ht
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ t, (Finset.mem_filter.mp ht).2⟩
    have hc := Finset.card_le_card hsub
    have hfull :
        ((Finset.univ : Finset (AtHost Leaf host u)).filter
          (fun t => t.val.1 = k)).card =
        Nat.card {t : AtHost Leaf host u // t.val.1 = k} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hfull, hguest u k] at hc
    exact hc
  have hpositive (k : K) (x : Leaf k) :
      0 < Nat.card {y : Leaf k // host k y = host k x} := by
    letI : Nonempty {y : Leaf k // host k y = host k x} := ⟨⟨x, rfl⟩⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  exact ⟨htotal, hguest, hsubset, hpositive⟩

/-- Reconstruct guest embeddings from a completed legal schedule. Local
injectivity handles equal hosts; chronological freshness handles unequal
hosts. The same local injectivity gives the required guest-label implication. -/
theorem reconstruct_embeddings {K H V : Type*} [LinearOrder H]
    (Leaf : K → Type*) (host : (k : K) → Leaf k → H)
    (dest : Sigma Leaf → V) (D : H → Finset V) (A : K → Finset V)
    (hlocal : ∀ u,
      Function.Injective (fun t : AtHost Leaf host u => dest t.val))
    (hallowed : ∀ t : Sigma Leaf, dest t ∈ D (host t.1 t.2) ∩ A t.1)
    (hfresh : ∀ k (x y : Leaf k), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : K) → Leaf k ↪ V,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  classical
  have equal_of_host_and_dest (t t' : Sigma Leaf)
      (hh : host t.1 t.2 = host t'.1 t'.2) (hd : dest t = dest t') : t = t' := by
    have he : (⟨t, rfl⟩ : AtHost Leaf host (host t.1 t.2)) =
        ⟨t', hh.symm⟩ := hlocal (host t.1 t.2) hd
    exact congrArg Subtype.val he
  have hinjective (k : K) : Function.Injective (fun x : Leaf k => dest ⟨k, x⟩) := by
    intro x y he
    by_cases hh : host k x = host k y
    · have ht := equal_of_host_and_dest ⟨k, x⟩ ⟨k, y⟩ hh he
      exact eq_of_heq (Sigma.mk.inj ht).2
    · rcases lt_or_gt_of_ne hh with hlt | hgt
      · exact False.elim (hfresh k x y hlt he)
      · exact False.elim (hfresh k y x hgt he.symm)
  let g (k : K) : Leaf k ↪ V := ⟨fun x => dest ⟨k, x⟩, hinjective k⟩
  refine ⟨g, ?_, ?_⟩
  · intro k x
    exact hallowed ⟨k, x⟩
  · intro k l x y hh hd
    exact congrArg (fun t : Sigma Leaf => t.1)
      (equal_of_host_and_dest ⟨k, x⟩ ⟨l, y⟩ hh hd)

/-- The counting bridge instantiated on exactly the source's omitted leaves
and Nat.card weight definition. In particular, an actual token establishes
the positive-weight premise of the source's conditional degree estimates. -/
theorem h2_token_fibers (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n) :
    let w (u : Fin n) (k : Set.Icc 2 n) :=
      Nat.card {x : {v : Fin k // v ∉ C k} // host k x = u}
    (∀ u, Nat.card
      {t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u} =
      ∑ k, w u k) ∧
    (∀ u k, Nat.card
      {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
        host token.1 token.2 = u} // t.val.1 = k} = w u k) ∧
    (∀ u (Q : Finset
      {t : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) // host t.1 t.2 = u}) k,
      (Q.filter fun t => t.val.1 = k).card ≤ w u k) ∧
    (∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}), 0 < w (host k x) k) := by
  classical
  obtain ⟨htotal, hguest, hsubset, hpositive⟩ :=
    token_fiber_card_data (fun k : Set.Icc 2 n => {v : Fin k // v ∉ C k}) host
  refine ⟨htotal, hguest, ?_, hpositive⟩
  intro u Q k
  have hsub : Q.filter (fun t => t.val.1 = k) ⊆
      (Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter (fun t => t.val.1 = k) := by
    intro t ht
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
  have hbound := Finset.card_le_card hsub
  have hfull :
      ((Finset.univ : Finset
        {t : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host t.1 t.2 = u}).filter (fun t => t.val.1 = k)).card =
      Nat.card
        {t : {token : (Σ l : Set.Icc 2 n, {v : Fin l // v ∉ C l}) //
          host token.1 token.2 = u} // t.val.1 = k} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hfull, hguest u k] at hbound
  exact hbound

/-- Exactly the concluding existential of H2, reconstructed on its original
dependent omitted-leaf domain from explicit completed-schedule outputs. -/
theorem h2_output_of_legal_schedule (n : ℕ)
    (C : (k : Set.Icc 2 n) → Set (Fin k))
    (host : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} → Fin n)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (dest : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) → Fin n)
    (hlocal : ∀ u, Function.Injective
      (fun t : {token : (Σ k : Set.Icc 2 n, {v : Fin k // v ∉ C k}) //
        host token.1 token.2 = u} => dest t.val))
    (hallowed : ∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}),
      dest ⟨k, x⟩ ∈ D (host k x) ∩ A k)
    (hfresh : ∀ (k : Set.Icc 2 n) (x y : {v : Fin k // v ∉ C k}), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : Set.Icc 2 n) → {v : Fin k // v ∉ C k} ↪ Fin n,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l := by
  classical
  obtain ⟨g, hg, hseparate⟩ :=
    reconstruct_embeddings (fun k : Set.Icc 2 n => {v : Fin k // v ∉ C k})
      host dest D A hlocal
      (by
        rintro ⟨k, x⟩
        simpa only [Finset.mem_inter] using hallowed k x)
      hfresh
  refine ⟨g, ?_, hseparate⟩
  intro k x
  simpa only [Finset.mem_inter] using hg k x

end FleetLeafTokens

end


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
