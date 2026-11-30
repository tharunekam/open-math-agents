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
