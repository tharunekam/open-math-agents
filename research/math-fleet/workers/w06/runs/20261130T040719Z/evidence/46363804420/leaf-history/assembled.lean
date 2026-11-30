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
  exact token_fiber_card_data (fun k : Set.Icc 2 n => {v : Fin k // v ∉ C k}) host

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
  exact reconstruct_embeddings (fun k : Set.Icc 2 n => {v : Fin k // v ∉ C k})
    host dest D A hlocal (fun t => hallowed t.1 t.2) hfresh

end FleetLeafTokens

end



/-!
Concrete host-by-host history updates for the H2 matching application.
This candidate is uncompiled. The choice is a partial destination function;
only entries at the current host are installed. Public guards expand the
history and used-destination definitions. No successful schedule is assumed.
-/

noncomputable section
open scoped Classical

namespace FleetHostHistory

def assignHost {Token Host Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (u : Host)
    (old choice : Token → Option Destination) (x : Token) : Option Destination :=
  if host x = u then choice x else old x

def usedDestinations {Token Guest Destination : Type*} [Fintype Destination]
    (label : Token → Guest) (history : Token → Option Destination) (k : Guest) :
    Finset Destination := by
  classical
  exact Finset.univ.filter fun y => ∃ x, label x = k ∧ history x = some y

def chosenDestinations {Token Host Guest Destination : Type*} [Fintype Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (choice : Token → Option Destination) (k : Guest) : Finset Destination := by
  classical
  exact Finset.univ.filter fun y =>
    ∃ x, label x = k ∧ host x = u ∧ choice x = some y

theorem assigned_domain_after_step {Token Host Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (u : Host) (done : Host → Prop)
    (old choice : Token → Option Destination)
    (hold : ∀ x, (∃ y, old x = some y) ↔ done (host x))
    (hchoice : ∀ x, host x = u → ∃ y, choice x = some y) :
    ∀ x, (∃ y, assignHost host u old choice x = some y) ↔
      done (host x) ∨ host x = u := by
  intro x
  by_cases hx : host x = u
  · simp only [assignHost, if_pos hx]
    exact ⟨fun _ => Or.inr hx, fun _ => hchoice x hx⟩
  · simp only [assignHost, if_neg hx]
    constructor
    · intro h
      exact Or.inl ((hold x).mp h)
    · intro h
      rcases h with hdone | heq
      · exact (hold x).mpr hdone
      · exact (hx heq).elim

theorem legality_and_injectivity_after_step
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (label : Token → Guest)
    (admissible : Token → Destination → Prop) (u : Host)
    (old choice : Token → Option Destination)
    (hold_legal : ∀ x y, old x = some y → admissible x y)
    (hold_guest : ∀ x x' y, label x = label x' →
      old x = some y → old x' = some y → x = x')
    (hold_host : ∀ x x' y, host x = host x' →
      old x = some y → old x' = some y → x = x')
    (hchoice_legal : ∀ x y, host x = u → choice x = some y → admissible x y)
    (hchoice_inj : ∀ x x' y, host x = u → host x' = u →
      choice x = some y → choice x' = some y → x = x')
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    (∀ x y, assignHost host u old choice x = some y → admissible x y) ∧
    (∀ x x' y, label x = label x' →
      assignHost host u old choice x = some y →
      assignHost host u old choice x' = some y → x = x') ∧
    (∀ x x' y, host x = host x' →
      assignHost host u old choice x = some y →
      assignHost host u old choice x' = some y → x = x') := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : host x = u
    · exact hchoice_legal x y hx (by simpa only [assignHost, if_pos hx] using hxy)
    · exact hold_legal x y (by simpa only [assignHost, if_neg hx] using hxy)
  · intro x x' y hlabel hxy hx'y
    by_cases hx : host x = u
    · by_cases hx' : host x' = u
      · exact hchoice_inj x x' y hx hx'
          (by simpa only [assignHost, if_pos hx] using hxy)
          (by simpa only [assignHost, if_pos hx'] using hx'y)
      · exact (hfresh x x' y hx hlabel
          (by simpa only [assignHost, if_pos hx] using hxy)
          (by simpa only [assignHost, if_neg hx'] using hx'y)).elim
    · by_cases hx' : host x' = u
      · exact (hfresh x' x y hx' hlabel.symm
          (by simpa only [assignHost, if_pos hx'] using hx'y)
          (by simpa only [assignHost, if_neg hx] using hxy)).elim
      · exact hold_guest x x' y hlabel
          (by simpa only [assignHost, if_neg hx] using hxy)
          (by simpa only [assignHost, if_neg hx'] using hx'y)
  · intro x x' y hhost hxy hx'y
    by_cases hx : host x = u
    · have hx' : host x' = u := hhost.symm.trans hx
      exact hchoice_inj x x' y hx hx'
        (by simpa only [assignHost, if_pos hx] using hxy)
        (by simpa only [assignHost, if_pos hx'] using hx'y)
    · have hx' : host x' ≠ u := fun h => hx (hhost.trans h)
      exact hold_host x x' y hhost
        (by simpa only [assignHost, if_neg hx] using hxy)
        (by simpa only [assignHost, if_neg hx'] using hx'y)

theorem used_destinations_after_step
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest)
    (hunassigned : ∀ x, host x = u → old x = none) :
    usedDestinations label (assignHost host u old choice) k =
      usedDestinations label old k ∪ chosenDestinations host label u choice k := by
  classical
  ext y
  simp only [usedDestinations, chosenDestinations, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨x, hxk, hxy⟩
    by_cases hx : host x = u
    · exact Or.inr ⟨x, hxk, hx, by simpa only [assignHost, if_pos hx] using hxy⟩
    · exact Or.inl ⟨x, hxk, by simpa only [assignHost, if_neg hx] using hxy⟩
  · rintro (⟨x, hxk, hxy⟩ | ⟨x, hxk, hx, hxy⟩)
    · have hx : host x ≠ u := by
        intro h
        rw [hunassigned x h] at hxy
        cases hxy
      exact ⟨x, hxk, by simpa only [assignHost, if_neg hx] using hxy⟩
    · exact ⟨x, hxk, by simpa only [assignHost, if_pos hx] using hxy⟩

theorem used_and_chosen_disjoint
    {Token Host Guest Destination : Type*} [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    Disjoint (usedDestinations label old k) (chosenDestinations host label u choice k) := by
  classical
  apply Finset.disjoint_left.mpr
  intro y hyold hychoice
  obtain ⟨x', hx'k, hx'y⟩ := (Finset.mem_filter.mp hyold).2
  obtain ⟨x, hxk, hx, hxy⟩ := (Finset.mem_filter.mp hychoice).2
  exact hfresh x x' y hx (hxk.trans hx'k.symm) hxy hx'y

theorem restricted_card_increment
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest) (R : Finset Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ((usedDestinations label (assignHost host u old choice) k) ∩ R).card =
      ((usedDestinations label old k) ∩ R).card +
      ((chosenDestinations host label u choice k) ∩ R).card := by
  classical
  rw [used_destinations_after_step host label u old choice k hunassigned,
    Finset.union_inter_distrib_right]
  apply Finset.card_union_of_disjoint
  exact (used_and_chosen_disjoint host label u old choice k hfresh).mono
    Finset.inter_subset_left Finset.inter_subset_left

end FleetHostHistory


/-!
UNCOMPILED named guards. Append after LeafTokenReconstruction.lean.
The local-token subtypes and original omitted-leaf domains are expanded here.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetLeafTokensGuard

def host_fiber_equiv_guard {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) :
    {t : Sigma Leaf // host t.1 t.2 = u} ≃
      (Σ k : K, {x : Leaf k // host k x = u}) :=
  _root_.FleetLeafTokens.host_fiber_equiv Leaf host u

def guest_fiber_equiv_guard {K H : Type*} (Leaf : K → Type*)
    (host : (k : K) → Leaf k → H) (u : H) (k : K) :
    {t : {token : Sigma Leaf // host token.1 token.2 = u} // t.val.1 = k} ≃
      {x : Leaf k // host k x = u} :=
  _root_.FleetLeafTokens.guest_fiber_equiv Leaf host u k

theorem token_fiber_card_data_guard {K H : Type*} [Fintype K]
    (Leaf : K → Type*) [∀ k, Fintype (Leaf k)]
    (host : (k : K) → Leaf k → H) :
    (∀ u, Nat.card {t : Sigma Leaf // host t.1 t.2 = u} =
      ∑ k, Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u k, Nat.card
      {t : {token : Sigma Leaf // host token.1 token.2 = u} // t.val.1 = k} =
      Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ u (Q : Finset {t : Sigma Leaf // host t.1 t.2 = u}) k,
      (Q.filter fun t => t.val.1 = k).card ≤
        Nat.card {x : Leaf k // host k x = u}) ∧
    (∀ k (x : Leaf k), 0 < Nat.card {y : Leaf k // host k y = host k x}) :=
  _root_.FleetLeafTokens.token_fiber_card_data Leaf host

theorem reconstruct_embeddings_guard {K H V : Type*} [LinearOrder H]
    (Leaf : K → Type*) (host : (k : K) → Leaf k → H)
    (dest : Sigma Leaf → V) (D : H → Finset V) (A : K → Finset V)
    (hlocal : ∀ u, Function.Injective
      (fun t : {token : Sigma Leaf // host token.1 token.2 = u} => dest t.val))
    (hallowed : ∀ t : Sigma Leaf, dest t ∈ D (host t.1 t.2) ∩ A t.1)
    (hfresh : ∀ k (x y : Leaf k), host k x < host k y →
      dest ⟨k, x⟩ ≠ dest ⟨k, y⟩) :
    ∃ g : (k : K) → Leaf k ↪ V,
      (∀ k x, g k x ∈ D (host k x) ∩ A k) ∧
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l :=
  _root_.FleetLeafTokens.reconstruct_embeddings
    Leaf host dest D A hlocal hallowed hfresh

theorem h2_token_fibers_guard (n : ℕ)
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
    (∀ (k : Set.Icc 2 n) (x : {v : Fin k // v ∉ C k}), 0 < w (host k x) k) :=
  _root_.FleetLeafTokens.h2_token_fibers n C host

theorem h2_output_of_legal_schedule_guard (n : ℕ)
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
      ∀ k l x y, host k x = host l y → g k x = g l y → k = l :=
  _root_.FleetLeafTokens.h2_output_of_legal_schedule
    n C host D A dest hlocal hallowed hfresh

end FleetLeafTokensGuard


end


/-! Literal statement guards for the uncompiled host-history candidate. -/


noncomputable section
open scoped Classical

namespace FleetHostHistoryGuard


theorem assigned_domain_after_step_guard {Token Host Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (u : Host) (done : Host → Prop)
    (old choice : Token → Option Destination)
    (hold : ∀ x, (∃ y, old x = some y) ↔ done (host x))
    (hchoice : ∀ x, host x = u → ∃ y, choice x = some y) :
    ∀ x, (∃ y, (if host x = u then choice x else old x) = some y) ↔
      done (host x) ∨ host x = u := by
  classical
  simpa only [FleetHostHistory.assignHost, FleetHostHistory.usedDestinations,
    FleetHostHistory.chosenDestinations] using
    (_root_.FleetHostHistory.assigned_domain_after_step host u done old choice hold hchoice)


theorem legality_and_injectivity_after_step_guard
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    (host : Token → Host) (label : Token → Guest)
    (admissible : Token → Destination → Prop) (u : Host)
    (old choice : Token → Option Destination)
    (hold_legal : ∀ x y, old x = some y → admissible x y)
    (hold_guest : ∀ x x' y, label x = label x' →
      old x = some y → old x' = some y → x = x')
    (hold_host : ∀ x x' y, host x = host x' →
      old x = some y → old x' = some y → x = x')
    (hchoice_legal : ∀ x y, host x = u → choice x = some y → admissible x y)
    (hchoice_inj : ∀ x x' y, host x = u → host x' = u →
      choice x = some y → choice x' = some y → x = x')
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    (∀ x y, (if host x = u then choice x else old x) = some y → admissible x y) ∧
    (∀ x x' y, label x = label x' →
      (if host x = u then choice x else old x) = some y →
      (if host x' = u then choice x' else old x') = some y → x = x') ∧
    (∀ x x' y, host x = host x' →
      (if host x = u then choice x else old x) = some y →
      (if host x' = u then choice x' else old x') = some y → x = x') := by
  classical
  simpa only [FleetHostHistory.assignHost, FleetHostHistory.usedDestinations,
    FleetHostHistory.chosenDestinations] using
    (_root_.FleetHostHistory.legality_and_injectivity_after_step host label admissible u old choice hold_legal hold_guest hold_host hchoice_legal hchoice_inj hfresh)


theorem used_destinations_after_step_guard
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest)
    (hunassigned : ∀ x, host x = u → old x = none) :
    (Finset.univ.filter fun y => ∃ x, label x = k ∧ (if host x = u then choice x else old x) = some y) =
      (Finset.univ.filter fun y => ∃ x, label x = k ∧ old x = some y) ∪ (Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y) := by
  simpa only [FleetHostHistory.assignHost, FleetHostHistory.usedDestinations,
    FleetHostHistory.chosenDestinations] using
    (_root_.FleetHostHistory.used_destinations_after_step host label u old choice k hunassigned)


theorem used_and_chosen_disjoint_guard
    {Token Host Guest Destination : Type*} [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    Disjoint ((Finset.univ.filter fun y => ∃ x, label x = k ∧ old x = some y)) ((Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y)) := by
  classical
  simpa only [FleetHostHistory.assignHost, FleetHostHistory.usedDestinations,
    FleetHostHistory.chosenDestinations] using
    (_root_.FleetHostHistory.used_and_chosen_disjoint host label u old choice k hfresh)


theorem restricted_card_increment_guard
    {Token Host Guest Destination : Type*} [DecidableEq Host]
    [Fintype Destination] [DecidableEq Destination]
    (host : Token → Host) (label : Token → Guest) (u : Host)
    (old choice : Token → Option Destination) (k : Guest) (R : Finset Destination)
    (hunassigned : ∀ x, host x = u → old x = none)
    (hfresh : ∀ x x' y, host x = u → label x = label x' →
      choice x = some y → old x' = some y → False) :
    (((Finset.univ.filter fun y => ∃ x, label x = k ∧ (if host x = u then choice x else old x) = some y)) ∩ R).card =
      (((Finset.univ.filter fun y => ∃ x, label x = k ∧ old x = some y)) ∩ R).card +
      (((Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧ choice x = some y)) ∩ R).card := by
  simpa only [FleetHostHistory.assignHost, FleetHostHistory.usedDestinations,
    FleetHostHistory.chosenDestinations] using
    (_root_.FleetHostHistory.restricted_card_increment host label u old choice k R hunassigned hfresh)


end FleetHostHistoryGuard


#print axioms _root_.FleetLeafTokens.host_fiber_equiv
#print axioms _root_.FleetLeafTokensGuard.host_fiber_equiv_guard
#print axioms _root_.FleetLeafTokens.guest_fiber_equiv
#print axioms _root_.FleetLeafTokensGuard.guest_fiber_equiv_guard
#print axioms _root_.FleetLeafTokens.token_fiber_card_data
#print axioms _root_.FleetLeafTokensGuard.token_fiber_card_data_guard
#print axioms _root_.FleetLeafTokens.reconstruct_embeddings
#print axioms _root_.FleetLeafTokensGuard.reconstruct_embeddings_guard
#print axioms _root_.FleetLeafTokens.h2_token_fibers
#print axioms _root_.FleetLeafTokensGuard.h2_token_fibers_guard
#print axioms _root_.FleetLeafTokens.h2_output_of_legal_schedule
#print axioms _root_.FleetLeafTokensGuard.h2_output_of_legal_schedule_guard
#print axioms _root_.FleetHostHistory.assigned_domain_after_step
#print axioms _root_.FleetHostHistoryGuard.assigned_domain_after_step_guard
#print axioms _root_.FleetHostHistory.legality_and_injectivity_after_step
#print axioms _root_.FleetHostHistoryGuard.legality_and_injectivity_after_step_guard
#print axioms _root_.FleetHostHistory.used_destinations_after_step
#print axioms _root_.FleetHostHistoryGuard.used_destinations_after_step_guard
#print axioms _root_.FleetHostHistory.used_and_chosen_disjoint
#print axioms _root_.FleetHostHistoryGuard.used_and_chosen_disjoint_guard
#print axioms _root_.FleetHostHistory.restricted_card_increment
#print axioms _root_.FleetHostHistoryGuard.restricted_card_increment_guard
