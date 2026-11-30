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
An isolated research candidate for the finite exponential-potential choice step
in the Erdos743 H2 argument. This repaired version awaits its next compiler check.
It is not an exact-target proof and makes no kernel-verification claim.

The option set and the test set are arbitrary finite sets. Graph construction,
history legality, matching-pool existence, and stage-credit estimates are
deliberately inputs to the later application, not claims of this file.
-/

noncomputable section
open scoped BigOperators

namespace FleetPotential

/-- Exponential potential with coefficient two on cumulative credit. -/
def potential {τ : Type*} (T : Finset τ) (W : ℝ)
    (load credit : τ → ℝ) : ℝ :=
  ∑ t ∈ T, Real.exp ((load t - 2 * credit t) / W)

/-- The chord bound used when one increment is at most the scale. -/
private theorem exp_le_one_add_two_mul {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp z ≤ 1 + 2 * z := by
  have hchord : Real.exp z ≤ (1 - z) + z * Real.exp 1 := by
    have h := _root_.convexOn_exp.2
      (show (0 : ℝ) ∈ Set.univ from Set.mem_univ _)
      (show (1 : ℝ) ∈ Set.univ from Set.mem_univ _)
      (sub_nonneg.mpr hz1) hz0 (by ring)
    simpa [smul_eq_mul] using h
  have he : Real.exp 1 ≤ 3 := by
    linarith [Real.exp_one_lt_d9]
  calc
    Real.exp z ≤ (1 - z) + z * Real.exp 1 := hchord
    _ ≤ (1 - z) + z * 3 :=
      add_le_add (le_refl (1 - z)) (mul_le_mul_of_nonneg_left he hz0)
    _ = 1 + 2 * z := by ring

/-- One test, summed over all options. No probability space is needed. -/
theorem sum_exp_centered_le_card {ι : Type*}
    (P : Finset ι) (W : ℝ) (hW : 0 < W)
    (allowance : ℝ) (_hallowance : 0 ≤ allowance)
    (increment : ι → ℝ)
    (hincrement : ∀ p ∈ P, 0 ≤ increment p ∧ increment p ≤ W)
    (hmean : (∑ p ∈ P, increment p) ≤ (P.card : ℝ) * allowance) :
    (∑ p ∈ P, Real.exp ((increment p - 2 * allowance) / W)) ≤
      (P.card : ℝ) := by
  classical
  have hscale : 0 ≤ 2 / W := by positivity
  have hcard : 0 ≤ (P.card : ℝ) := by positivity
  have hsum : (∑ p ∈ P, Real.exp (increment p / W)) ≤
      (P.card : ℝ) * (1 + 2 * allowance / W) := by
    calc
      (∑ p ∈ P, Real.exp (increment p / W)) ≤
          ∑ p ∈ P, (1 + 2 * (increment p / W)) := by
        apply Finset.sum_le_sum
        intro p hp
        exact exp_le_one_add_two_mul
          (div_nonneg (hincrement p hp).1 hW.le)
          ((div_le_one hW).mpr (hincrement p hp).2)
      _ = (P.card : ℝ) + (2 / W) * (∑ p ∈ P, increment p) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ ≤ (P.card : ℝ) + (2 / W) * ((P.card : ℝ) * allowance) :=
        add_le_add (le_refl (P.card : ℝ)) (mul_le_mul_of_nonneg_left hmean hscale)
      _ = (P.card : ℝ) * (1 + 2 * allowance / W) := by ring
  have hcancel : (1 + 2 * allowance / W) *
      Real.exp (-(2 * allowance / W)) ≤ 1 := by
    have hlin : 1 + 2 * allowance / W ≤ Real.exp (2 * allowance / W) := by
      simpa only [add_comm] using Real.add_one_le_exp (2 * allowance / W)
    calc
      (1 + 2 * allowance / W) * Real.exp (-(2 * allowance / W)) ≤
          Real.exp (2 * allowance / W) * Real.exp (-(2 * allowance / W)) :=
        mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  calc
    (∑ p ∈ P, Real.exp ((increment p - 2 * allowance) / W)) =
        (∑ p ∈ P, Real.exp (increment p / W)) *
          Real.exp (-(2 * allowance / W)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ ((P.card : ℝ) * (1 + 2 * allowance / W)) *
        Real.exp (-(2 * allowance / W)) :=
      mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
    _ = (P.card : ℝ) * ((1 + 2 * allowance / W) *
        Real.exp (-(2 * allowance / W))) := by ring
    _ ≤ (P.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hcancel hcard
    _ = (P.card : ℝ) := mul_one _

/-- Summing the one-test estimate preserves the total potential on average. -/
theorem sum_potential_updates_le {ι τ : Type*}
    (P : Finset ι) (T : Finset τ) (W : ℝ) (hW : 0 < W)
    (load credit allowance : τ → ℝ) (increment : ι → τ → ℝ)
    (hallowance : ∀ t ∈ T, 0 ≤ allowance t)
    (hincrement : ∀ p ∈ P, ∀ t ∈ T,
      0 ≤ increment p t ∧ increment p t ≤ W)
    (hmean : ∀ t ∈ T,
      (∑ p ∈ P, increment p t) ≤ (P.card : ℝ) * allowance t) :
    (∑ p ∈ P,
      potential T W (fun t => load t + increment p t)
        (fun t => credit t + allowance t)) ≤
      (P.card : ℝ) * potential T W load credit := by
  classical
  have hfactor (p : ι) (t : τ) :
      Real.exp ((load t + increment p t - 2 * (credit t + allowance t)) / W) =
        Real.exp ((load t - 2 * credit t) / W) *
          Real.exp ((increment p t - 2 * allowance t) / W) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold potential
  simp_rw [hfactor]
  rw [Finset.sum_comm]
  calc
    (∑ t ∈ T, ∑ p ∈ P,
      Real.exp ((load t - 2 * credit t) / W) *
        Real.exp ((increment p t - 2 * allowance t) / W)) =
        ∑ t ∈ T, Real.exp ((load t - 2 * credit t) / W) *
          (∑ p ∈ P, Real.exp ((increment p t - 2 * allowance t) / W)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mul_sum]
    _ ≤ ∑ t ∈ T, Real.exp ((load t - 2 * credit t) / W) * (P.card : ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact sum_exp_centered_le_card P W hW (allowance t) (hallowance t ht)
        (fun p => increment p t) (fun p hp => hincrement p hp t ht) (hmean t ht)
    _ = (P.card : ℝ) * (∑ t ∈ T, Real.exp ((load t - 2 * credit t) / W)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      exact mul_comm _ _

/-- A finite nonempty pool contains an option with nonincreasing potential. -/
theorem exists_nonincreasing_choice {ι τ : Type*}
    (P : Finset ι) (T : Finset τ) (hP : P.Nonempty)
    (W : ℝ) (hW : 0 < W)
    (load credit allowance : τ → ℝ) (increment : ι → τ → ℝ)
    (hallowance : ∀ t ∈ T, 0 ≤ allowance t)
    (hincrement : ∀ p ∈ P, ∀ t ∈ T,
      0 ≤ increment p t ∧ increment p t ≤ W)
    (hmean : ∀ t ∈ T,
      (∑ p ∈ P, increment p t) ≤ (P.card : ℝ) * allowance t) :
    ∃ p ∈ P,
      potential T W (fun t => load t + increment p t)
        (fun t => credit t + allowance t) ≤ potential T W load credit := by
  classical
  have havg := sum_potential_updates_le P T W hW load credit allowance increment
    hallowance hincrement hmean
  by_contra hnone
  have hstrict : ∀ p ∈ P,
      potential T W load credit <
        potential T W (fun t => load t + increment p t)
          (fun t => credit t + allowance t) := by
    intro p hp
    exact lt_of_not_ge (fun hle => hnone ⟨p, hp, hle⟩)
  obtain ⟨p₀, hp₀⟩ := hP
  have hsumstrict : (∑ _p ∈ P, potential T W load credit) <
      ∑ p ∈ P, potential T W (fun t => load t + increment p t)
        (fun t => credit t + allowance t) :=
    Finset.sum_lt_sum (fun p hp => (hstrict p hp).le)
      ⟨p₀, hp₀, hstrict p₀ hp₀⟩
  have hconstant : (∑ _p ∈ P, potential T W load credit) =
      (P.card : ℝ) * potential T W load credit := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hconstant] at hsumstrict
  exact (not_lt_of_ge havg) hsumstrict

end FleetPotential



/-!
A finite-horizon adaptive schedule from an invariant-preserving choice.
This is a generic helper for the reviewed H2 scheduling argument.
The pool and update may depend on the entire current state.
-/

namespace FleetPotentialSchedule

universe u v

/--
Build a complete finite schedule. The one-step premise is required only at
stage-valid states whose potential is bounded by its initial value. Availability
outside these hypotheses is not required. The stage predicate can encode legal
histories, so the potential bound need not certify their validity on its own.
After the requested horizon the state is held fixed.
-/
theorem exists_adaptive_schedule
    {State : Type u} {Choice : Type v}
    (horizon : ℕ) (initial : State)
    (potential : State → ℝ)
    (valid : ℕ → State → Prop) (hinitial : valid 0 initial)
    (pool : ℕ → State → Finset Choice)
    (update : ℕ → State → Choice → State)
    (hstep : ∀ t, t < horizon → ∀ state,
      valid t state →
      potential state ≤ potential initial →
      ∃ choice ∈ pool t state,
        valid (t + 1) (update t state choice) ∧
          potential (update t state choice) ≤ potential state) :
    ∃ path : ℕ → State,
      path 0 = initial ∧
      (∀ t, potential (path t) ≤ potential initial) ∧
      (∀ t, t ≤ horizon → valid t (path t)) ∧
      (∀ t, t < horizon →
        ∃ choice ∈ pool t (path t),
          path (t + 1) = update t (path t) choice) := by
  classical
  let Good (t : ℕ) := {state : State //
    potential state ≤ potential initial ∧ (t ≤ horizon → valid t state)}
  let advance (t : ℕ) (state : Good t) : Good (t + 1) :=
    if ht : t < horizon then
      let hc := hstep t ht state.val
        (state.property.2 (Nat.le_of_lt ht)) state.property.1
      ⟨update t state.val (Classical.choose hc),
        le_trans (Classical.choose_spec hc).2.2 state.property.1,
        fun _ => (Classical.choose_spec hc).2.1⟩
    else
      ⟨state.val, state.property.1, fun hnext => False.elim (ht (by omega))⟩
  let path : (t : ℕ) → Good t :=
    Nat.rec (motive := Good) ⟨initial, le_refl (potential initial), fun _ => hinitial⟩
      (fun t state => advance t state)
  refine ⟨fun t => (path t).val, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro t
    exact (path t).property.1
  · intro t ht
    exact (path t).property.2 ht
  · intro t ht
    let hc := hstep t ht (path t).val
      ((path t).property.2 (Nat.le_of_lt ht)) (path t).property.1
    refine ⟨Classical.choose hc, (Classical.choose_spec hc).1, ?_⟩
    change (advance t (path t)).val =
      update t (path t).val (Classical.choose hc)
    simp only [advance, dif_pos ht]

end FleetPotentialSchedule




/-! The explicit load bound obtained from an exponential potential. -/

namespace FleetPotentialSchedule

/--
An individual load is bounded by twice its accumulated credit plus the
logarithm of the total potential, multiplied by the increment scale.
-/
theorem load_le_of_potential_bound
    {Test : Type*} (tests : Finset Test) (test : Test) (htest : test ∈ tests)
    (W C : ℝ) (hW : 0 < W) (hC : 0 < C)
    (load credit : Test → ℝ)
    (hpotential :
      (∑ t ∈ tests, Real.exp ((load t - 2 * credit t) / W)) ≤ C) :
    load test ≤ 2 * credit test + W * Real.log C := by
  have hsingle :
      Real.exp ((load test - 2 * credit test) / W) ≤
        ∑ t ∈ tests, Real.exp ((load t - 2 * credit t) / W) := by
    exact Finset.single_le_sum
      (fun t _ => le_of_lt (Real.exp_pos ((load t - 2 * credit t) / W)))
      htest
  have hexp :
      Real.exp ((load test - 2 * credit test) / W) ≤
        Real.exp (Real.log C) := by
    simpa only [Real.exp_log hC] using le_trans hsingle hpotential
  have hargument :
      (load test - 2 * credit test) / W ≤ Real.log C :=
    Real.exp_le_exp.mp hexp
  have hscaled : load test - 2 * credit test ≤ Real.log C * W :=
    (div_le_iff₀ hW).mp hargument
  nlinarith

end FleetPotentialSchedule



/-!
This extension is concatenated after FinitePotentialChoice.lean and
FinitePotentialSchedule.lean in the generated standalone audit.
-/

namespace FleetPotentialSchedule

/--
The one-step analytic estimate yields an entire adaptive schedule. The
availability premises are required only for stage-valid states within the
initial potential bound. Every option's update preserves the stage invariant.
-/
theorem exists_adaptive_potential_schedule
    {State Choice Test : Type*}
    (horizon : ℕ) (initial : State)
    (tests : Finset Test) (W : ℝ) (hW : 0 < W)
    (load credit : State → Test → ℝ)
    (valid : ℕ → State → Prop) (hinitial : valid 0 initial)
    (pool : ℕ → State → Finset Choice)
    (update : ℕ → State → Choice → State)
    (allowance : ℕ → State → Test → ℝ)
    (increment : ℕ → State → Choice → Test → ℝ)
    (havailable : ∀ t, t < horizon → ∀ state,
      valid t state →
      FleetPotential.potential tests W (load state) (credit state) ≤
        FleetPotential.potential tests W (load initial) (credit initial) →
      (pool t state).Nonempty ∧
      (∀ i ∈ tests, 0 ≤ allowance t state i) ∧
      (∀ choice ∈ pool t state, ∀ i ∈ tests,
        0 ≤ increment t state choice i ∧ increment t state choice i ≤ W) ∧
      (∀ i ∈ tests,
        (∑ choice ∈ pool t state, increment t state choice i) ≤
          ((pool t state).card : ℝ) * allowance t state i))
    (hupdate : ∀ t, t < horizon → ∀ state,
      valid t state → ∀ choice ∈ pool t state,
      valid (t + 1) (update t state choice) ∧
      (∀ i ∈ tests,
        load (update t state choice) i =
          load state i + increment t state choice i) ∧
      (∀ i ∈ tests,
        credit (update t state choice) i =
          credit state i + allowance t state i)) :
    ∃ path : ℕ → State,
      path 0 = initial ∧
      (∀ t,
        FleetPotential.potential tests W (load (path t)) (credit (path t)) ≤
          FleetPotential.potential tests W (load initial) (credit initial)) ∧
      (∀ t, t ≤ horizon → valid t (path t)) ∧
      (∀ t, t < horizon →
        ∃ choice ∈ pool t (path t),
          path (t + 1) = update t (path t) choice) := by
  apply exists_adaptive_schedule horizon initial
    (fun state => FleetPotential.potential tests W (load state) (credit state))
    valid hinitial pool update
  intro t ht state hvalid hpotential
  obtain ⟨hpool, hallowance, hincrement, hmean⟩ :=
    havailable t ht state hvalid hpotential
  obtain ⟨choice, hchoice, hchosen⟩ :=
    FleetPotential.exists_nonincreasing_choice
      (pool t state) tests hpool W hW (load state) (credit state)
      (allowance t state) (increment t state)
      hallowance hincrement hmean
  obtain ⟨hvalidNext, hload, hcredit⟩ :=
    hupdate t ht state hvalid choice hchoice
  refine ⟨choice, hchoice, hvalidNext, ?_⟩
  calc
    FleetPotential.potential tests W
        (load (update t state choice)) (credit (update t state choice)) =
      FleetPotential.potential tests W
        (fun i => load state i + increment t state choice i)
        (fun i => credit state i + allowance t state i) := by
      unfold FleetPotential.potential
      apply Finset.sum_congr rfl
      intro i hi
      rw [hload i hi, hcredit i hi]
    _ ≤ FleetPotential.potential tests W (load state) (credit state) := hchosen

end FleetPotentialSchedule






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
Concrete host histories from the adaptive finite-potential schedule theorem.

This append retains a counter in the state so stage-dependent load and credit
functions are genuine functions of that state. It derives the assigned
domain, legality, and both injectivity invariants from local choices. The
conclusion includes an actual total destination function, not an assumed
completed assignment. Availability, local choice correctness, and exact
accounting remain explicit interfaces for the H2 application.

This candidate has not been compiled.
-/

namespace FleetConcreteHistorySchedule

open FleetHostHistory
open scoped BigOperators Classical

def ValidHistory {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (t : ℕ) (old : Token → Option Destination) : Prop :=
  (∀ x, (∃ y, old x = some y) ↔ (host x).val < t) ∧
  (∀ x y, old x = some y → admissible x y) ∧
  (∀ x x' y, label x = label x' →
    old x = some y → old x' = some y → x = x') ∧
  (∀ x x' y, host x = host x' →
    old x = some y → old x' = some y → x = x')

theorem valid_history_initial {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop) :
    ValidHistory host label admissible 0 (fun _ => none) := by
  unfold ValidHistory
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x y hxy
    cases hxy
  · intro x x' y hlabel hxy hx'y
    cases hxy
  · intro x x' y hhost hxy hx'y
    cases hxy

theorem valid_history_after_step {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (t : ℕ) (ht : t < n) (old choice : Token → Option Destination)
    (hvalid : ValidHistory host label admissible t old)
    (hcover : ∀ x, host x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y)
    (hlegal : ∀ x y, host x = (⟨t, ht⟩ : Fin n) →
      choice x = some y → admissible x y)
    (hinj : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) →
      host x' = (⟨t, ht⟩ : Fin n) →
      choice x = some y → choice x' = some y → x = x')
    (hfresh : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ValidHistory host label admissible (t + 1)
      (assignHost host (⟨t, ht⟩ : Fin n) old choice) := by
  rcases hvalid with ⟨hdomain, holdLegal, holdGuest, holdHost⟩
  have hnewDomain := assigned_domain_after_step host (⟨t, ht⟩ : Fin n)
    (fun u : Fin n => u.val < t) old choice hdomain hcover
  have hnewInvariant := legality_and_injectivity_after_step
    host label admissible (⟨t, ht⟩ : Fin n) old choice
    holdLegal holdGuest holdHost hlegal hinj hfresh
  refine ⟨?_, hnewInvariant.1, hnewInvariant.2.1, hnewInvariant.2.2⟩
  intro x
  apply (hnewDomain x).trans
  constructor
  · rintro (hbefore | heq)
    · omega
    · have hval : (host x).val = t := congrArg (fun u : Fin n => u.val) heq
      omega
  · intro hnext
    by_cases hbefore : (host x).val < t
    · exact Or.inl hbefore
    · apply Or.inr
      apply Fin.ext
      change (host x).val = t
      omega

theorem total_destinations_of_valid_history
    {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (history : Token → Option Destination)
    (hvalid : ValidHistory host label admissible n history) :
    ∃ dest : Token → Destination,
      (∀ x, history x = some (dest x)) ∧
      (∀ x, admissible x (dest x)) ∧
      (∀ x x', label x = label x' → dest x = dest x' → x = x') ∧
      (∀ x x', host x = host x' → dest x = dest x' → x = x') := by
  rcases hvalid with ⟨hdomain, hlegal, hguest, hhost⟩
  have hassigned : ∀ x, ∃ y, history x = some y :=
    fun x => (hdomain x).mpr (host x).isLt
  let dest : Token → Destination := fun x => Classical.choose (hassigned x)
  have hdest : ∀ x, history x = some (dest x) :=
    fun x => Classical.choose_spec (hassigned x)
  refine ⟨dest, hdest, ?_, ?_, ?_⟩
  · intro x
    exact hlegal x (dest x) (hdest x)
  · intro x x' hlabel heq
    exact hguest x x' (dest x) hlabel (hdest x)
      ((hdest x').trans (congrArg some heq.symm))
  · intro x x' hsameHost heq
    exact hhost x x' (dest x) hsameHost (hdest x)
      ((hdest x').trans (congrArg some heq.symm))

theorem exists_concrete_history_schedule
    {Token Guest Destination Test : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (tests : Finset Test) (W : ℝ) (hW : 0 < W)
    (load credit : ℕ → (Token → Option Destination) → Test → ℝ)
    (pool : ℕ → (Token → Option Destination) → Finset (Token → Option Destination))
    (allowance : ℕ → (Token → Option Destination) → Test → ℝ)
    (increment : ℕ → (Token → Option Destination) →
      (Token → Option Destination) → Test → ℝ)
    (havailable : ∀ t, t < n → ∀ old,
      ValidHistory host label admissible t old →
      FleetPotential.potential tests W (load t old) (credit t old) ≤
        FleetPotential.potential tests W
          (load 0 (fun _ => none)) (credit 0 (fun _ => none)) →
      (pool t old).Nonempty ∧
      (∀ i ∈ tests, 0 ≤ allowance t old i) ∧
      (∀ choice ∈ pool t old, ∀ i ∈ tests,
        0 ≤ increment t old choice i ∧ increment t old choice i ≤ W) ∧
      (∀ i ∈ tests,
        (∑ choice ∈ pool t old, increment t old choice i) ≤
          ((pool t old).card : ℝ) * allowance t old i))
    (hchoices : ∀ t (ht : t < n) old,
      ValidHistory host label admissible t old → ∀ choice ∈ pool t old,
      (∀ x, host x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y) ∧
      (∀ x y, host x = (⟨t, ht⟩ : Fin n) →
        choice x = some y → admissible x y) ∧
      (∀ x x' y, host x = (⟨t, ht⟩ : Fin n) →
        host x' = (⟨t, ht⟩ : Fin n) →
        choice x = some y → choice x' = some y → x = x') ∧
      (∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
        choice x = some y → old x' = some y → False))
    (haccount : ∀ t (ht : t < n) old,
      ValidHistory host label admissible t old → ∀ choice ∈ pool t old,
      (∀ i ∈ tests,
        load (t + 1) (assignHost host (⟨t, ht⟩ : Fin n) old choice) i =
          load t old i + increment t old choice i) ∧
      (∀ i ∈ tests,
        credit (t + 1) (assignHost host (⟨t, ht⟩ : Fin n) old choice) i =
          credit t old i + allowance t old i)) :
    ∃ histories : ℕ → (Token → Option Destination), ∃ dest : Token → Destination,
      histories 0 = (fun _ => none) ∧
      (∀ t, t ≤ n → ValidHistory host label admissible t (histories t)) ∧
      (∀ t, t ≤ n →
        FleetPotential.potential tests W (load t (histories t)) (credit t (histories t)) ≤
          FleetPotential.potential tests W
            (load 0 (fun _ => none)) (credit 0 (fun _ => none))) ∧
      (∀ t (ht : t < n), ∃ choice ∈ pool t (histories t),
        histories (t + 1) = assignHost host (⟨t, ht⟩ : Fin n) (histories t) choice) ∧
      (∀ x, histories n x = some (dest x)) ∧
      (∀ x, admissible x (dest x)) ∧
      (∀ x x', label x = label x' → dest x = dest x' → x = x') ∧
      (∀ x x', host x = host x' → dest x = dest x' → x = x') := by
  let initial : ℕ × (Token → Option Destination) := (0, fun _ => none)
  let valid : ℕ → (ℕ × (Token → Option Destination)) → Prop :=
    fun t state => state.1 = t ∧ ValidHistory host label admissible t state.2
  let update : ℕ → (ℕ × (Token → Option Destination)) →
      (Token → Option Destination) → (ℕ × (Token → Option Destination)) :=
    fun t state choice =>
      (t + 1, if ht : t < n then assignHost host (⟨t, ht⟩ : Fin n) state.2 choice
        else state.2)
  obtain ⟨path, hzero, hpotential, hvalid, hpath⟩ :=
    FleetPotentialSchedule.exists_adaptive_potential_schedule
      n initial tests W hW
      (fun state : ℕ × (Token → Option Destination) => load state.1 state.2)
      (fun state : ℕ × (Token → Option Destination) => credit state.1 state.2)
      valid
      (show valid 0 initial from ⟨rfl, valid_history_initial host label admissible⟩)
      (fun t state => pool t state.2)
      update
      (fun t state => allowance t state.2)
      (fun t state choice => increment t state.2 choice)
      (by
        intro t ht state hstate hpotential
        rcases hstate with ⟨hclock, hold⟩
        exact havailable t ht state.2 hold
          (by simpa only [initial, hclock] using hpotential))
      (by
        intro t ht state hstate choice hchoice
        rcases hstate with ⟨hclock, hold⟩
        obtain ⟨hcover, hlegal, hinj, hfresh⟩ :=
          hchoices t ht state.2 hold choice hchoice
        have hnext := valid_history_after_step host label admissible
          t ht state.2 choice hold hcover hlegal hinj hfresh
        obtain ⟨hload, hcredit⟩ := haccount t ht state.2 hold choice hchoice
        refine ⟨?_, ?_, ?_⟩
        · change (update t state choice).1 = t + 1 ∧
            ValidHistory host label admissible (t + 1) (update t state choice).2
          refine ⟨rfl, ?_⟩
          simpa only [update, dif_pos ht] using hnext
        · intro i hi
          simpa only [update, dif_pos ht, hclock] using hload i hi
        · intro i hi
          simpa only [update, dif_pos ht, hclock] using hcredit i hi)
  have hfinal : ValidHistory host label admissible n (path n).2 :=
    (hvalid n le_rfl).2
  obtain ⟨dest, hdest, hlegal, hguest, hhost⟩ :=
    total_destinations_of_valid_history host label admissible (path n).2 hfinal
  refine ⟨fun t => (path t).2, dest, ?_, ?_, ?_, ?_, hdest, hlegal, hguest, hhost⟩
  · have hproject := congrArg
      (fun state : ℕ × (Token → Option Destination) => state.2) hzero
    simpa only [initial] using hproject
  · intro t ht
    exact (hvalid t ht).2
  · intro t ht
    have hclock : (path t).1 = t := (hvalid t ht).1
    simpa only [initial, hclock] using hpotential t
  · intro t ht
    obtain ⟨choice, hchoice, hstep⟩ := hpath t ht
    refine ⟨choice, hchoice, ?_⟩
    have hproject := congrArg
      (fun state : ℕ × (Token → Option Destination) => state.2) hstep
    simpa only [update, dif_pos ht] using hproject

end FleetConcreteHistorySchedule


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
  have hassign : FleetHostHistory.assignHost host u old choice =
      (fun x => if host x = u then choice x else old x) := by
    funext x
    by_cases hx : host x = u <;>
      simp only [FleetHostHistory.assignHost, hx, if_true, if_false]
  have h := _root_.FleetHostHistory.used_destinations_after_step
    host label u old choice k hunassigned
  rw [hassign] at h
  apply Finset.ext
  intro y
  simpa only [FleetHostHistory.usedDestinations, FleetHostHistory.chosenDestinations,
    Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and] using
    (Finset.ext_iff.mp h y)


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
  have hassign : FleetHostHistory.assignHost host u old choice =
      (fun x => if host x = u then choice x else old x) := by
    funext x
    by_cases hx : host x = u <;>
      simp only [FleetHostHistory.assignHost, hx, if_true, if_false]
  have hused (history : Token → Option Destination) :
      (FleetHostHistory.usedDestinations label history k ∩ R).card =
        ((Finset.univ.filter fun y => ∃ x, label x = k ∧ history x = some y) ∩ R).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro y
    simp only [FleetHostHistory.usedDestinations, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hchosen :
      (FleetHostHistory.chosenDestinations host label u choice k ∩ R).card =
        ((Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧
          choice x = some y) ∩ R).card := by
    apply congrArg Finset.card
    apply Finset.ext
    intro y
    simp only [FleetHostHistory.chosenDestinations, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have h := _root_.FleetHostHistory.restricted_card_increment
    host label u old choice k R hunassigned hfresh
  rw [hassign] at h
  calc
    ((Finset.univ.filter fun y => ∃ x, label x = k ∧
        (if host x = u then choice x else old x) = some y) ∩ R).card =
      (FleetHostHistory.usedDestinations label
        (fun x => if host x = u then choice x else old x) k ∩ R).card :=
          (hused _).symm
    _ = (FleetHostHistory.usedDestinations label old k ∩ R).card +
        (FleetHostHistory.chosenDestinations host label u choice k ∩ R).card := h
    _ = ((Finset.univ.filter fun y => ∃ x, label x = k ∧ old x = some y) ∩ R).card +
        ((Finset.univ.filter fun y => ∃ x, label x = k ∧ host x = u ∧
          choice x = some y) ∩ R).card := by rw [hused, hchosen]


end FleetHostHistoryGuard


/-! Literal guards: the complete history invariant, host update, and potential are expanded. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetConcreteHistoryScheduleGuard

theorem valid_history_initial_guard {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop) :
    ((∀ x, (∃ y, (fun _ : Token => (none : Option Destination)) x = some y) ↔ (host x).val < 0) ∧
      (∀ x y, (fun _ : Token => (none : Option Destination)) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (fun _ : Token => (none : Option Destination)) x = some y → (fun _ : Token => (none : Option Destination)) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (fun _ : Token => (none : Option Destination)) x = some y → (fun _ : Token => (none : Option Destination)) x' = some y → x = x')) := by
  simpa only [FleetConcreteHistorySchedule.ValidHistory,
    FleetHostHistory.assignHost, FleetPotential.potential] using
    (_root_.FleetConcreteHistorySchedule.valid_history_initial
      host label admissible)


theorem valid_history_after_step_guard {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (t : ℕ) (ht : t < n) (old choice : Token → Option Destination)
    (hvalid : ((∀ x, (∃ y, (old) x = some y) ↔ (host x).val < t) ∧
      (∀ x y, (old) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (old) x = some y → (old) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (old) x = some y → (old) x' = some y → x = x')))
    (hcover : ∀ x, host x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y)
    (hlegal : ∀ x y, host x = (⟨t, ht⟩ : Fin n) →
      choice x = some y → admissible x y)
    (hinj : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) →
      host x' = (⟨t, ht⟩ : Fin n) →
      choice x = some y → choice x' = some y → x = x')
    (hfresh : ∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
      choice x = some y → old x' = some y → False) :
    ((∀ x, (∃ y, (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x = some y) ↔ (host x).val < (t + 1)) ∧
      (∀ x y, (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x = some y → (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x = some y → (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) x' = some y → x = x')) := by
  simpa only [FleetConcreteHistorySchedule.ValidHistory,
    FleetHostHistory.assignHost, FleetPotential.potential] using
    (_root_.FleetConcreteHistorySchedule.valid_history_after_step
      host label admissible t ht old choice hvalid hcover hlegal hinj hfresh)


theorem total_destinations_of_valid_history_guard
    {Token Guest Destination : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (history : Token → Option Destination)
    (hvalid : ((∀ x, (∃ y, (history) x = some y) ↔ (host x).val < n) ∧
      (∀ x y, (history) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (history) x = some y → (history) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (history) x = some y → (history) x' = some y → x = x'))) :
    ∃ dest : Token → Destination,
      (∀ x, history x = some (dest x)) ∧
      (∀ x, admissible x (dest x)) ∧
      (∀ x x', label x = label x' → dest x = dest x' → x = x') ∧
      (∀ x x', host x = host x' → dest x = dest x' → x = x') := by
  simpa only [FleetConcreteHistorySchedule.ValidHistory,
    FleetHostHistory.assignHost, FleetPotential.potential] using
    (_root_.FleetConcreteHistorySchedule.total_destinations_of_valid_history
      host label admissible history hvalid)


theorem exists_concrete_history_schedule_guard
    {Token Guest Destination Test : Type*} {n : ℕ}
    (host : Token → Fin n) (label : Token → Guest)
    (admissible : Token → Destination → Prop)
    (tests : Finset Test) (W : ℝ) (hW : 0 < W)
    (load credit : ℕ → (Token → Option Destination) → Test → ℝ)
    (pool : ℕ → (Token → Option Destination) → Finset (Token → Option Destination))
    (allowance : ℕ → (Token → Option Destination) → Test → ℝ)
    (increment : ℕ → (Token → Option Destination) →
      (Token → Option Destination) → Test → ℝ)
    (havailable : ∀ t, t < n → ∀ old,
      ((∀ x, (∃ y, (old) x = some y) ↔ (host x).val < t) ∧
      (∀ x y, (old) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (old) x = some y → (old) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (old) x = some y → (old) x' = some y → x = x')) →
      (∑ i ∈ tests, Real.exp ((load t old i - 2 * credit t old i) / W)) ≤
        (∑ i ∈ tests, Real.exp ((load 0 (fun _ => none) i - 2 * credit 0 (fun _ => none) i) / W)) →
      (pool t old).Nonempty ∧
      (∀ i ∈ tests, 0 ≤ allowance t old i) ∧
      (∀ choice ∈ pool t old, ∀ i ∈ tests,
        0 ≤ increment t old choice i ∧ increment t old choice i ≤ W) ∧
      (∀ i ∈ tests,
        (∑ choice ∈ pool t old, increment t old choice i) ≤
          ((pool t old).card : ℝ) * allowance t old i))
    (hchoices : ∀ t (ht : t < n) old,
      ((∀ x, (∃ y, (old) x = some y) ↔ (host x).val < t) ∧
      (∀ x y, (old) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (old) x = some y → (old) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (old) x = some y → (old) x' = some y → x = x')) → ∀ choice ∈ pool t old,
      (∀ x, host x = (⟨t, ht⟩ : Fin n) → ∃ y, choice x = some y) ∧
      (∀ x y, host x = (⟨t, ht⟩ : Fin n) →
        choice x = some y → admissible x y) ∧
      (∀ x x' y, host x = (⟨t, ht⟩ : Fin n) →
        host x' = (⟨t, ht⟩ : Fin n) →
        choice x = some y → choice x' = some y → x = x') ∧
      (∀ x x' y, host x = (⟨t, ht⟩ : Fin n) → label x = label x' →
        choice x = some y → old x' = some y → False))
    (haccount : ∀ t (ht : t < n) old,
      ((∀ x, (∃ y, (old) x = some y) ↔ (host x).val < t) ∧
      (∀ x y, (old) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (old) x = some y → (old) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (old) x = some y → (old) x' = some y → x = x')) → ∀ choice ∈ pool t old,
      (∀ i ∈ tests,
        load (t + 1) (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) i =
          load t old i + increment t old choice i) ∧
      (∀ i ∈ tests,
        credit (t + 1) (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else old x) i =
          credit t old i + allowance t old i)) :
    ∃ histories : ℕ → (Token → Option Destination), ∃ dest : Token → Destination,
      histories 0 = (fun _ => none) ∧
      (∀ t, t ≤ n → ((∀ x, (∃ y, (histories t) x = some y) ↔ (host x).val < t) ∧
      (∀ x y, (histories t) x = some y → admissible x y) ∧
      (∀ x x' y, label x = label x' →
        (histories t) x = some y → (histories t) x' = some y → x = x') ∧
      (∀ x x' y, host x = host x' →
        (histories t) x = some y → (histories t) x' = some y → x = x'))) ∧
      (∀ t, t ≤ n →
        (∑ i ∈ tests, Real.exp ((load t (histories t) i - 2 * credit t (histories t) i) / W)) ≤
          (∑ i ∈ tests, Real.exp ((load 0 (fun _ => none) i - 2 * credit 0 (fun _ => none) i) / W))) ∧
      (∀ t (ht : t < n), ∃ choice ∈ pool t (histories t),
        histories (t + 1) = (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else histories t x)) ∧
      (∀ x, histories n x = some (dest x)) ∧
      (∀ x, admissible x (dest x)) ∧
      (∀ x x', label x = label x' → dest x = dest x' → x = x') ∧
      (∀ x x', host x = host x' → dest x = dest x' → x = x') := by
  have hassign (t : ℕ) (ht : t < n)
      (history choice : Token → Option Destination) :
      FleetHostHistory.assignHost host (⟨t, ht⟩ : Fin n) history choice =
        (fun x => if host x = (⟨t, ht⟩ : Fin n) then choice x else history x) := by
    funext x
    by_cases hx : host x = (⟨t, ht⟩ : Fin n)
    · simp only [FleetHostHistory.assignHost, if_pos hx]
    · simp only [FleetHostHistory.assignHost, if_neg hx]
  simpa only [FleetConcreteHistorySchedule.ValidHistory,
    FleetPotential.potential, hassign] using
    (_root_.FleetConcreteHistorySchedule.exists_concrete_history_schedule
      host label admissible tests W hW load credit pool allowance increment havailable hchoices haccount)

end FleetConcreteHistoryScheduleGuard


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
#print axioms _root_.FleetConcreteHistorySchedule.valid_history_initial
#print axioms _root_.FleetConcreteHistoryScheduleGuard.valid_history_initial_guard
#print axioms _root_.FleetConcreteHistorySchedule.valid_history_after_step
#print axioms _root_.FleetConcreteHistoryScheduleGuard.valid_history_after_step_guard
#print axioms _root_.FleetConcreteHistorySchedule.total_destinations_of_valid_history
#print axioms _root_.FleetConcreteHistoryScheduleGuard.total_destinations_of_valid_history_guard
#print axioms _root_.FleetConcreteHistorySchedule.exists_concrete_history_schedule
#print axioms _root_.FleetConcreteHistoryScheduleGuard.exists_concrete_history_schedule_guard
