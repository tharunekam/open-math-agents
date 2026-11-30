import Mathlib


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
Exact numerical load-budget bridge for section 6(B) of H2_MATH_PROOF_AUDIT.md.

The constants are q = mu^4/65536, d = mu^2*p/4096, and
B = mu^2*p*n/256. This source is an isolated UNCOMPILED candidate.
It supplies a strict numerical margin, not a graph schedule or H2 proof.
No sign assumption on credit or scaleLog and no upper bound on mu is needed.
-/

namespace FleetH2Budget

/-- The credit and logarithmic allowances together use strictly less than
49/128 of the deletion budget. All constants are stated explicitly. -/
theorem scalar_load_budget_margin {μ p n credit scaleLog : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hpq : p < μ^4 / 65536)
    (hcredit : credit ≤ 25 * p^2 * n / μ^2)
    (hscale : scaleLog ≤ 3 * μ^2 * p * n / 4096) :
    2 * credit + scaleLog < (49 / 128 : ℝ) * (μ^2 * p * n / 256) ∧
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) < μ^2 * p * n / 256 := by
  have hμ2 : 0 < μ^2 := by positivity
  have hsmall : p * 65536 < μ^4 :=
    (lt_div_iff₀ (show (0 : ℝ) < 65536 by norm_num)).mp hpq
  have hscaled : (p * 65536) * (25 * p * n) < μ^4 * (25 * p * n) :=
    mul_lt_mul_of_pos_right hsmall (by positivity)
  have hcreditBound : 25 * p^2 * n / μ^2 < 25 * μ^2 * p * n / 65536 := by
    apply (div_lt_iff₀ hμ2).2
    nlinarith only [hscaled]
  have hcreditStrict : credit < 25 * μ^2 * p * n / 65536 :=
    hcredit.trans_lt hcreditBound
  have hbudget : 0 < μ^2 * p * n / 256 := by positivity
  constructor
  · nlinarith only [hcreditStrict, hscale]
  · nlinarith only [hbudget]

/-- The logarithmic test-count allowance for every real n at least two. -/
theorem log_two_mul_sq_le_three_log (n : ℝ) (hn : 2 ≤ n) :
    Real.log (2 * n^2) ≤ 3 * Real.log n := by
  have hnpos : 0 < n := by linarith
  have hargpos : 0 < 2 * n^2 := by positivity
  have hcube : 2 * n^2 ≤ n^3 := by
    have h := mul_le_mul_of_nonneg_right hn (sq_nonneg n)
    nlinarith only [h]
  calc
    Real.log (2 * n^2) ≤ Real.log (n^3) := Real.log_le_log hargpos hcube
    _ = 3 * Real.log n := by rw [Real.log_pow] <;> norm_num

/-- Substituting d = mu^2*p/4096 and W = d*n/log n gives a positive scale
and the exact logarithmic allowance used by the scalar budget bridge. -/
theorem logarithmic_scale_bound {μ p n : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (hn : 2 ≤ n) :
    0 < (μ^2 * p / 4096) * n / Real.log n ∧
      ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) ≤
        3 * μ^2 * p * n / 4096 := by
  have hnpos : 0 < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hW : 0 < (μ^2 * p / 4096) * n / Real.log n := by positivity
  refine ⟨hW, ?_⟩
  calc
    ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) ≤
        ((μ^2 * p / 4096) * n / Real.log n) * (3 * Real.log n) :=
      mul_le_mul_of_nonneg_left (log_two_mul_sq_le_three_log n hn) (le_of_lt hW)
    _ = 3 * μ^2 * p * n / 4096 := by
      field_simp [ne_of_gt hlog] <;> ring

/-- The complete strict budget margin after the actual H2 scale substitution.
This is the numerical implication needed before selecting the next local pool. -/
theorem load_budget_margin_of_logarithmic_scale {μ p n credit : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (hn : 2 ≤ n)
    (hpq : p < μ^4 / 65536)
    (hcredit : credit ≤ 25 * p^2 * n / μ^2) :
    2 * credit +
        ((μ^2 * p / 4096) * n / Real.log n) * Real.log (2 * n^2) <
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) ∧
      (49 / 128 : ℝ) * (μ^2 * p * n / 256) < μ^2 * p * n / 256 := by
  exact scalar_load_budget_margin hμ hp (by linarith) hpq hcredit
    (logarithmic_scale_bound hμ hp hn).2

end FleetH2Budget


/-!
Actual finite H2 row/column test space and the potential-to-loss implication.
The dependencies are the already kernel-checked potential load bound and the
explicit logarithmic budget. This append is an uncompiled proof attempt.
-/

open scoped BigOperators Classical

namespace FleetH2TestBudget

abbrev Test (n : ℕ) := (Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)

/-- The row tests and column tests together have at most two n-squared entries. -/
theorem test_card_le (n : ℕ) : Fintype.card (Test n) ≤ 2 * n ^ 2 := by
  let guestIndex : Set.Icc 2 n → Fin n := fun k =>
    ⟨k.val - 1, by
      have hkLower : 2 ≤ k.val := k.property.1
      have hkUpper : k.val ≤ n := k.property.2
      omega⟩
  have hinj : Function.Injective guestIndex := by
    intro k l h
    apply Subtype.ext
    have heq := congrArg (fun x : Fin n => x.val) h
    change k.val - 1 = l.val - 1 at heq
    have hkLower : 2 ≤ k.val := k.property.1
    have hlLower : 2 ≤ l.val := l.property.1
    omega
  have hguest : Fintype.card (Set.Icc 2 n) ≤ n := by
    calc
      Fintype.card (Set.Icc 2 n) ≤ Fintype.card (Fin n) :=
        Fintype.card_le_of_injective guestIndex hinj
      _ = n := Fintype.card_fin n
  calc
    Fintype.card (Test n) = n * Fintype.card (Set.Icc 2 n) + n * n := by
      simp only [Test, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    _ ≤ n * n + n * n := Nat.add_le_add_right (Nat.mul_le_mul_left n hguest) _
    _ = 2 * n ^ 2 := by ring

/-- The concrete finite test count turns the potential invariant into a
strict load bound, with the original H2 constants and no additional slack. -/
theorem loads_below_deletion_budget (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hp : 0 < p)
    (hpq : p < μ ^ 4 / 65536)
    (load credit : Test n → ℝ)
    (hcredit : ∀ i, credit i ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2)
    (hpotential :
      (∑ i : Test n,
        Real.exp ((load i - 2 * credit i) /
          ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)))) ≤
        (Fintype.card (Test n) : ℝ)) :
    ∀ i, load i < μ ^ 2 * (p * (n : ℝ) / 2) / 128 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith only [hnR]
  have hC : 0 < 2 * (n : ℝ) ^ 2 := by positivity
  have hcard : (Fintype.card (Test n) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    exact_mod_cast test_card_le n
  have hW := (FleetH2Budget.logarithmic_scale_bound hμ hp hnR).1
  intro i
  have hbound := FleetPotentialSchedule.load_le_of_potential_bound
    (Finset.univ : Finset (Test n)) i (Finset.mem_univ i)
    ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ))
    (2 * (n : ℝ) ^ 2) hW hC load credit (hpotential.trans hcard)
  have hbudget := FleetH2Budget.load_budget_margin_of_logarithmic_scale
    hμ hp hnR hpq (hcredit i)
  have hstrict : load i < μ ^ 2 * p * (n : ℝ) / 256 :=
    hbound.trans_lt (hbudget.1.trans hbudget.2)
  convert hstrict using 1 <;> ring

/-- Applied to the literal row intersections and eligible weighted columns,
the potential invariant gives precisely the two local-pool loss premises.
The used set may be frozen separately at each prospective host. -/
theorem row_column_losses_below_budget (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hp : 0 < p)
    (hpq : p < μ ^ 4 / 65536)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (used : Fin n → Set.Icc 2 n → Finset (Fin n))
    (credit : Test n → ℝ)
    (hcredit : ∀ i, credit i ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2)
    (hpotential :
      (∑ i : Test n,
        Real.exp (((match i with
          | Sum.inl (u, k) => ((D u ∩ A k ∩ used u k).card : ℝ)
          | Sum.inr (u, y) => if y ∈ D u then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0
            else 0) - 2 * credit i) /
          ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)))) ≤
        (Fintype.card (Test n) : ℝ)) :
    ∀ u,
      (∀ k, ((D u ∩ A k ∩ used u k).card : ℝ) <
        μ ^ 2 * (p * (n : ℝ) / 2) / 128) ∧
      (∀ y ∈ D u,
        (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0) <
          μ ^ 2 * (p * (n : ℝ) / 2) / 128) := by
  let load : Test n → ℝ := fun i => match i with
    | Sum.inl (u, k) => ((D u ∩ A k ∩ used u k).card : ℝ)
    | Sum.inr (u, y) => if y ∈ D u then
        ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0
      else 0
  have hload := loads_below_deletion_budget n μ p hn hμ hp hpq
    load credit hcredit hpotential
  intro u
  constructor
  · intro k
    exact hload (Sum.inl (u, k))
  · intro y hy
    simpa only [load, if_pos hy] using hload (Sum.inr (u, y))

end FleetH2TestBudget



/-!
UNCOMPILED across-host deterministic credit totals for the H2 potential.
The literal summands freeze at u >= v. Column credit is also zero outside
D v and D u, and eligibility y in A k is retained before invoking H9.
This file does not construct a legal schedule or prove the full H2 target.
-/

noncomputable section
open scoped BigOperators Classical

namespace FleetH2Credits

/-- Frozen row credits have total at most 8*p^2*n/mu^2. The overlap estimate
is only used for distinct hosts, because active credits require u < v. -/
theorem row_credit_total_le {U K Y : Type*} [Fintype U] [LinearOrder U]
    (D : U → Finset Y) (w : U → K → ℝ) (μ p n : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hw : ∀ u k, 0 ≤ w u k)
    (hoverlap : ∀ u v, u ≠ v → ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * n)
    (hmass : ∀ k, (∑ u, w u k) ≤ p * n / μ)
    (v : U) (k : K) :
    (∑ u, if u < v then
      (4 / (μ * p * n)) * w u k * ((D u ∩ D v).card : ℝ) else 0) ≤
      8 * p ^ 2 * n / μ ^ 2 := by
  classical
  let β : ℝ := 4 / (μ * p * n)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hcoefficient : 0 ≤ β * (2 * p ^ 2 * n) := by positivity
  change (∑ u, if u < v then β * w u k * ((D u ∩ D v).card : ℝ) else 0) ≤
    8 * p ^ 2 * n / μ ^ 2
  calc
    (∑ u, if u < v then β * w u k * ((D u ∩ D v).card : ℝ) else 0) ≤
        ∑ u, β * w u k * (2 * p ^ 2 * n) := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases huv : u < v
      · simp only [if_pos huv]
        exact mul_le_mul_of_nonneg_left (hoverlap u v (ne_of_lt huv))
          (mul_nonneg hβ (hw u k))
      · simp only [if_neg huv]
        exact mul_nonneg (mul_nonneg hβ (hw u k)) (by positivity)
    _ = (β * (2 * p ^ 2 * n)) * (∑ u, w u k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ ≤ (β * (2 * p ^ 2 * n)) * (p * n / μ) :=
      mul_le_mul_of_nonneg_left (hmass k) hcoefficient
    _ = 8 * p ^ 2 * n / μ ^ 2 := by
      dsimp [β]
      field_simp [ne_of_gt hμ, ne_of_gt hp, ne_of_gt hn] <;> ring

/-- Frozen weighted column credits total at most 25*p^2*n/mu^2.
H9 remains conditional on y in A k, and the right-degree estimate remains
conditional on y in D v. The conclusion holds for every y, with zero credit
when y is outside D v. -/
theorem column_credit_total_le {U K Y : Type*}
    [Fintype U] [LinearOrder U] [Fintype K]
    (D : U → Finset Y) (A : K → Finset Y) (w : U → K → ℝ)
    (μ p n : ℝ) (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < n)
    (hμOne : μ ≤ 1) (hpQuarter : p ≤ 1 / 4)
    (hw : ∀ u k, 0 ≤ w u k)
    (hincoming : ∀ k, ∀ y ∈ A k,
      (∑ u, if y ∈ D u then w u k else 0) ≤ 10 * p ^ 2 * n / μ)
    (hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k, if y ∈ A k then w v k else 0) ≤
        (1 + p) * μ * (p * n / 2))
    (v : U) (y : Y) :
    (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * n)) *
        (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
      25 * p ^ 2 * n / μ ^ 2 := by
  classical
  let β : ℝ := 4 / (μ * p * n)
  let C : ℝ := 10 * p ^ 2 * n / μ
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
    β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
      25 * p ^ 2 * n / μ ^ 2
  by_cases hy : y ∈ D v
  · have hterm_nonneg (u : U) :
        0 ≤ ∑ k, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0 := by
      apply Finset.sum_nonneg
      intro k hk
      by_cases hA : y ∈ A k
      · simp only [if_pos hA]
        apply mul_nonneg (hw v k)
        by_cases hD : y ∈ D u
        · simpa only [if_pos hD] using hw u k
        · simp only [if_neg hD, le_refl]
      · simp only [if_neg hA, le_refl]
    have hremove (u : U) :
        (if u < v ∧ y ∈ D v ∧ y ∈ D u then
          β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
        β * (∑ k, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) := by
      by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
      · simp only [if_pos hactive, if_pos hactive.2.2, le_refl]
      · simp only [if_neg hactive]
        exact mul_nonneg hβ (hterm_nonneg u)
    have hgroup (k : K) :
        (∑ u, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) =
        if y ∈ A k then
          w v k * (∑ u, if y ∈ D u then w u k else 0) else 0 := by
      by_cases hA : y ∈ A k
      · simp only [if_pos hA, Finset.mul_sum]
      · simp only [if_neg hA, Finset.sum_const_zero]
    have hincoming_scaled :
        (∑ k, if y ∈ A k then
          w v k * (∑ u, if y ∈ D u then w u k else 0) else 0) ≤
        ∑ k, if y ∈ A k then w v k * C else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hA : y ∈ A k
      · simp only [if_pos hA]
        exact mul_le_mul_of_nonneg_left (hincoming k y hA) (hw v k)
      · simp only [if_neg hA, le_refl]
    have hlabels : (∑ k, if y ∈ A k then w v k * C else 0) =
        C * (∑ k, if y ∈ A k then w v k else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hA : y ∈ A k
      · simp only [if_pos hA]
        exact mul_comm _ _
      · simp only [if_neg hA, mul_zero]
    have hfactor : 20 * (1 + p) ≤ 25 := by linarith only [hpQuarter]
    have hmuFactor := mul_le_mul_of_nonneg_left hμOne
      (show 0 ≤ 20 * (1 + p) by positivity)
    have hcoef : 20 * (1 + p) * μ ≤ 25 := by
      nlinarith only [hfactor, hmuFactor]
    have hscaled := mul_le_mul_of_nonneg_right hcoef
      (show 0 ≤ p ^ 2 * n by positivity)
    have hfinal : 20 * (1 + p) * p ^ 2 * n / μ ≤
        25 * p ^ 2 * n / μ ^ 2 := by
      apply (le_div_iff₀ (show 0 < μ ^ 2 by positivity)).2
      calc
        (20 * (1 + p) * p ^ 2 * n / μ) * μ ^ 2 =
            20 * (1 + p) * μ * p ^ 2 * n := by
          field_simp [ne_of_gt hμ] <;> ring
        _ ≤ 25 * p ^ 2 * n := by nlinarith only [hscaled]
    calc
      (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
        β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) ≤
          ∑ u, β * (∑ k, if y ∈ A k then
            w v k * (if y ∈ D u then w u k else 0) else 0) :=
        Finset.sum_le_sum (fun u hu => hremove u)
      _ = β * (∑ u, ∑ k, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) := by
        rw [Finset.mul_sum]
      _ = β * (∑ k, ∑ u, if y ∈ A k then
          w v k * (if y ∈ D u then w u k else 0) else 0) := by
        rw [Finset.sum_comm]
      _ = β * (∑ k, if y ∈ A k then
          w v k * (∑ u, if y ∈ D u then w u k else 0) else 0) := by
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        exact hgroup k
      _ ≤ β * (∑ k, if y ∈ A k then w v k * C else 0) :=
        mul_le_mul_of_nonneg_left hincoming_scaled hβ
      _ = β * (C * (∑ k, if y ∈ A k then w v k else 0)) := by rw [hlabels]
      _ ≤ β * (C * ((1 + p) * μ * (p * n / 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hdegree v y hy) hC) hβ
      _ = 20 * (1 + p) * p ^ 2 * n / μ := by
        dsimp [β, C]
        field_simp [ne_of_gt hμ, ne_of_gt hp, ne_of_gt hn] <;> ring
      _ ≤ 25 * p ^ 2 * n / μ ^ 2 := hfinal
  · calc
      (∑ u, if u < v ∧ y ∈ D v ∧ y ∈ D u then
        β * (∑ k, if y ∈ A k then w v k * w u k else 0) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        exact if_neg (fun hactive => hy hactive.2.1)
      _ ≤ 25 * p ^ 2 * n / μ ^ 2 := by positivity

end FleetH2Credits

end


/-!
Concrete finite prefixes of the checked H2 row and column allowances.

The prefix is indexed by the actual host value, starts at zero, and adds
the current host's frozen allowance at each stage. Both concrete bundles
include allowance nonnegativity, a uniform bound on every prefix, and exact
freezing at and after the prospective host, including beyond the horizon.
No history schedule or completed assignment is assumed.

This append has not been compiled.
-/

noncomputable section

namespace FleetCreditPrefixes

open scoped BigOperators Classical

def creditPrefix {n : ℕ} (allowance : Fin n → ℝ) (t : ℕ) : ℝ :=
  ∑ u : Fin n, if u.val < t then allowance u else 0

def rowAllowance {K Y : Type*} {n : ℕ}
    (D : Fin n → Finset Y) (w : Fin n → K → ℝ) (μ p : ℝ)
    (v : Fin n) (k : K) (u : Fin n) : ℝ :=
  if u < v then
    (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ)
  else 0

def columnAllowance {K Y : Type*} [Fintype K] {n : ℕ}
    (D : Fin n → Finset Y) (A : K → Finset Y) (w : Fin n → K → ℝ)
    (μ p : ℝ) (v : Fin n) (y : Y) (u : Fin n) : ℝ :=
  if u < v ∧ y ∈ D v ∧ y ∈ D u then
    (4 / (μ * p * (n : ℝ))) *
      (∑ k, if y ∈ A k then w v k * w u k else 0)
  else 0

theorem credit_prefix_zero {n : ℕ} (allowance : Fin n → ℝ) :
    creditPrefix allowance 0 = 0 := by
  simp [creditPrefix]

theorem credit_prefix_step {n : ℕ} (allowance : Fin n → ℝ)
    (t : ℕ) (ht : t < n) :
    creditPrefix allowance (t + 1) =
      creditPrefix allowance t + allowance (⟨t, ht⟩ : Fin n) := by
  let current : Fin n := ⟨t, ht⟩
  have hsplit (u : Fin n) :
      (if u.val < t + 1 then allowance u else 0) =
        (if u.val < t then allowance u else 0) +
        (if u = current then allowance u else 0) := by
    by_cases hu : u = current
    · subst u
      simp [current]
    · have hval : u.val ≠ t := by
        intro hval
        apply hu
        apply Fin.ext
        exact hval
      have hiff : u.val < t + 1 ↔ u.val < t := by omega
      simp only [hiff, if_neg hu, add_zero]
  unfold creditPrefix
  calc
    (∑ u : Fin n, if u.val < t + 1 then allowance u else 0) =
        ∑ u : Fin n, ((if u.val < t then allowance u else 0) +
          (if u = current then allowance u else 0)) := by
      apply Finset.sum_congr rfl
      intro u hu
      exact hsplit u
    _ = (∑ u : Fin n, if u.val < t then allowance u else 0) +
        ∑ u : Fin n, if u = current then allowance u else 0 :=
      Finset.sum_add_distrib
    _ = (∑ u : Fin n, if u.val < t then allowance u else 0) +
        allowance (⟨t, ht⟩ : Fin n) := by
      simp [current]

theorem credit_prefix_bounds {n : ℕ} (allowance : Fin n → ℝ)
    (hnonneg : ∀ u, 0 ≤ allowance u) (t : ℕ) :
    0 ≤ creditPrefix allowance t ∧
      creditPrefix allowance t ≤ ∑ u, allowance u := by
  unfold creditPrefix
  constructor
  · apply Finset.sum_nonneg
    intro u hu
    by_cases hut : u.val < t
    · simpa only [if_pos hut] using hnonneg u
    · simp only [if_neg hut, le_refl]
  · apply Finset.sum_le_sum
    intro u hu
    by_cases hut : u.val < t
    · simp only [if_pos hut, le_refl]
    · simpa only [if_neg hut] using hnonneg u

theorem row_credit_prefix_bundle {K Y : Type*} {n : ℕ}
    (D : Fin n → Finset Y) (w : Fin n → K → ℝ) (μ p : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hw : ∀ u k, 0 ≤ w u k)
    (hoverlap : ∀ u v, u ≠ v →
      ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ))
    (hmass : ∀ k, (∑ u, w u k) ≤ p * (n : ℝ) / μ)
    (v : Fin n) (k : K) :
    (∀ u, 0 ≤ rowAllowance D w μ p v k u) ∧
    creditPrefix (rowAllowance D w μ p v k) 0 = 0 ∧
    (∀ t, 0 ≤ creditPrefix (rowAllowance D w μ p v k) t ∧
      creditPrefix (rowAllowance D w μ p v k) t ≤
        8 * p ^ 2 * (n : ℝ) / μ ^ 2) ∧
    (∀ t (ht : t < n),
      creditPrefix (rowAllowance D w μ p v k) (t + 1) =
        creditPrefix (rowAllowance D w μ p v k) t +
          rowAllowance D w μ p v k (⟨t, ht⟩ : Fin n)) ∧
    (∀ t, v.val ≤ t →
      creditPrefix (rowAllowance D w μ p v k) (t + 1) =
        creditPrefix (rowAllowance D w μ p v k) t) := by
  let allowance : Fin n → ℝ := rowAllowance D w μ p v k
  have hβ : 0 ≤ 4 / (μ * p * (n : ℝ)) := by positivity
  have hnonneg : ∀ u, 0 ≤ allowance u := by
    intro u
    by_cases huv : u < v
    · simpa only [allowance, rowAllowance, if_pos huv] using
        mul_nonneg (mul_nonneg hβ (hw u k))
          (show 0 ≤ ((D u ∩ D v).card : ℝ) by positivity)
    · simp only [allowance, rowAllowance, if_neg huv, le_refl]
  have htotal : (∑ u, allowance u) ≤ 8 * p ^ 2 * (n : ℝ) / μ ^ 2 :=
    FleetH2Credits.row_credit_total_le D w μ p (n : ℝ)
      hμ hp hn hw hoverlap hmass v k
  refine ⟨hnonneg, credit_prefix_zero allowance, ?_, ?_, ?_⟩
  · intro t
    have hprefix := credit_prefix_bounds allowance hnonneg t
    exact ⟨hprefix.1, hprefix.2.trans htotal⟩
  · intro t ht
    exact credit_prefix_step allowance t ht
  · intro t hvt
    change creditPrefix allowance (t + 1) = creditPrefix allowance t
    unfold creditPrefix
    apply Finset.sum_congr rfl
    intro u hu
    by_cases huv : u < v
    · have huv' : u.val < v.val := huv
      have hut : u.val < t := lt_of_lt_of_le huv' hvt
      have hutNext : u.val < t + 1 := by omega
      simp only [if_pos hut, if_pos hutNext]
    · simp only [allowance, rowAllowance, if_neg huv, ite_self]

theorem column_credit_prefix_bundle {K Y : Type*} [Fintype K] {n : ℕ}
    (D : Fin n → Finset Y) (A : K → Finset Y) (w : Fin n → K → ℝ)
    (μ p : ℝ) (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hμOne : μ ≤ 1) (hpQuarter : p ≤ 1 / 4)
    (hw : ∀ u k, 0 ≤ w u k)
    (hincoming : ∀ k, ∀ y ∈ A k,
      (∑ u, if y ∈ D u then w u k else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ)
    (hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k, if y ∈ A k then w v k else 0) ≤
        (1 + p) * μ * (p * (n : ℝ) / 2))
    (v : Fin n) (y : Y) :
    (∀ u, 0 ≤ columnAllowance D A w μ p v y u) ∧
    creditPrefix (columnAllowance D A w μ p v y) 0 = 0 ∧
    (∀ t, 0 ≤ creditPrefix (columnAllowance D A w μ p v y) t ∧
      creditPrefix (columnAllowance D A w μ p v y) t ≤
        25 * p ^ 2 * (n : ℝ) / μ ^ 2) ∧
    (∀ t (ht : t < n),
      creditPrefix (columnAllowance D A w μ p v y) (t + 1) =
        creditPrefix (columnAllowance D A w μ p v y) t +
          columnAllowance D A w μ p v y (⟨t, ht⟩ : Fin n)) ∧
    (∀ t, v.val ≤ t →
      creditPrefix (columnAllowance D A w μ p v y) (t + 1) =
        creditPrefix (columnAllowance D A w μ p v y) t) := by
  let allowance : Fin n → ℝ := columnAllowance D A w μ p v y
  have hβ : 0 ≤ 4 / (μ * p * (n : ℝ)) := by positivity
  have hnonneg : ∀ u, 0 ≤ allowance u := by
    intro u
    by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
    · simp only [allowance, columnAllowance, if_pos hactive]
      apply mul_nonneg hβ
      apply Finset.sum_nonneg
      intro k hk
      by_cases hA : y ∈ A k
      · simpa only [if_pos hA] using mul_nonneg (hw v k) (hw u k)
      · simp only [if_neg hA, le_refl]
    · simp only [allowance, columnAllowance, if_neg hactive, le_refl]
  have htotal : (∑ u, allowance u) ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2 :=
    FleetH2Credits.column_credit_total_le D A w μ p (n : ℝ)
      hμ hp hn hμOne hpQuarter hw hincoming hdegree v y
  refine ⟨hnonneg, credit_prefix_zero allowance, ?_, ?_, ?_⟩
  · intro t
    have hprefix := credit_prefix_bounds allowance hnonneg t
    exact ⟨hprefix.1, hprefix.2.trans htotal⟩
  · intro t ht
    exact credit_prefix_step allowance t ht
  · intro t hvt
    change creditPrefix allowance (t + 1) = creditPrefix allowance t
    unfold creditPrefix
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hactive : u < v ∧ y ∈ D v ∧ y ∈ D u
    · have huv' : u.val < v.val := hactive.1
      have hut : u.val < t := lt_of_lt_of_le huv' hvt
      have hutNext : u.val < t + 1 := by omega
      simp only [if_pos hut, if_pos hutNext]
    · simp only [allowance, columnAllowance, if_neg hactive, ite_self]

end FleetCreditPrefixes

end


open scoped BigOperators Classical

namespace FleetH2TestBudgetGuard

theorem test_card_le_guard (n : ℕ) : Fintype.card (((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) ≤ 2 * n ^ 2 := by
  exact _root_.FleetH2TestBudget.test_card_le n

theorem loads_below_deletion_budget_guard (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hp : 0 < p)
    (hpq : p < μ ^ 4 / 65536)
    (load credit : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)) → ℝ)
    (hcredit : ∀ i, credit i ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2)
    (hpotential :
      (∑ i : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)),
        Real.exp ((load i - 2 * credit i) /
          ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)))) ≤
        (Fintype.card (((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) : ℝ)) :
    ∀ i, load i < μ ^ 2 * (p * (n : ℝ) / 2) / 128 := by
  exact _root_.FleetH2TestBudget.loads_below_deletion_budget n μ p hn hμ hp hpq load credit hcredit hpotential

theorem row_column_losses_below_budget_guard (n : ℕ) (μ p : ℝ)
    (hn : 2 ≤ n) (hμ : 0 < μ) (hp : 0 < p)
    (hpq : p < μ ^ 4 / 65536)
    (D : Fin n → Finset (Fin n)) (A : Set.Icc 2 n → Finset (Fin n))
    (w : Fin n → Set.Icc 2 n → ℕ)
    (used : Fin n → Set.Icc 2 n → Finset (Fin n))
    (credit : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)) → ℝ)
    (hcredit : ∀ i, credit i ≤ 25 * p ^ 2 * (n : ℝ) / μ ^ 2)
    (hpotential :
      (∑ i : ((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n)),
        Real.exp (((match i with
          | Sum.inl (u, k) => ((D u ∩ A k ∩ used u k).card : ℝ)
          | Sum.inr (u, y) => if y ∈ D u then
              ∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0
            else 0) - 2 * credit i) /
          ((μ ^ 2 * p / 4096) * (n : ℝ) / Real.log (n : ℝ)))) ≤
        (Fintype.card (((Fin n × Set.Icc 2 n) ⊕ (Fin n × Fin n))) : ℝ)) :
    ∀ u,
      (∀ k, ((D u ∩ A k ∩ used u k).card : ℝ) <
        μ ^ 2 * (p * (n : ℝ) / 2) / 128) ∧
      (∀ y ∈ D u,
        (∑ k : Set.Icc 2 n, if y ∈ A k ∧ y ∈ used u k then (w u k : ℝ) else 0) <
          μ ^ 2 * (p * (n : ℝ) / 2) / 128) := by
  exact _root_.FleetH2TestBudget.row_column_losses_below_budget n μ p hn hμ hp hpq D A w used credit hcredit hpotential

end FleetH2TestBudgetGuard


/-! Literal guards for exact finite H2 credit-prefix accounting. -/

noncomputable section
open scoped BigOperators Classical

namespace FleetCreditPrefixesGuard

theorem credit_prefix_zero_guard {n : ℕ} (allowance : Fin n → ℝ) :
    (∑ u : Fin n, if u.val < (0) then (allowance) u else 0) = 0 := by
  simpa only [FleetCreditPrefixes.creditPrefix, FleetCreditPrefixes.rowAllowance,
    FleetCreditPrefixes.columnAllowance] using
    (_root_.FleetCreditPrefixes.credit_prefix_zero
      allowance)


theorem credit_prefix_step_guard {n : ℕ} (allowance : Fin n → ℝ)
    (t : ℕ) (ht : t < n) :
    (∑ u : Fin n, if u.val < ((t + 1)) then (allowance) u else 0) =
      (∑ u : Fin n, if u.val < (t) then (allowance) u else 0) + allowance (⟨t, ht⟩ : Fin n) := by
  simpa only [FleetCreditPrefixes.creditPrefix, FleetCreditPrefixes.rowAllowance,
    FleetCreditPrefixes.columnAllowance] using
    (_root_.FleetCreditPrefixes.credit_prefix_step
      allowance t ht)


theorem credit_prefix_bounds_guard {n : ℕ} (allowance : Fin n → ℝ)
    (hnonneg : ∀ u, 0 ≤ allowance u) (t : ℕ) :
    0 ≤ (∑ u : Fin n, if u.val < (t) then (allowance) u else 0) ∧
      (∑ u : Fin n, if u.val < (t) then (allowance) u else 0) ≤ ∑ u, allowance u := by
  simpa only [FleetCreditPrefixes.creditPrefix, FleetCreditPrefixes.rowAllowance,
    FleetCreditPrefixes.columnAllowance] using
    (_root_.FleetCreditPrefixes.credit_prefix_bounds
      allowance hnonneg t)


theorem row_credit_prefix_bundle_guard {K Y : Type*} {n : ℕ}
    (D : Fin n → Finset Y) (w : Fin n → K → ℝ) (μ p : ℝ)
    (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hw : ∀ u k, 0 ≤ w u k)
    (hoverlap : ∀ u v, u ≠ v →
      ((D u ∩ D v).card : ℝ) ≤ 2 * p ^ 2 * (n : ℝ))
    (hmass : ∀ k, (∑ u, w u k) ≤ p * (n : ℝ) / μ)
    (v : Fin n) (k : K) :
    (∀ u, 0 ≤ (fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0) u) ∧
    (∑ u : Fin n, if u.val < (0) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) = 0 ∧
    (∀ t, 0 ≤ (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) ∧
      (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) ≤
        8 * p ^ 2 * (n : ℝ) / μ ^ 2) ∧
    (∀ t (ht : t < n),
      (∑ u : Fin n, if u.val < ((t + 1)) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) =
        (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) +
          (fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0) (⟨t, ht⟩ : Fin n)) ∧
    (∀ t, v.val ≤ t →
      (∑ u : Fin n, if u.val < ((t + 1)) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0) =
        (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v then
      (4 / (μ * p * (n : ℝ))) * w u k * ((D u ∩ D v).card : ℝ) else 0))) u else 0)) := by
  simpa only [FleetCreditPrefixes.creditPrefix, FleetCreditPrefixes.rowAllowance,
    FleetCreditPrefixes.columnAllowance] using
    (_root_.FleetCreditPrefixes.row_credit_prefix_bundle
      D w μ p hμ hp hn hw hoverlap hmass v k)


theorem column_credit_prefix_bundle_guard {K Y : Type*} [Fintype K] {n : ℕ}
    (D : Fin n → Finset Y) (A : K → Finset Y) (w : Fin n → K → ℝ)
    (μ p : ℝ) (hμ : 0 < μ) (hp : 0 < p) (hn : 0 < (n : ℝ))
    (hμOne : μ ≤ 1) (hpQuarter : p ≤ 1 / 4)
    (hw : ∀ u k, 0 ≤ w u k)
    (hincoming : ∀ k, ∀ y ∈ A k,
      (∑ u, if y ∈ D u then w u k else 0) ≤ 10 * p ^ 2 * (n : ℝ) / μ)
    (hdegree : ∀ v, ∀ y ∈ D v,
      (∑ k, if y ∈ A k then w v k else 0) ≤
        (1 + p) * μ * (p * (n : ℝ) / 2))
    (v : Fin n) (y : Y) :
    (∀ u, 0 ≤ (fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0) u) ∧
    (∑ u : Fin n, if u.val < (0) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) = 0 ∧
    (∀ t, 0 ≤ (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) ∧
      (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) ≤
        25 * p ^ 2 * (n : ℝ) / μ ^ 2) ∧
    (∀ t (ht : t < n),
      (∑ u : Fin n, if u.val < ((t + 1)) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) =
        (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) +
          (fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0) (⟨t, ht⟩ : Fin n)) ∧
    (∀ t, v.val ≤ t →
      (∑ u : Fin n, if u.val < ((t + 1)) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0) =
        (∑ u : Fin n, if u.val < (t) then (((fun u : Fin n => if u < v ∧ y ∈ D v ∧ y ∈ D u then
      (4 / (μ * p * (n : ℝ))) *
        (∑ k : K, if y ∈ A k then w v k * w u k else 0) else 0))) u else 0)) := by
  simpa only [FleetCreditPrefixes.creditPrefix, FleetCreditPrefixes.rowAllowance,
    FleetCreditPrefixes.columnAllowance] using
    (_root_.FleetCreditPrefixes.column_credit_prefix_bundle
      D A w μ p hμ hp hn hμOne hpQuarter hw hincoming hdegree v y)

end FleetCreditPrefixesGuard

end


#print axioms _root_.FleetH2TestBudget.test_card_le
#print axioms _root_.FleetH2TestBudgetGuard.test_card_le_guard
#print axioms _root_.FleetH2TestBudget.loads_below_deletion_budget
#print axioms _root_.FleetH2TestBudgetGuard.loads_below_deletion_budget_guard
#print axioms _root_.FleetH2TestBudget.row_column_losses_below_budget
#print axioms _root_.FleetH2TestBudgetGuard.row_column_losses_below_budget_guard
#print axioms _root_.FleetCreditPrefixes.credit_prefix_zero
#print axioms _root_.FleetCreditPrefixesGuard.credit_prefix_zero_guard
#print axioms _root_.FleetCreditPrefixes.credit_prefix_step
#print axioms _root_.FleetCreditPrefixesGuard.credit_prefix_step_guard
#print axioms _root_.FleetCreditPrefixes.credit_prefix_bounds
#print axioms _root_.FleetCreditPrefixesGuard.credit_prefix_bounds_guard
#print axioms _root_.FleetCreditPrefixes.row_credit_prefix_bundle
#print axioms _root_.FleetCreditPrefixesGuard.row_credit_prefix_bundle_guard
#print axioms _root_.FleetCreditPrefixes.column_credit_prefix_bundle
#print axioms _root_.FleetCreditPrefixesGuard.column_credit_prefix_bundle_guard
