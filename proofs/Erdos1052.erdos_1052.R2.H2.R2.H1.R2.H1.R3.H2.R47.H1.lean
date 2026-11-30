import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47

/-!
Replay a balanced finite support by removing its largest prime at each step.
The coprime-product pattern follows the existing R47.H2 proof by @quenzburn.
The odd-prime successor argument follows the related R5.H2.R2.H1.R1 reduction.
All auxiliary statements used here are proved in this file.
-/

namespace Erdos1052Replay

open Finset

def pivot (D x : ℕ) : ℕ :=
  (x.primeFactors.filter fun p => ¬ p ∣ D).sup id

def advance (D : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let p := pivot D st.1
  if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st

private lemma prime_mem_of_dvd_prod {S : Finset ℕ} {r : ℕ}
    (hr : r.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hd : r ∣ ∏ p ∈ S, p) : r ∈ S := by
  classical
  by_contra hnot
  have hcop : Nat.Coprime r (∏ p ∈ S, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply hr.coprime_iff_not_dvd.mpr
    intro hdiv
    have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr (hS p hp)).mp hdiv
    exact hnot (by simpa only [heq] using hp)
  exact (hr.coprime_iff_not_dvd.mp hcop) hd

private lemma max_not_dvd_succ_prod {S : Finset ℕ} {q : ℕ}
    (hq : q.Prime) (hq2 : 2 < q)
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (hmax : ∀ p ∈ S, p ≤ q) : ¬ q ∣ ∏ p ∈ S, (p + 1) := by
  apply hq.coprime_iff_not_dvd.mp
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  apply hq.coprime_iff_not_dvd.mpr
  intro hdiv
  have hp2 : p ≠ 2 := by have := (hS p hp).2; omega
  have htwo : 2 ∣ p + 1 :=
    even_iff_two_dvd.mp ((hS p hp).1.odd_of_ne_two hp2).add_one
  have hboth : 2 * q ∣ p + 1 :=
    Nat.Prime.dvd_mul_of_dvd_ne (by omega) Nat.prime_two hq htwo hdiv
  have hle := Nat.le_of_dvd (by positivity : 0 < p + 1) hboth
  have := hmax p hp
  omega

private lemma pivot_eq_max (D x L : ℕ) (S : Finset ℕ) (hx : 0 < x)
    (hS : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D ∧ p < L)
    (hbal : x * (∏ p ∈ S, (p + 1)) = D * ∏ p ∈ S, p)
    (hne : S.Nonempty) : pivot D x = S.max' hne ∧ S.max' hne ∣ x := by
  classical
  let q := S.max' hne
  have hqS : q ∈ S := Finset.max'_mem S hne
  have hq : q.Prime := (hS q hqS).1
  have hq2 : 2 < q := (hS q hqS).2.1
  have hqD : ¬ q ∣ D := (hS q hqS).2.2.1
  have hmax : ∀ p ∈ S, p ≤ q := fun p hp => Finset.le_max' S p hp
  have hqprod : q ∣ ∏ p ∈ S, p := by
    refine ⟨∏ p ∈ S.erase q, p, ?_⟩
    exact (Finset.mul_prod_erase S (fun p : ℕ => p) hqS).symm
  have hqbal : q ∣ x * (∏ p ∈ S, (p + 1)) := by
    rw [hbal]
    exact hq.dvd_mul.mpr (Or.inr hqprod)
  have hqnot : ¬ q ∣ ∏ p ∈ S, (p + 1) :=
    max_not_dvd_succ_prod hq hq2 (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩)
      hmax
  have hqx : q ∣ x := (hq.dvd_mul.mp hqbal).resolve_right hqnot
  have hqfilter : q ∈ x.primeFactors.filter (fun p => ¬ p ∣ D) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqx, hx.ne'⟩, hqD⟩
  refine ⟨le_antisymm ?_ ?_, hqx⟩
  · apply Finset.sup_le
    intro r hr
    obtain ⟨hrx, hrD⟩ := Finset.mem_filter.mp hr
    have hrprime : r.Prime := Nat.prime_of_mem_primeFactors hrx
    have hrdiv : r ∣ x := Nat.dvd_of_mem_primeFactors hrx
    have hrbal : r ∣ D * ∏ p ∈ S, p := by
      rw [← hbal]
      exact hrprime.dvd_mul.mpr (Or.inl hrdiv)
    have hrprod : r ∣ ∏ p ∈ S, p := (hrprime.dvd_mul.mp hrbal).resolve_left hrD
    have hrS : r ∈ S := prime_mem_of_dvd_prod hrprime (fun p hp => (hS p hp).1) hrprod
    exact hmax r hrS
  · exact Finset.le_sup (f := fun p : ℕ => p) hqfilter

private lemma erase_balance (D x q : ℕ) (S : Finset ℕ) (hqS : q ∈ S)
    (hq0 : q ≠ 0) (hqx : q ∣ x)
    (hbal : x * (∏ p ∈ S, (p + 1)) = D * ∏ p ∈ S, p) :
    (x + x / q) * (∏ p ∈ S.erase q, (p + 1)) = D * ∏ p ∈ S.erase q, p := by
  have hxdiv : q * (x / q) = x := Nat.mul_div_cancel' hqx
  have hsplitA := Finset.mul_prod_erase S (fun p : ℕ => p + 1) hqS
  have hsplitB := Finset.mul_prod_erase S (fun p : ℕ => p) hqS
  apply mul_left_cancel₀ hq0
  calc
    q * ((x + x / q) * (∏ p ∈ S.erase q, (p + 1))) =
        (q * x + q * (x / q)) * (∏ p ∈ S.erase q, (p + 1)) := by ring
    _ = (q * x + x) * (∏ p ∈ S.erase q, (p + 1)) := by rw [hxdiv]
    _ = x * ((q + 1) * (∏ p ∈ S.erase q, (p + 1))) := by ring
    _ = x * (∏ p ∈ S, (p + 1)) := by rw [hsplitA]
    _ = D * ∏ p ∈ S, p := hbal
    _ = q * (D * ∏ p ∈ S.erase q, p) := by rw [← hsplitB] <;> ring

private lemma advance_self (D L : ℕ) : advance D (D, L) = (D, L) := by
  have hfilter : D.primeFactors.filter (fun p => ¬ p ∣ D) = ∅ := by
    apply Finset.filter_false_of_mem
    intro p hp hnot
    exact hnot (Nat.dvd_of_mem_primeFactors hp)
  simp [advance, pivot, hfilter]

def Replay (D : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x L : ℕ, 0 < x →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D ∧ p < L) →
    x * (∏ p ∈ S, (p + 1)) = D * ∏ p ∈ S, p →
    ((∀ k, S.card ≤ k → ((advance D)^[k] (x, L)).1 = D) ∧
      ∀ j < S.card, ((advance D)^[j] (x, L)).1 < D)

theorem replay (D : ℕ) (S : Finset ℕ) : Replay D S := by
  classical
  refine Finset.eraseInduction (p := Replay D) ?_ S
  intro T ih x L hx hT hbal
  rcases T.eq_empty_or_nonempty with rfl | hne
  · have hxD : x = D := by simpa only [Finset.prod_empty, mul_one] using hbal
    subst x
    constructor
    · intro k _
      exact congrArg Prod.fst (Function.iterate_fixed (advance_self D L) k)
    · intro j hj
      simp at hj
  · let q := T.max' hne
    let U := T.erase q
    let y := x + x / q
    have hqT : q ∈ T := Finset.max'_mem T hne
    have hq2 : 2 < q := (hT q hqT).2.1
    have hqL : q < L := (hT q hqT).2.2.2
    obtain ⟨hpiv, hdiv⟩ := pivot_eq_max D x L T hx hT hbal hne
    change pivot D x = q at hpiv
    change q ∣ x at hdiv
    have hstep : advance D (x, L) = (y, q) := by
      dsimp only [advance]
      rw [hpiv]
      exact if_pos ⟨hq2, hqL⟩
    have hU : ∀ p ∈ U, p.Prime ∧ 2 < p ∧ ¬ p ∣ D ∧ p < q := by
      intro p hp
      have hpT : p ∈ T := Finset.mem_of_mem_erase hp
      refine ⟨(hT p hpT).1, (hT p hpT).2.1, (hT p hpT).2.2.1, ?_⟩
      exact Finset.lt_max'_of_mem_erase_max' T hne hp
    have hUbal : y * (∏ p ∈ U, (p + 1)) = D * ∏ p ∈ U, p :=
      erase_balance D x q T hqT (by omega) hdiv hbal
    have hquot : 0 < x / q := by
      by_contra h
      have hz : x / q = 0 := Nat.eq_zero_of_not_pos h
      have hcancel := Nat.mul_div_cancel' hdiv
      rw [hz, mul_zero] at hcancel
      omega
    have hxy : x < y := by dsimp [y]; omega
    have hy : 0 < y := lt_trans hx hxy
    obtain ⟨hend, hbefore⟩ := ih q hqT y q hy hU hUbal
    have hcard : U.card + 1 = T.card := Finset.card_erase_add_one hqT
    have hyD : y ≤ D := by
      by_cases hc : U.card = 0
      · have hz : y = D := by
          simpa only [Function.iterate_zero_apply] using hend 0 hc.le
        exact hz.le
      · have hz : y < D := by
          simpa only [Function.iterate_zero_apply] using hbefore 0 (Nat.pos_of_ne_zero hc)
        exact hz.le
    have hxD : x < D := hxy.trans_le hyD
    constructor
    · intro k hk
      cases k with
      | zero => omega
      | succ k =>
          have hkU : U.card ≤ k := by omega
          simpa only [Function.iterate_succ_apply, hstep] using hend k hkU
    · intro j hj
      cases j with
      | zero => simpa only [Function.iterate_zero_apply] using hxD
      | succ j =>
          have hjU : j < U.card := by omega
          simpa only [Function.iterate_succ_apply, hstep] using hbefore j hjU

end Erdos1052Replay

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H1 := by
  change ∀ (D x L : ℕ) (S : Finset ℕ), 0 < x →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D ∧ p < L) →
    x * (∏ p ∈ S, (p + 1)) = D * ∏ p ∈ S, p →
    ((∀ k, S.card ≤ k → ((Erdos1052Replay.advance D)^[k] (x, L)).1 = D) ∧
      ∀ j < S.card, ((Erdos1052Replay.advance D)^[j] (x, L)).1 < D)
  intro D x L S hx hS hbal
  exact Erdos1052Replay.replay D S x L hx hS hbal
