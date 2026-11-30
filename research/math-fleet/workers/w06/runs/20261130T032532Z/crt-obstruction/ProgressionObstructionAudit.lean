import Mathlib

/-!
Research helper for Erdős 396: a prime-power obstruction to divisibility of
the central binomial coefficient by a descending factorial.

The proof uses Mathlib's Kummer carry-count theorem `Nat.factorization_choose'`.
Carry positions at or below `e` vanish when `n = p^e*q+j` and `2*j < p`.
The bound `2*n < p^(2*e)` excludes positions at or above `2*e`, leaving at most
`e-1` carries. A divisor `p^e` of one descending-factorial factor therefore
obstructs divisibility into the central binomial coefficient.

This file proves the two stated helper theorems, not the full Erdős 396 target.
The mathematical statements are unchanged from the recovered research draft.
-/
open Finset
namespace Research.Erdos396

theorem valuation_lt_of_offset {p n e q j : ℕ} (hp : p.Prime)
    (hnpos : 0 < n) (he : 0 < e) (hn : n = p^e*q+j)
    (hj : 2*j < p) (hbig : 2*n < p^(2*e)) :
    n.centralBinom.factorization p < e := by
  classical
  have hb : Nat.log p (n+n) < 2*e :=
    Nat.log_lt_of_lt_pow (by omega) (by simpa [two_mul] using hbig)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp hb]
  have hsub : (Finset.Ico 1 (2*e)).filter
      (fun i => p^i ≤ n % p^i + n % p^i) ⊆ Finset.Ico (e+1) (2*e) := by
    intro i hi
    obtain ⟨hi, hcarry⟩ := Finset.mem_filter.mp hi
    obtain ⟨hipos, hiupper⟩ := Finset.mem_Ico.mp hi
    apply Finset.mem_Ico.mpr
    refine ⟨?_, hiupper⟩
    by_contra! hsmall
    have hie : i ≤ e := by omega
    have hpp : p ≤ p^i := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hipos
    have hjlt : j < p^i := by omega
    have hdiv : p^i ∣ p^e*q := (pow_dvd_pow p hie).mul_right q
    have hz : (p^e*q) % p^i = 0 := Nat.mod_eq_zero_of_dvd hdiv
    have hmod : n % p^i = j := by
      rw [hn, Nat.add_mod]
      simp [hz, Nat.mod_eq_of_lt hjlt]
    rw [hmod] at hcarry
    omega
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  omega

theorem no_dvd_of_prime_power_offset {p n e k j : ℕ} (hp : p.Prime)
    (hn : k < n) (he : 0 < e) (hj : j ≤ k) (hpk : 2*k < p)
    (hpow : p^e ∣ n-j) (hbig : 2*n < p^(2*e)) :
    ¬ n.descFactorial (k+1) ∣ n.centralBinom := by
  intro hd
  have hterm : n-j ∣ n.descFactorial (k+1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  have hpd : p^e ∣ n.centralBinom := hpow.trans (hterm.trans hd)
  have hval := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp hpd
  obtain ⟨q,hq⟩ := hpow
  have hsplit : n = p^e*q+j := by omega
  have hlt := valuation_lt_of_offset hp (by omega) he hsplit (by omega) hbig
  omega
end Research.Erdos396


/-!
Uncompiled extension of the previously checked PrimePowerExclusion.lean.
Append to those exact source bytes to obtain a standalone import-Mathlib file.
The new theorems have an ordinary mathematical proof, but no new Lean verdict.
-/

namespace Research.Erdos396

/-- A coprime multiplier hits every residue using a representative in [1,A]. -/
theorem bounded_positive_multiplier {A q : ℕ} (hA : 0 < A)
    (hc : q.Coprime A) (a : ℕ) :
    ∃ t : ℕ, 0 < t ∧ t ≤ A ∧ (q * t) % A = a % A := by
  letI : NeZero A := ⟨by omega⟩
  let x : ZMod A := (q : ZMod A)⁻¹ * (a : ZMod A)
  have hx : (q : ZMod A) * x = (a : ZMod A) := by
    dsimp [x]
    rw [← mul_assoc, ZMod.coe_mul_inv_eq_one q hc, one_mul]
  have hcast : ((q * x.val : ℕ) : ZMod A) = (a : ZMod A) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hx
  have hr : (q * x.val) % A = a % A := by
    simpa only [ZMod.val_natCast] using congrArg (fun z : ZMod A => z.val) hcast
  have hlt : x.val < A := ZMod.val_lt x
  by_cases hz : x.val = 0
  · refine ⟨A, hA, le_rfl, ?_⟩
    have ha : a % A = 0 := by simpa [hz] using hr.symm
    simp [ha]
  · exact ⟨x.val, Nat.pos_of_ne_zero hz, hlt.le, hr⟩

/-- Every sufficiently large prime supplies a counterexample in every residue class.
The endpoint is between q and A*q; the prime q divides its first window term
but has no carry in doubling the endpoint. -/
theorem progression_prime_obstruction {A L q : ℕ}
    (hA : 0 < A) (hL : 0 < L) (hq : q.Prime)
    (hqA : 2 * A < q) (hqL : 2 * (L - 1) < q) (a : ℕ) :
    ∃ n : ℕ, q ≤ n ∧ n ≤ A * q ∧ n % A = a % A ∧
      ¬ n.descFactorial L ∣ n.centralBinom := by
  have hcop : q.Coprime A := hq.coprime_iff_not_dvd.mpr (by
    intro hd
    have hle : q ≤ A := Nat.le_of_dvd hA hd
    omega)
  obtain ⟨t, ht, htA, hmod⟩ := bounded_positive_multiplier hA hcop a
  have hqt : q ≤ q * t := by nlinarith [hq.pos]
  have hupper : q * t ≤ A * q := by nlinarith
  have hsmall : 2 * t < q := by omega
  have hbig : 2 * (q * t) < q ^ (2 * 1) := by
    have hm := Nat.mul_lt_mul_of_pos_left hsmall hq.pos
    norm_num
    nlinarith
  have hkn : L - 1 < q * t := by omega
  have hpow : q ^ 1 ∣ q * t - 0 := by
    simpa only [pow_one, Nat.sub_zero] using (dvd_mul_right q t)
  have hbad := no_dvd_of_prime_power_offset (p := q) (n := q * t)
    (e := 1) (k := L - 1) (j := 0) hq hkn (by decide) (by omega)
    hqL hpow hbig
  have hwidth : L - 1 + 1 = L := by omega
  rw [hwidth] at hbad
  exact ⟨q * t, hqt, hupper, hmod, hbad⟩

/-- No residue class is eventually contained in the solution set for a positive width. -/
theorem progression_failure_above (A a L B : ℕ) (hA : 0 < A) (hL : 0 < L) :
    ∃ n : ℕ, B < n ∧ L ≤ n ∧ n % A = a % A ∧
      ¬ n.descFactorial L ∣ n.centralBinom := by
  obtain ⟨q, hbound, hq⟩ := Nat.exists_infinite_primes (max B (2 * max A L) + 1)
  have hqA : 2 * A < q := by omega
  have hqL : 2 * (L - 1) < q := by omega
  obtain ⟨n, hqn, _, hmod, hbad⟩ :=
    progression_prime_obstruction hA hL hq hqA hqL a
  exact ⟨n, by omega, by omega, hmod, hbad⟩

/-- A nonempty finite congruence certificate cannot guarantee global payment.
Q may include any finite collection of payment conditions already proved
throughout the chosen residue class. -/
theorem progression_constraints_and_failure (A a L B : ℕ)
    (hA : 0 < A) (hL : 0 < L) (Q : ℕ → Prop)
    (hQ : ∀ n : ℕ, L ≤ n → n % A = a % A → Q n) :
    ∃ n : ℕ, B < n ∧ L ≤ n ∧ n % A = a % A ∧ Q n ∧
      ¬ n.descFactorial L ∣ n.centralBinom := by
  obtain ⟨n, hBn, hLn, hmod, hbad⟩ := progression_failure_above A a L B hA hL
  exact ⟨n, hBn, hLn, hmod, hQ n hLn hmod, hbad⟩

end Research.Erdos396


example : ∀ {A q : ℕ}, 0 < A → q.Coprime A → ∀ a : ℕ,
    ∃ t : ℕ, 0 < t ∧ t ≤ A ∧ (q * t) % A = a % A :=
  @_root_.Research.Erdos396.bounded_positive_multiplier

example : ∀ {A L q : ℕ}, 0 < A → 0 < L → q.Prime →
    2 * A < q → 2 * (L - 1) < q → ∀ a : ℕ,
    ∃ n : ℕ, q ≤ n ∧ n ≤ A * q ∧ n % A = a % A ∧
      ¬ n.descFactorial L ∣ n.centralBinom :=
  @_root_.Research.Erdos396.progression_prime_obstruction

example : ∀ A a L B : ℕ, 0 < A → 0 < L →
    ∃ n : ℕ, B < n ∧ L ≤ n ∧ n % A = a % A ∧
      ¬ n.descFactorial L ∣ n.centralBinom :=
  @_root_.Research.Erdos396.progression_failure_above

example : ∀ A a L B : ℕ, 0 < A → 0 < L → ∀ Q : ℕ → Prop,
    (∀ n : ℕ, L ≤ n → n % A = a % A → Q n) →
    ∃ n : ℕ, B < n ∧ L ≤ n ∧ n % A = a % A ∧ Q n ∧
      ¬ n.descFactorial L ∣ n.centralBinom :=
  @_root_.Research.Erdos396.progression_constraints_and_failure

#print axioms Research.Erdos396.bounded_positive_multiplier
#print axioms Research.Erdos396.progression_prime_obstruction
#print axioms Research.Erdos396.progression_failure_above
#print axioms Research.Erdos396.progression_constraints_and_failure
