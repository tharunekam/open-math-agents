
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
