

/-!
# A uniform payable prime-power residue

New complementary helper extension. The preceding BoundaryCarry source is
reused without alteration. These declarations have not yet been compiled.
They do not duplicate the owner's progression-obstruction declarations and
do not construct a simultaneous all-prime Erdős 396 witness.

The key input beyond the checked boundary identity is the Catalan divisibility
`Nat.succ_dvd_centralBinom`: a multiple of p^e in q+1 supplies the required
valuation in centralBinom q, which then transfers across the low block.
-/

namespace Research.Erdos396.UniformPayableResidue

/-- A divisible quotient successor pays the prime-power exponent in every
lower block. The exponent may be zero in this transfer lemma. -/
theorem quotient_successor_payment {p e q j : ℕ} (hp : p.Prime)
    (hj : j < p^e) (hquot : p^e ∣ q+1) :
    e ≤ (p^e*q+j).centralBinom.factorization p := by
  have hqdiv : p^e ∣ q.centralBinom :=
    hquot.trans (Nat.succ_dvd_centralBinom q)
  have hqval : e ≤ q.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero q)).mp hqdiv
  have hblock :=
    Research.Erdos396.BoundaryCarry.centralBinom_block_valuation
      (p := p) (e := e) (q := q) (j := j) hp hj
  omega

/-- The natural-divisibility form of n congruent to j-p^e modulo p^(2e).
It fixes the exact valuation at offset j and guarantees its payment.
In particular the prime p=2 is allowed. -/
theorem uniform_payable_residue {p n e j : ℕ} (hp : p.Prime)
    (he : 0 < e) (hj : j < p) (hjn : j < n)
    (hres : p^(2*e) ∣ (n-j)+p^e) :
    (n-j).factorization p = e ∧ e ≤ n.centralBinom.factorization p := by
  have hP : 0 < p^e := pow_pos hp.pos e
  have hpP : p ∣ p^e := by
    simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ e by omega))
  have hp_leP : p ≤ p^e := Nat.le_of_dvd hP hpP
  have hjP : j < p^e := lt_of_lt_of_le hj hp_leP
  have hres' : (p^e)*(p^e) ∣ (n-j)+p^e := by
    simpa only [two_mul, pow_add] using hres
  have hbase : p^e ∣ (n-j)+p^e :=
    (dvd_mul_right (p^e) (p^e)).trans hres'
  have hdiv : p^e ∣ n-j := by
    have h := Nat.dvd_sub hbase (dvd_refl (p^e))
    simpa only [Nat.add_sub_cancel] using h
  obtain ⟨q, hq⟩ := hdiv
  have hsplit : n = p^e*q+j := by omega
  obtain ⟨t, ht⟩ := hres'
  have hmul : p^e*(q+1) = p^e*(p^e*t) := by
    calc
      p^e*(q+1) = p^e*q+p^e := by ring
      _ = (n-j)+p^e := by rw [hq]
      _ = (p^e)*(p^e)*t := ht
      _ = p^e*(p^e*t) := by ring
  have hqt : q+1 = p^e*t := Nat.eq_of_mul_eq_mul_left hP hmul
  have hquot : p^e ∣ q+1 := ⟨t, hqt⟩
  have hpqone : p ∣ q+1 := hpP.trans hquot
  have hpq : ¬ p ∣ q := by
    intro hd
    have h1 : p ∣ 1 := by simpa using Nat.dvd_sub hpqone hd
    have hle := Nat.le_of_dvd (show 0 < 1 by decide) h1
    have := hp.two_le
    omega
  have hqne : q ≠ 0 := by
    intro hz
    apply hpq
    simp [hz]
  have hpowval : (p^e).factorization p = e := by
    simp [Nat.factorization_pow, hp.factorization]
  have hqval : q.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hpq
  have htermval : (n-j).factorization p = e := by
    rw [hq, Nat.factorization_mul (ne_of_gt hP) hqne,
      Finsupp.add_apply, hpowval, hqval, Nat.add_zero]
  refine ⟨htermval, ?_⟩
  rw [hsplit]
  exact quotient_successor_payment hp hjP hquot

/-- In a positive window shorter than p, the specified offset is the unique
p-divisible factor. Hence the complete p-adic window cost is exactly e and
is paid by the central binomial coefficient. -/
theorem uniform_payable_window {p n L e j : ℕ} (hp : p.Prime)
    (he : 0 < e) (hjL : j < L) (hLp : L < p) (hLn : L ≤ n)
    (hres : p^(2*e) ∣ (n-j)+p^e) :
    (n.descFactorial L).factorization p = e ∧
      (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p := by
  obtain ⟨htermval, hpay⟩ :=
    uniform_payable_residue hp he (by omega) (by omega) hres
  have hnj : n-j ≠ 0 := by omega
  have hpterm : p ∣ n-j := by
    have hpow : p^1 ∣ n-j :=
      (hp.pow_dvd_iff_le_factorization hnj).mpr (by omega)
    simpa only [pow_one] using hpow
  have honly (i : ℕ) (hi : i ∈ Finset.range L) (hne : i ≠ j) :
      (n-i).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    have hiL : i < L := Finset.mem_range.mp hi
    rcases lt_or_gt_of_ne hne with hij | hji
    · have heq : (n-i)-(n-j) = j-i := by omega
      have hd : p ∣ j-i := by
        simpa only [heq] using Nat.dvd_sub hdiv hpterm
      have hle := Nat.le_of_dvd (show 0 < j-i by omega) hd
      omega
    · have heq : (n-j)-(n-i) = i-j := by omega
      have hd : p ∣ i-j := by
        simpa only [heq] using Nat.dvd_sub hpterm hdiv
      have hle := Nat.le_of_dvd (show 0 < i-j by omega) hd
      omega
  have hwindow : (n.descFactorial L).factorization p = e := by
    rw [Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by
        have := Finset.mem_range.mp hi
        omega),
      Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hjL)
      (fun i hi hne => honly i hi hne), htermval]
  exact ⟨hwindow, by omega⟩

/-- Explicit nonnegative representatives of the uniform residue. This is the
single-prime input for a finite CRT construction; no simultaneous all-prime
conclusion is asserted. -/
theorem uniform_payable_progression {p e j : ℕ} (hp : p.Prime)
    (he : 0 < e) (hj : j < p) (t : ℕ) :
    let n := p^(2*e)*t+p^e*(p^e-1)+j
    (n-j).factorization p = e ∧ e ≤ n.centralBinom.factorization p := by
  let P := p^e
  have hP : 0 < P := pow_pos hp.pos e
  have hpP : p ∣ P := by
    simpa only [P, pow_one] using (pow_dvd_pow p (show 1 ≤ e by omega))
  have hP2 : 2 ≤ P := le_trans hp.two_le (Nat.le_of_dvd hP hpP)
  have hpred : P-1+1 = P := Nat.sub_add_cancel (by omega)
  have hprod : 0 < P*(P-1) := Nat.mul_pos hP (by omega)
  have hsquare : p^(2*e) = P*P := by simp only [P, two_mul, pow_add]
  have hres : p^(2*e) ∣
      (p^(2*e)*t+p^e*(p^e-1)+j-j)+p^e := by
    refine ⟨t+1, ?_⟩
    change (p^(2*e)*t+P*(P-1)+j-j)+P = p^(2*e)*(t+1)
    simp only [Nat.add_sub_cancel, hsquare]
    calc
      P*P*t+P*(P-1)+P = P*P*t+P*((P-1)+1) := by ring
      _ = P*P*(t+1) := by rw [hpred]; ring
  have hjn : j < p^(2*e)*t+p^e*(p^e-1)+j := by
    change j < p^(2*e)*t+P*(P-1)+j
    omega
  exact uniform_payable_residue hp he hj hjn hres

end Research.Erdos396.UniformPayableResidue
