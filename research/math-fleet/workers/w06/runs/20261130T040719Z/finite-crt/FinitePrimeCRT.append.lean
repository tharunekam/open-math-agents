

/-!
# Finite CRT integration for prescribed prime payments

Uncompiled follow-on to UniformPayableResidue. The construction quantifies only
over explicitly prescribed finite sets. No endpoint paying every prime is
assumed or claimed. Generic CRT APIs below were checked against existing Lean
examples in the same tharunekam/open-math-agents repository.
-/

namespace Research.Erdos396.FinitePrimeCRT

open scoped BigOperators

/-- Construct and normalize one residue for a finite set of prime-power
conditions together with an independent alignment modulus. -/
theorem prime_power_residue_class (S : Finset ℕ) (d r : ℕ → ℕ)
    (M a : ℕ) (hM : 0 < M)
    (hprime : ∀ p ∈ S, p.Prime)
    (hcop : ∀ p ∈ S, M.Coprime p) :
    ∃ A : ℕ, A < M * (∏ p ∈ S, p^(d p)) ∧
      A ≡ a [MOD M] ∧ ∀ p ∈ S, A ≡ r p [MOD p^(d p)] := by
  classical
  have hnonzero : ∀ p ∈ S, p^(d p) ≠ 0 :=
    fun p hp => pow_ne_zero _ (hprime p hp).ne_zero
  have hpair : Set.Pairwise (↑S : Set ℕ)
      (Function.onFun Nat.Coprime (fun p => p^(d p))) := by
    intro p hp q hq hpq
    change p ∈ S at hp
    change q ∈ S at hq
    have hbase : p.Coprime q :=
      (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
    exact (hbase.pow_left (d p)).pow_right (d q)
  let z := Nat.chineseRemainderOfFinset r (fun p => p^(d p)) S hnonzero hpair
  let Q := ∏ p ∈ S, p^(d p)
  have hQ : 0 < Q := Finset.prod_pos (fun p hp => pow_pos (hprime p hp).pos _)
  have hcopQ : M.Coprime Q := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact (hcop p hp).pow_right (d p)
  obtain ⟨b, hbM, hbQ⟩ := Nat.chineseRemainder hcopQ a z.val
  have hT : 0 < M*Q := Nat.mul_pos hM hQ
  have hcanon : b % (M*Q) ≡ b [MOD M*Q] := by
    change (b % (M*Q)) % (M*Q) = b % (M*Q)
    simp
  refine ⟨b % (M*Q), Nat.mod_lt _ hT, ?_, ?_⟩
  · exact (hcanon.of_dvd (dvd_mul_right M Q)).trans hbM
  · intro p hp
    have hpQ : p^(d p) ∣ Q := Finset.dvd_prod_of_mem _ hp
    have hpT : p^(d p) ∣ M*Q := hpQ.trans (dvd_mul_left Q M)
    exact (hcanon.of_dvd hpT).trans ((hbQ.of_dvd hpQ).trans (z.property p hp))

/-- Transport a canonical paid residue to the natural-divisibility interface
of UniformPayableResidue, then pay the complete positive window. -/
theorem window_payment_of_modEq {p n L e j : ℕ} (hp : p.Prime)
    (he : 0 < e) (hjL : j < L) (hLp : L < p) (hLn : L ≤ n)
    (hmod : n ≡ p^e*(p^e-1)+j [MOD p^(2*e)]) :
    (n.descFactorial L).factorization p = e ∧
      (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p := by
  have hP : 0 < p^e := pow_pos hp.pos e
  have hpP : p ∣ p^e := by
    simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ e by omega))
  have hp_leP : p ≤ p^e := Nat.le_of_dvd hP hpP
  have hjP : j ≤ p^e := by omega
  have hpred : p^e-1+1 = p^e := Nat.sub_add_cancel (by omega)
  have hjcancel : j+(p^e-j) = p^e := by omega
  have hcanonical : p^e*(p^e-1)+j+(p^e-j) = p^(2*e) := by
    calc
      p^e*(p^e-1)+j+(p^e-j) = p^e*(p^e-1)+(j+(p^e-j)) := by ring
      _ = p^e*(p^e-1)+p^e := by rw [hjcancel]
      _ = p^e*((p^e-1)+1) := by ring
      _ = (p^e)*(p^e) := by rw [hpred]
      _ = p^(2*e) := by simp only [two_mul, pow_add]
  have hplus := hmod.add_right (p^e-j)
  rw [hcanonical] at hplus
  have hdiv : p^(2*e) ∣ n+(p^e-j) :=
    (hplus.dvd_iff (dvd_refl (p^(2*e)))).mpr (dvd_refl (p^(2*e)))
  have hsub : n+(p^e-j) = (n-j)+p^e := by omega
  have hres : p^(2*e) ∣ (n-j)+p^e := by simpa only [hsub] using hdiv
  exact Research.Erdos396.UniformPayableResidue.uniform_payable_window
    hp he hjL hLp hLn hres

/-- The residue -1 modulo a prime larger than the window avoids every factor. -/
theorem window_avoidance_of_modEq {p n L : ℕ} (hp : p.Prime)
    (hLp : L < p) (hLn : L ≤ n) (hmod : n ≡ p-1 [MOD p]) :
    (n.descFactorial L).factorization p = 0 := by
  have hpred : p-1+1 = p := Nat.sub_add_cancel (by have := hp.pos; omega)
  have hplus := hmod.add_right 1
  rw [hpred] at hplus
  have hdiv : p ∣ n+1 := (hplus.dvd_iff (dvd_refl p)).mpr (dvd_refl p)
  have hzero (i : ℕ) (hi : i ∈ Finset.range L) : (n-i).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hiL : i < L := Finset.mem_range.mp hi
    have hsub : (n+1)-(n-i) = i+1 := by omega
    have hdi : p ∣ i+1 := by simpa only [hsub] using Nat.dvd_sub hdiv hd
    have hle := Nat.le_of_dvd (show 0 < i+1 by omega) hdi
    omega
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun i hi => by
      have := Finset.mem_range.mp hi
      omega),
    Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero (fun i hi => hzero i hi)

/-- Explicit combined period for paid and avoided finite prime sets. -/
def paymentPeriod (M : ℕ) (paid avoided : Finset ℕ) (e : ℕ → ℕ) : ℕ :=
  M * (∏ p ∈ paid, p^(2*e p)) * (∏ p ∈ avoided, p)

/-- One residue class simultaneously fixes every prescribed paid exponent,
pays the entire corresponding window cost, and avoids the other prescribed
primes. The conclusion is uniform over every sufficiently large class member. -/
theorem finite_prime_payment_class (paid avoided : Finset ℕ)
    (e j : ℕ → ℕ) (M a L : ℕ) (hM : 0 < M) (hL : 0 < L)
    (hdisjoint : Disjoint paid avoided)
    (hprime : ∀ p ∈ paid ∪ avoided, p.Prime)
    (hlarge : ∀ p ∈ paid ∪ avoided, L < p)
    (hcop : ∀ p ∈ paid ∪ avoided, M.Coprime p)
    (he : ∀ p ∈ paid, 0 < e p)
    (hj : ∀ p ∈ paid, j p < L) :
    ∃ A : ℕ, A < paymentPeriod M paid avoided e ∧
      ∀ t : ℕ, L ≤ A + paymentPeriod M paid avoided e*t →
        (A + paymentPeriod M paid avoided e*t) ≡ a [MOD M] ∧
        (∀ p ∈ paid,
          ((A + paymentPeriod M paid avoided e*t).descFactorial L).factorization p = e p ∧
          ((A + paymentPeriod M paid avoided e*t).descFactorial L).factorization p ≤
            (A + paymentPeriod M paid avoided e*t).centralBinom.factorization p) ∧
        (∀ p ∈ avoided,
          ((A + paymentPeriod M paid avoided e*t).descFactorial L).factorization p = 0) := by
  classical
  let d : ℕ → ℕ := fun p => if p ∈ paid then 2*e p else 1
  let r : ℕ → ℕ := fun p => if p ∈ paid then p^(e p)*(p^(e p)-1)+j p else p-1
  let Q := ∏ p ∈ paid ∪ avoided, p^(d p)
  have hprod : Q = (∏ p ∈ paid, p^(2*e p)) * (∏ p ∈ avoided, p) := by
    dsimp only [Q]
    rw [Finset.prod_union hdisjoint]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      simp only [d, if_pos hp]
    · apply Finset.prod_congr rfl
      intro p hp
      have hnot : p ∉ paid := by
        intro hpaid
        exact Finset.disjoint_left.mp hdisjoint hpaid hp
      simp only [d, if_neg hnot, pow_one]
  have hperiod : M*Q = paymentPeriod M paid avoided e := by
    rw [hprod]
    simp only [paymentPeriod, Nat.mul_assoc]
  obtain ⟨A, hAlt, hAM, hAr⟩ :=
    prime_power_residue_class (paid ∪ avoided) d r M a hM hprime hcop
  have hAlt' : A < paymentPeriod M paid avoided e := by
    change A < M*Q at hAlt
    simpa only [hperiod] using hAlt
  refine ⟨A, hAlt', ?_⟩
  intro t hLn
  have hshift : (A + paymentPeriod M paid avoided e*t) ≡ A
      [MOD paymentPeriod M paid avoided e] := by
    change (A + paymentPeriod M paid avoided e*t) % paymentPeriod M paid avoided e =
      A % paymentPeriod M paid avoided e
    simp [Nat.add_mod, Nat.mul_mod]
  have hMperiod : M ∣ paymentPeriod M paid avoided e := by
    rw [← hperiod]
    exact dvd_mul_right M Q
  have hall (p : ℕ) (hp : p ∈ paid ∪ avoided) :
      (A + paymentPeriod M paid avoided e*t) ≡ r p [MOD p^(d p)] := by
    have hpQ : p^(d p) ∣ Q := Finset.dvd_prod_of_mem _ hp
    have hpperiod : p^(d p) ∣ paymentPeriod M paid avoided e := by
      rw [← hperiod]
      exact hpQ.trans (dvd_mul_left Q M)
    exact (hshift.of_dvd hpperiod).trans (hAr p hp)
  refine ⟨(hshift.of_dvd hMperiod).trans hAM, ?_, ?_⟩
  · intro p hp
    have hpS : p ∈ paid ∪ avoided := Finset.mem_union_left avoided hp
    have hmod : (A + paymentPeriod M paid avoided e*t) ≡
        p^(e p)*(p^(e p)-1)+j p [MOD p^(2*e p)] := by
      simpa only [d, r, if_pos hp] using hall p hpS
    exact window_payment_of_modEq (hprime p hpS) (he p hp)
      (hj p hp) (hlarge p hpS) hLn hmod
  · intro p hp
    have hpS : p ∈ paid ∪ avoided := Finset.mem_union_right paid hp
    have hnot : p ∉ paid := by
      intro hpaid
      exact Finset.disjoint_left.mp hdisjoint hpaid hp
    have hmod : (A + paymentPeriod M paid avoided e*t) ≡ p-1 [MOD p] := by
      simpa only [d, r, if_neg hnot, pow_one] using hall p hpS
    exact window_avoidance_of_modEq (hprime p hpS) (hlarge p hpS) hLn hmod

/-- The finite payment prescription has arbitrarily large natural endpoints.
This quantifies over the prescribed finite sets only. -/
theorem finite_prime_payments_above (paid avoided : Finset ℕ)
    (e j : ℕ → ℕ) (M a L B : ℕ) (hM : 0 < M) (hL : 0 < L)
    (hdisjoint : Disjoint paid avoided)
    (hprime : ∀ p ∈ paid ∪ avoided, p.Prime)
    (hlarge : ∀ p ∈ paid ∪ avoided, L < p)
    (hcop : ∀ p ∈ paid ∪ avoided, M.Coprime p)
    (he : ∀ p ∈ paid, 0 < e p)
    (hj : ∀ p ∈ paid, j p < L) :
    ∃ n : ℕ, B < n ∧ L ≤ n ∧ n ≡ a [MOD M] ∧
      (∀ p ∈ paid, (n.descFactorial L).factorization p = e p ∧
        (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p) ∧
      (∀ p ∈ avoided, (n.descFactorial L).factorization p = 0) := by
  obtain ⟨A, hAlt, hclass⟩ :=
    finite_prime_payment_class paid avoided e j M a L hM hL hdisjoint
      hprime hlarge hcop he hj
  have hT : 1 ≤ paymentPeriod M paid avoided e := by omega
  have hsize := Nat.mul_le_mul_right (B+L+1) hT
  simp only [one_mul] at hsize
  let n := A + paymentPeriod M paid avoided e*(B+L+1)
  have hBn : B < n := by dsimp only [n]; omega
  have hLn : L ≤ n := by dsimp only [n]; omega
  exact ⟨n, hBn, hLn, hclass (B+L+1) hLn⟩

end Research.Erdos396.FinitePrimeCRT
