import Mathlib

/-!
# Universal prime-power block valuation of a central binomial coefficient

Complementary finite research theorem. This file does not construct an endpoint
paying all prime divisors of a factorial window, and does not prove a catalog
parent. Existing w06 carry-helper source is neither imported nor modified.
-/

namespace Research.Erdos396.BoundaryCarry

/-- The one-digit Legendre recurrence, reused from Mathlib. -/
theorem factorial_valuation_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorial.factorization p =
      (n/p).factorial.factorization p + n/p := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp]
  rw [← padicValNat_mul_div_factorial (p:=p) n,
    padicValNat_factorial_mul]

/-- A remainder below a prime-power block contributes its own factorial
valuation independently of the higher blocks. -/
theorem factorial_block_remainder {p : ℕ} (hp : p.Prime)
    (e q j : ℕ) (hj : j < p^e) :
    (p^e*q+j).factorial.factorization p =
      (p^e*q).factorial.factorization p + j.factorial.factorization p := by
  induction e generalizing q j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    simp
  | succ e ih =>
    have hjdiv : j/p < p^e := (Nat.div_lt_iff_lt_mul hp.pos).2 (by
      simpa only [pow_succ] using hj)
    have hdiv : (p^(e+1)*q+j)/p = p^e*q+j/p := by
      rw [pow_succ', Nat.mul_assoc, Nat.mul_add_div hp.pos]
    have hdiv0 : (p^(e+1)*q)/p = p^e*q := by
      rw [pow_succ', Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [factorial_valuation_div hp (p^(e+1)*q+j),
      factorial_valuation_div hp (p^(e+1)*q), factorial_valuation_div hp j,
      hdiv, hdiv0, ih q (j/p) hjdiv]
    omega

/-- Scaling by a prime power separates the quotient valuation from a linear
block contribution. -/
theorem factorial_prime_power_mul {p : ℕ} (hp : p.Prime) (e q : ℕ) :
    (p^e*q).factorial.factorization p =
      q.factorial.factorization p + q*(p^e).factorial.factorization p := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hmul : p^(e+1)*q = p*(p^e*q) := by rw [pow_succ']; ring
    rw [hmul, Nat.factorization_factorial_mul hp, ih, pow_succ',
      Nat.factorization_factorial_mul hp]
    ring

/-- Complete factorial valuation decomposition across a prime-power boundary. -/
theorem factorial_block_valuation {p : ℕ} (hp : p.Prime)
    (e q j : ℕ) (hj : j < p^e) :
    (p^e*q+j).factorial.factorization p =
      j.factorial.factorization p + q.factorial.factorization p +
        q*(p^e).factorial.factorization p := by
  rw [factorial_block_remainder hp e q j hj, factorial_prime_power_mul hp e q]
  omega

/-! Integrated checked central-binomial and factorial increment identities. -/


theorem centralBinom_factorization_identity (p x : ℕ) :
    x.centralBinom.factorization p + 2 * x.factorial.factorization p =
      (2 * x).factorial.factorization p := by
  have hmul : x.centralBinom * x.factorial * x.factorial = (2 * x).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * x) (k := x) (by omega)
    simpa only [show 2 * x - x = x by omega] using h
  have hfac := congrArg (fun z : ℕ => z.factorization p) hmul
  rw [Nat.factorization_mul
      (mul_ne_zero (Nat.centralBinom_ne_zero x) (Nat.factorial_ne_zero x))
      (Nat.factorial_ne_zero x), Finsupp.add_apply,
    Nat.factorization_mul (Nat.centralBinom_ne_zero x) (Nat.factorial_ne_zero x),
    Finsupp.add_apply] at hfac
  omega

theorem factorial_small_carry (p q c : ℕ) (hc : c ≤ 1) :
    (2 * q + c).factorial.factorization p =
      (2 * q).factorial.factorization p + c * (2 * q + 1).factorization p := by
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hc_cases with rfl | rfl
  · simp
  · rw [Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply]
    omega


/-- The full prime-power block valuation identity, including an incoming carry.
All natural `e,q,j` are allowed subject only to `j < p^e`; in particular `e=0`,
`q=0`, and the prime `p=2` are included. -/
theorem centralBinom_block_valuation {p e q j : ℕ}
    (hp : p.Prime) (hj : j < p^e) :
    (p^e*q+j).centralBinom.factorization p =
      j.centralBinom.factorization p + q.centralBinom.factorization p +
      (2*j / p^e) * (2*q+1).factorization p := by
  let c := 2*j / p^e
  let r := 2*j % p^e
  have hP : 0 < p^e := pow_pos hp.pos e
  have hr : r < p^e := Nat.mod_lt _ hP
  have hc : c ≤ 1 := by
    have hlt : 2*j / p^e < 2 := (Nat.div_lt_iff_lt_mul hP).2 (by omega)
    dsimp [c]
    omega
  have htwoj : p^e*c+r = 2*j := Nat.div_add_mod _ _
  have htwon : 2*(p^e*q+j) = p^e*(2*q+c)+r := by nlinarith [htwoj]
  have hFc : c.factorial.factorization p = 0 :=
    Nat.factorization_factorial_eq_zero_of_lt (by have := hp.two_le; omega)
  have hFj2 := factorial_block_valuation hp e c r hr
  rw [htwoj, hFc] at hFj2
  have hFn2 := factorial_block_valuation hp e (2*q+c) r hr
  rw [← htwon, factorial_small_carry p q c hc] at hFn2
  have hFn := factorial_block_valuation hp e q j hj
  have hVn := centralBinom_factorization_identity p (p^e*q+j)
  have hVj := centralBinom_factorization_identity p j
  have hVq := centralBinom_factorization_identity p q
  change (p^e*q+j).centralBinom.factorization p =
    j.centralBinom.factorization p + q.centralBinom.factorization p +
      c*(2*q+1).factorization p
  nlinarith only [hFj2,hFn2,hFn,hVn,hVj,hVq]

end Research.Erdos396.BoundaryCarry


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




/-! Author-prepared original-statement guards for the finite CRT layer.
The period in the class guard is written explicitly to protect its definition. -/

namespace FinitePrimeCRTStatementGuard

open scoped BigOperators

theorem prime_power_residue_class_guard (S : Finset ℕ) (d r : ℕ → ℕ)
    (M a : ℕ) (hM : 0 < M)
    (hprime : ∀ p ∈ S, p.Prime)
    (hcop : ∀ p ∈ S, M.Coprime p) :
    ∃ A : ℕ, A < M * (∏ p ∈ S, p^(d p)) ∧
      A ≡ a [MOD M] ∧ ∀ p ∈ S, A ≡ r p [MOD p^(d p)] :=
  _root_.Research.Erdos396.FinitePrimeCRT.prime_power_residue_class
    S d r M a hM hprime hcop

theorem window_payment_of_modEq_guard (p n L e j : ℕ) (hp : p.Prime)
    (he : 0 < e) (hjL : j < L) (hLp : L < p) (hLn : L ≤ n)
    (hmod : n ≡ p^e*(p^e-1)+j [MOD p^(2*e)]) :
    (n.descFactorial L).factorization p = e ∧
      (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p :=
  _root_.Research.Erdos396.FinitePrimeCRT.window_payment_of_modEq
    hp he hjL hLp hLn hmod

theorem window_avoidance_of_modEq_guard (p n L : ℕ) (hp : p.Prime)
    (hLp : L < p) (hLn : L ≤ n) (hmod : n ≡ p-1 [MOD p]) :
    (n.descFactorial L).factorization p = 0 :=
  _root_.Research.Erdos396.FinitePrimeCRT.window_avoidance_of_modEq hp hLp hLn hmod

theorem finite_prime_payment_class_guard (paid avoided : Finset ℕ)
    (e j : ℕ → ℕ) (M a L : ℕ) (hM : 0 < M) (hL : 0 < L)
    (hdisjoint : Disjoint paid avoided)
    (hprime : ∀ p ∈ paid ∪ avoided, p.Prime)
    (hlarge : ∀ p ∈ paid ∪ avoided, L < p)
    (hcop : ∀ p ∈ paid ∪ avoided, M.Coprime p)
    (he : ∀ p ∈ paid, 0 < e p)
    (hj : ∀ p ∈ paid, j p < L) :
    let T := M * (∏ p ∈ paid, p^(2*e p)) * (∏ p ∈ avoided, p)
    ∃ A : ℕ, A < T ∧
      ∀ t : ℕ, L ≤ A+T*t →
        (A+T*t) ≡ a [MOD M] ∧
        (∀ p ∈ paid,
          ((A+T*t).descFactorial L).factorization p = e p ∧
          ((A+T*t).descFactorial L).factorization p ≤
            (A+T*t).centralBinom.factorization p) ∧
        (∀ p ∈ avoided, ((A+T*t).descFactorial L).factorization p = 0) :=
  _root_.Research.Erdos396.FinitePrimeCRT.finite_prime_payment_class
    paid avoided e j M a L hM hL hdisjoint hprime hlarge hcop he hj

theorem finite_prime_payments_above_guard (paid avoided : Finset ℕ)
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
      (∀ p ∈ avoided, (n.descFactorial L).factorization p = 0) :=
  _root_.Research.Erdos396.FinitePrimeCRT.finite_prime_payments_above
    paid avoided e j M a L B hM hL hdisjoint hprime hlarge hcop he hj

end FinitePrimeCRTStatementGuard



#print axioms _root_.Research.Erdos396.FinitePrimeCRT.prime_power_residue_class
#print axioms _root_.FinitePrimeCRTStatementGuard.prime_power_residue_class_guard
#print axioms _root_.Research.Erdos396.FinitePrimeCRT.window_payment_of_modEq
#print axioms _root_.FinitePrimeCRTStatementGuard.window_payment_of_modEq_guard
#print axioms _root_.Research.Erdos396.FinitePrimeCRT.window_avoidance_of_modEq
#print axioms _root_.FinitePrimeCRTStatementGuard.window_avoidance_of_modEq_guard
#print axioms _root_.Research.Erdos396.FinitePrimeCRT.finite_prime_payment_class
#print axioms _root_.FinitePrimeCRTStatementGuard.finite_prime_payment_class_guard
#print axioms _root_.Research.Erdos396.FinitePrimeCRT.finite_prime_payments_above
#print axioms _root_.FinitePrimeCRTStatementGuard.finite_prime_payments_above_guard
