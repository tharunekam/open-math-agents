import Mathlib

namespace HourlyLean396

/-!
Uncompiled research candidate. For a prime in (L/2,L], replacing
the requirement p^2 ∣ n+1 by a single excluded residue is sufficient.
No claim to prove the upstream propagation target.
-/
theorem halfWindow_payment {n L p : ℕ} (hp : p.Prime)
    (hLn : L ≤ n) (hpL : p ≤ L) (hhalf : L < 2*p)
    (ha : p ∣ n+1) (hex : ¬ p^2 ∣ n+1-p) :
    (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p := by
  have hp0 := hp.pos
  have hpidx : p-1 ∈ Finset.range L := Finset.mem_range.mpr (by omega)
  have hnp : n+1-p ≠ 0 := by omega
  have heq : n-(p-1) = n+1-p := by omega
  have hpm : p ∣ n+1-p := Nat.dvd_sub ha (dvd_refl p)
  have hv1 : 1 ≤ (n+1-p).factorization p :=
    (hp.pow_dvd_iff_le_factorization hnp).mp (by simpa using hpm)
  have hv2 : ¬ 2 ≤ (n+1-p).factorization p :=
    fun h => hex ((hp.pow_dvd_iff_le_factorization hnp).mpr h)
  have hv : (n-(p-1)).factorization p = 1 := by rw [heq]; omega
  have honly (i : ℕ) (hi : i ∈ Finset.range L) (hne : i ≠ p-1) :
      (n-i).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    have hiL := Finset.mem_range.mp hi
    have hsum : (n-i)+(i+1)=n+1 := by omega
    have hd : p ∣ i+1 := by
      have hs := ha
      rw [← hsum] at hs
      exact (Nat.dvd_add_iff_right hdiv).mpr hs
    have hle := Nat.le_of_dvd (show 0<i+1 by omega) hd
    have hnot : ¬ p < i+1 := by
      intro hlt
      have hsub := Nat.dvd_sub hd (dvd_refl p)
      have hbound := Nat.le_of_dvd (show 0<i+1-p by omega) hsub
      omega
    omega
  have hc : 1 ≤ n.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
      (by simpa using ha.trans (Nat.succ_dvd_centralBinom n))
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
    Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single_of_mem (p-1) hpidx (fun i hi hne => honly i hi hne), hv]
  exact hc

end HourlyLean396
