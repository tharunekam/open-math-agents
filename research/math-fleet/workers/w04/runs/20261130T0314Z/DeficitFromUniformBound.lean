import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/- Research candidate only; not compiled. The uniform upper bound is a genuine
   enumeration input, not established here. See Li–Qiao arXiv:2610.14509,
   Corollary 1.2, and Higman's lower bound. -/
open Filter Finset Erdos1160
namespace Hourly1160

lemma budget (C k : ℕ) :
    let R := C + 20
    let m := k + R
    12*m^2 + 27*m + m*(2*k^2 + C*(k+1)) ≤ 2*m^3 := by
  dsimp only
  let R := C + 20
  let m := k + R
  have hm : 1 ≤ m := by dsimp [m, R]; omega
  have hkm : k + 1 ≤ 2*m := by dsimp [m, R]; omega
  have hm2 : m ≤ m^2 := by nlinarith only [Nat.mul_le_mul_left m hm]
  have hC := Nat.mul_le_mul_left (m*C) hkm
  have hgap' : 2*R*m^2 + 2*m*k^2 ≤ 2*m^3 := by
    dsimp [m]
    nlinarith only [Nat.zero_le (R*k^2), Nat.zero_le (R^2*k)]
  have h27 := Nat.mul_le_mul_left 27 hm2
  change 12*m^2 + 27*m + m*(2*k^2+C*(k+1)) ≤ 2*m^3
  dsimp [R] at hgap'
  nlinarith only [hgap', hC, h27, Nat.zero_le (m^2)]

/-- Any prime-power divisor of an order below the endpoint has exponent at most k,
    when the 2-part is deficient and k is large relative to the fixed offset R. -/
lemma prime_power_deficit {k R n : ℕ} (hk : 2*R ≤ k)
    (hn : 0 < n) (hlt : n < 2^(k+R)) (hnot : ¬ 2^k ∣ n)
    {p a : ℕ} (hp : p.Prime) (ha : p^a ∣ n) : a ≤ k := by
  by_cases he : p = 2
  · subst p
    by_contra! h
    exact hnot ((Nat.pow_dvd_pow 2 h.le).trans ha)
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hle : p^a ≤ 2^(k+R) := (Nat.le_of_dvd hn ha).trans hlt.le
    have hbase : (2:ℕ)^3 ≤ p^2 :=
      (by decide : (2:ℕ)^3 ≤ 3^2).trans (Nat.pow_le_pow_left hp3 2)
    have hpow : (2:ℕ)^(3*a) ≤ 2^(2*(k+R)) := by
      calc
        _ = ((2:ℕ)^3)^a := pow_mul ..
        _ ≤ (p^2)^a := Nat.pow_le_pow_left hbase _
        _ = (p^a)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 a]
        _ ≤ (2^(k+R))^2 := Nat.pow_le_pow_left hle _
        _ = _ := by rw [← pow_mul, Nat.mul_comm (k+R) 2]
    have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega

/-- Conditional proof of the exact R3.H1 from a uniform group-count bound and
    Higman's lower bound, without separate odd-codebook or Sylow-profile inputs. -/
theorem largeDeficit_from_uniform (f : ℕ → ℕ) (C : ℕ)
    (upper : ∀ n d : ℕ, 0 < n →
      (∀ p a : ℕ, p.Prime → p^a ∣ n → a ≤ d) →
      f n ^ 27 ≤ n ^ (2*d^2 + C*(d+1)))
    (lower : ∀ m : ℕ, 3 ≤ m →
      2^(2*m^3) ≤ f (2^m)^27 * 2^(12*m^2)) :
    ∃ R : ℕ, 0 < R ∧ ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ico 1 (2^(k+R)),
      ¬ 2^k ∣ n → 2^(k+R) * f n ≤ f (2^(k+R)) := by
  let R := C+20
  refine ⟨R, by dsimp [R]; omega, eventually_atTop.mpr ⟨2*R, ?_⟩⟩
  intro k hk n hn hnot
  obtain ⟨hpos, hlt⟩ := mem_Ico.mp hn
  let m := k+R
  have hm : 3 ≤ m := by dsimp [m,R]; omega
  have hu := upper n k (by omega) (fun p a hp ha =>
    prime_power_deficit hk (by omega) hlt hnot hp ha)
  have hu' : f n ^ 27 ≤ 2^(m*(2*k^2+C*(k+1))) := calc
    _ ≤ n^(2*k^2+C*(k+1)) := hu
    _ ≤ (2^m)^(2*k^2+C*(k+1)) := Nat.pow_le_pow_left hlt.le _
    _ = _ := by rw [← pow_mul]
  have hb : 12*m^2 + 27*m + m*(2*k^2+C*(k+1)) ≤ 2*m^3 := budget C k
  have hc : 2^(12*m^2) * (2^m * f n)^27 ≤ 2^(2*m^3) := calc
    _ = 2^(12*m^2+27*m) * f n^27 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm m 27, pow_add, mul_assoc]
    _ ≤ 2^(12*m^2+27*m) * 2^(m*(2*k^2+C*(k+1))) := Nat.mul_le_mul_left _ hu'
    _ = 2^(12*m^2+27*m+m*(2*k^2+C*(k+1))) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hb
  have hd : 2^(12*m^2) * (2^m * f n)^27 ≤ 2^(12*m^2) * f (2^m)^27 := by
    simpa only [Nat.mul_comm (2^(12*m^2)) (f (2^m)^27)] using hc.trans (lower m hm)
  exact (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left hd (Nat.two_pow_pos _))

end Hourly1160
