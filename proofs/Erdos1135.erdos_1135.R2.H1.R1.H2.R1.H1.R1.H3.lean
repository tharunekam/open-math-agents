import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
The short residue certificate in the sibling reduction `Erdos1135.erdos_1135.R1`
gives strict descent at a representative and a non-increasing affine slope.
The parent `ParityDensity.lift_word` already identifies the coefficient as an
odd power of three. We use that existing identity to prove that a non-increasing
slope is strictly smaller than the block size. Every additional block therefore
contributes at least one additional unit of descent. This uniform quantitative
estimate controls the odd-step count without enumerating it.

Credit: `OMA.R_Erdos1135_erdos_1135_R2.ParityDensity.lift_word` is due to
@ubuwaits. The finite certificate below restricts the sibling reduction
`Erdos1135.erdos_1135.R1.short_certificate` to the thirteen classes in the
present obligation. The residue decomposition is due to @dogaozden.
-/

namespace QuantitativeShortcut

open Function Finset

/-- Uniform quantitative transport of a short descent certificate.
If its length is at most `K`, the block has size `2^K`. Its affine coefficient
cannot equal that block size: after removing the unused factors of two, the
coefficient is odd whereas a nonempty block has even size. Thus the decrease
at the `q`th representative is at least `q + 1`. -/
private theorem descent_gap (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (K k r q : ℕ) (hk : k ≤ K) (hdrop : T^[k] r < r)
    (hslope : T^[k] (2 ^ K + r) ≤ 2 ^ K + T^[k] r) :
    T^[k] (2 ^ K * q + r) + q + 1 ≤ 2 ^ K * q + r := by
  have hkpos : 0 < k := by
    by_contra h
    have : k = 0 := by omega
    subst k
    exact (lt_irrefl r) (by simpa only [iterate_zero, id_eq] using hdrop)
  let oddCount := fun k n : ℕ => ((range k).filter fun i => T^[i] n % 2 = 1).card
  let a := 3 ^ oddCount k r
  have haodd : a % 2 = 1 := by
    dsimp [a]
    rw [Nat.pow_mod]
    norm_num
  have ha (q : ℕ) : T^[k] (2 ^ k * q + r) = a * q + T^[k] r :=
    (OMA.R_Erdos1135_erdos_1135_R2.ParityDensity.lift_word
      (T := T) (oddCount := oddCount) hT (fun _ _ => rfl) k r q).2
  let d := 2 ^ (K - k)
  have hd : 2 ^ k * d = 2 ^ K := by
    dsimp [d]
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hdpos : 0 < d := by
    dsimp [d]
    positivity
  have haone := ha d
  rw [hd] at haone
  have hcoeff_le : a * d ≤ 2 ^ K := by omega
  have hcoeff : a * d < 2 ^ K := by
    apply lt_of_le_of_ne hcoeff_le
    intro heq
    have heq' : a * d = 2 ^ k * d := heq.trans hd.symm
    have hae : a = 2 ^ k := Nat.eq_of_mul_eq_mul_right hdpos heq'
    have heven : 2 ^ k % 2 = 0 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [pow_succ]
    omega
  have hcalc : T^[k] (2 ^ K * q + r) = a * d * q + T^[k] r := by
    calc
      T^[k] (2 ^ K * q + r) = T^[k] (2 ^ k * (d * q) + r) := by
        rw [← Nat.mul_assoc, hd]
      _ = _ := by rw [ha, Nat.mul_assoc]
  have hmul := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hcoeff)
  rw [hcalc]
  nlinarith

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
/-- The already established short-descent certificate, restricted to the
thirteen residue classes of the exact registered obligation. -/
private theorem short_certificate (T : ℕ → ℕ)
    (hT : T = fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) :
    ∀ r : Fin 256,
      r.val ∈ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ) →
      ∃ k : Fin 9, T^[k.val] r.val < r.val ∧
        T^[k.val] (256 + r.val) ≤ 256 + T^[k.val] r.val := by
  subst T
  decide +kernel

private theorem thirteen_classes (T : ℕ → ℕ)
    (hT : T = fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (n : ℕ) (hn : 2048 < n)
    (hr : n % 256 ∈ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ)) :
    ∃ k : ℕ,
      T^[k] n < n ∧
        ((range k).filter fun i => T^[i] n % 2 = 1).card ≤ n - T^[k] n := by
  let r : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
  let q := n / 256
  have hnq : n = 256 * q + r.val := by dsimp [q, r]; omega
  have hq : 8 ≤ q := by dsimp [q]; omega
  obtain ⟨k, hdrop, hslope⟩ := short_certificate T hT r hr
  have hk : k.val ≤ 8 := by omega
  have hgap := descent_gap T (fun v => congrFun hT v) 8 k.val r.val q hk hdrop
    (by simpa only [show (2 : ℕ) ^ 8 = 256 by decide] using hslope)
  change T^[k.val] (256 * q + r.val) + q + 1 ≤ 256 * q + r.val at hgap
  rw [← hnq] at hgap
  have hs : ((range k.val).filter fun i => T^[i] n % 2 = 1).card ≤ k.val := by
    exact (card_filter_le _ _).trans_eq (card_range k.val)
  exact ⟨k.val, by omega, by omega⟩

end QuantitativeShortcut

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro n hn _ hr
  exact QuantitativeShortcut.thirteen_classes
    (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) rfl n hn hr
