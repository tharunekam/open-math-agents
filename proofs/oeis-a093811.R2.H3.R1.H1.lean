import OMAReductions.R_oeis_a093811_R2_H3_R1

/-! At 99998 the divisor digit-product sum attains a strict record. The equalities below reconstruct the entire preceding interval by positive divisor pairs in disjoint windows. The original statement is by @DhruRules and the finite seed reduction by @josephabickel. -/

namespace OMA.A093811Packed

def lanePack (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => 2^w * lanePack w n (fun i => f (i+1)) + f 0

theorem lanePack_add (w n : Nat) (f g : Nat → Nat) :
    lanePack w n f + lanePack w n g = lanePack w n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [lanePack, ← ih (fun i => f (i+1)) (fun i => g (i+1)), Nat.mul_add]
    omega

theorem lanePack_smul (w n c : Nat) (f : Nat → Nat) :
    c * lanePack w n f = lanePack w n (fun i => c * f i) := by
  induction n generalizing f with
  | zero => simp [lanePack]
  | succ n ih =>
    simp only [lanePack, Nat.mul_add, ← ih (fun i => f (i+1))]
    rw [Nat.mul_left_comm]

theorem lanePack_testBit (w n : Nat) (f : Nat → Nat)
    (hf : ∀ j < n, f j < 2^w) {i k : Nat} (hi : i < n) (hk : k < w) :
    (lanePack w n f).testBit (w*i+k) = (f i).testBit k := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [lanePack, Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    cases i with
    | zero => simp [hk]
    | succ i =>
      rw [Nat.mul_succ]
      have hg : ¬w*i+w+k < w := by omega
      rw [if_neg hg, show w*i+w+k-w = w*i+k by omega]
      exact ih (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) (by omega)

theorem allBelow_fromMask (n limit : Nat) (f : Nat → Nat) (hlim : limit ≤ 2^39)
    (hf : ∀ i < n, f i < 2^39)
    (hmask : (lanePack 40 n f + (2^39 - limit) * lanePack 40 n (fun _ => 1)) &&&
      (2^39 * lanePack 40 n (fun _ => 1)) = 0) :
    ∀ i < n, f i < limit := by
  intro i hi
  rw [lanePack_smul, lanePack_smul, lanePack_add] at hmask
  simp only [Nat.mul_one] at hmask
  have hm := congrArg (fun x : Nat => x.testBit (40*i+39)) hmask
  simp only [Nat.testBit_and, Nat.zero_testBit] at hm
  have near : ∀ j < n, f j + (2^39 - limit) < 2^40 := by
    intro j hj
    have := hf j hj
    omega
  rw [lanePack_testBit _ _ _ near hi (by decide),
      lanePack_testBit _ _ _ (fun _ _ => by decide) hi (by decide),
      Nat.testBit_two_pow_self, Bool.and_true] at hm
  apply Nat.lt_of_not_ge
  intro h
  have high : 2^39 ≤ f i + (2^39 - limit) := by omega
  have highBit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt high (near i hi)
  exact Bool.noConfusion (highBit.symm.trans hm)

theorem lanePack_lt (w n : Nat) (f : Nat → Nat) (hf : ∀ i < n, f i < 2^w) :
    lanePack w n f < (2^w)^n := by
  induction n generalizing f with
  | zero => simp [lanePack]
  | succ n ih =>
    have head := hf 0 (by omega)
    have tail := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have step := Nat.mul_le_mul_left (2^w) (Nat.succ_le_of_lt tail)
    rw [Nat.mul_succ] at step
    rw [lanePack, Nat.pow_succ, Nat.mul_comm _ (2^w)]
    omega

end OMA.A093811Packed


namespace OMA.A093811Packed
open Finset

def periodicQ (bits stride length : ℕ) : ℕ :=
  ((1 <<< (bits * stride * length)) - 1) / ((1 <<< (bits * stride)) - 1)

theorem periodicQ_eq (bits stride length : ℕ) (h : 0 < bits * stride) :
    periodicQ bits stride length = ∑ j ∈ range length, (2^(bits * stride))^j := by
  rw [periodicQ, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pow_mul]
  exact (Nat.geomSum_eq (Nat.one_lt_two_pow (Nat.ne_of_gt h)) length).symm

end OMA.A093811Packed


namespace OMA.A093811Packed
open Finset

theorem lanePack_eq_sum (w n : ℕ) (f : ℕ → ℕ) :
    lanePack w n f = ∑ j ∈ range n, f j * (2^w)^j := by
  induction n generalizing f with
  | zero => simp [lanePack]
  | succ n ih =>
    rw [lanePack, ih, mul_sum, sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ]
    congr 1
    exact sum_congr rfl fun _ _ => by ac_rfl

theorem lanePack_eq_Icc (w N : ℕ) (f : ℕ → ℕ) (h₀ : f 0 = 0) :
    lanePack w (N+1) f = ∑ j ∈ Icc 1 N, f j * (2^w)^j := by
  rw [lanePack_eq_sum]
  have h : range (N+1) = insert 0 (Icc 1 N) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [h, sum_insert (by simp), h₀]
  simp

theorem periodicQ_ones (w n : ℕ) (hw : 0 < w) :
    periodicQ w 1 n = lanePack w n (fun _ => 1) := by
  rw [periodicQ_eq _ _ _ (by simpa using hw), lanePack_eq_sum]
  simp

def tailRow (bits R N d coefficient : ℕ) : ℕ :=
  if R < N/d then
    coefficient * ((periodicQ bits d (N/d-R)) <<< (bits*d*(R+1)))
  else 0

theorem tailRow_eq (bits R N d coefficient : ℕ) (hb : 0 < bits) (hd : 0 < d) :
    tailRow bits R N d coefficient =
      ∑ j ∈ Icc (R+1) (N/d), coefficient * (2^bits)^(j*d) := by
  by_cases h : R < N/d
  · rw [tailRow, if_pos h, Nat.shiftLeft_eq, periodicQ_eq _ _ _ (Nat.mul_pos hb hd),
      ← mul_sum, ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    change coefficient * ((∑ j ∈ range (N/d-R), (2^(bits*d))^j) *
      2^(bits*d*(R+1))) = coefficient * ∑ j ∈ range (N/d+1-(R+1)), (2^bits)^((R+1+j)*d)
    rw [show N/d + 1 - (R+1) = N/d - R by omega, sum_mul]
    apply congrArg (coefficient * ·)
    apply sum_congr rfl
    intro j _
    rw [← pow_mul, ← pow_add, ← pow_mul]
    congr 1
    ring
  · rw [tailRow, if_neg h, Icc_eq_empty_of_lt (by omega), sum_empty]

end OMA.A093811Packed


namespace OMA.A093811Packed
open Finset

private def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter fun z => z.1*z.2 ≤ N

private theorem pairs_fiber {N n : ℕ} (hn : n ∈ Icc 1 N) :
    (pairs N).filter (fun z => z.1*z.2 = n) = n.divisorsAntidiagonal := by
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
  ext ⟨q,d⟩
  simp only [pairs, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h, by omega⟩
  · rintro ⟨hm, _⟩
    have pos : 0 < q*d := hm.symm ▸ hn1
    have hq := Nat.pos_of_mul_pos_right pos
    have hd := Nat.pos_of_mul_pos_left pos
    have hqd : q ≤ q*d := by simpa using Nat.mul_le_mul_left q hd
    have hdq : d ≤ q*d := by simpa using Nat.mul_le_mul_right d hq
    exact ⟨⟨⟨⟨hq, by omega⟩, ⟨hd, by omega⟩⟩, by omega⟩, hm⟩

private theorem accumulation (w v : ℕ → ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * v n) =
    ∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if q*d ≤ N then w d * v (q*d) else 0 := by
  let f := fun z : ℕ × ℕ => w z.2 * v (z.1*z.2)
  have hm (z : ℕ×ℕ) (hz : z ∈ pairs N) : z.1*z.2 ∈ Icc 1 N := by
    obtain ⟨hp,hN⟩ := mem_filter.mp hz
    obtain ⟨hq,hd⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp hq).1 (mem_Icc.mp hd).1, hN⟩
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ z ∈ (pairs N).filter (fun z => z.1*z.2=n), f z := by
      apply sum_congr rfl
      intro n hn
      rw [pairs_fiber hn, sum_mul]
      calc
        _ = ∑ z ∈ n.divisorsAntidiagonal,w z.2 * v n :=
          (Nat.sum_divisorsAntidiagonal' (fun _ j => w j * v n)).symm
        _ = _ := sum_congr rfl fun z hz => by
          dsimp [f]
          rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]
    _ = ∑ z ∈ pairs N, f z := sum_fiberwise_of_maps_to hm f
    _ = _ := by rw [pairs, sum_filter, sum_product]

private theorem trimDiv (lo N q : ℕ) (hq : 0 < q) :
    (Icc lo N).filter (fun d => d*q ≤ N) = Icc lo (N/q) := by
  ext d
  simp only [mem_filter, mem_Icc]
  have hiff := Nat.le_div_iff_mul_le hq (x := d) (y := N)
  have h := Nat.div_le_self N q
  omega

private theorem split_hyperbola_weight (w v : ℕ → ℕ) (N R : ℕ) (hR : R ≤ N)
    (hcross : N < (R+1)*(R+1)) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * v n) =
      (∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 (N/q), w d * v (q*d)) +
        ∑ d ∈ Icc 1 R, ∑ q ∈ Icc (R+1) (N/d), w d * v (q*d) := by
  let F := fun q d : ℕ => if q*d ≤ N then w d * v (q*d) else 0
  have hu : Icc 1 R ∪ Icc (R+1) N = Icc 1 N := by ext i; simp; omega
  have hd : Disjoint (Icc 1 R) (Icc (R+1) N) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (mem_Icc.mp h1).2
    have := (mem_Icc.mp h2).1
    omega
  have small (q : ℕ) (hq : 0 < q) : (∑ d ∈ Icc 1 N, F q d) =
      ∑ d ∈ Icc 1 (N/q), w d * v (q*d) := by
    calc
      _ = ∑ d ∈ (Icc 1 N).filter (fun d => d*q ≤ N), w d * v (q*d) := by
        rw [sum_filter]; apply sum_congr rfl; intro d _; simp only [F, Nat.mul_comm d q]
      _ = _ := by rw [trimDiv 1 N q hq]
  have large (d : ℕ) (hd' : 0 < d) : (∑ q ∈ Icc (R+1) N, F q d) =
      ∑ q ∈ Icc (R+1) (N/d), w d * v (q*d) := by
    rw [← trimDiv (R+1) N d hd', sum_filter]
  rw [accumulation w v N]
  change (∑ q ∈ Icc 1 N, ∑ d ∈ Icc 1 N, F q d) = _
  calc
    _ = (∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 N, F q d) +
        ∑ q ∈ Icc (R+1) N, ∑ d ∈ Icc 1 N, F q d := by
      rw [← sum_union hd, hu]
    _ = _ := by
      congr 1
      · exact sum_congr rfl fun q hq => small q (mem_Icc.mp hq).1
      · rw [sum_comm]
        calc
          _ = ∑ d ∈ Icc 1 N, ∑ q ∈ Icc (R+1) (N/d), w d * v (q*d) :=
            sum_congr rfl fun d hd' => large d (mem_Icc.mp hd').1
          _ = _ := by
            symm
            apply sum_subset
            · exact fun d h => mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hR⟩
            · intro d hN hn
              have hlo := (mem_Icc.mp hN).1
              have hbig : R+1 ≤ d := by
                have hno : ¬ (1 ≤ d ∧ d ≤ R) := fun h => hn (mem_Icc.mpr h)
                omega
              have low := Nat.mul_le_mul_left (R+1) hbig
              have hdiv : N/d < R+1 :=
                (Nat.div_lt_iff_lt_mul hlo).mpr (hcross.trans_le low)
              rw [Icc_eq_empty_of_lt hdiv, sum_empty]

private theorem split_hyperbola (w : ℕ → ℕ) (B N R : ℕ) (hR : R ≤ N)
    (hcross : N < (R+1)*(R+1)) :
    (∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, w d) * B^n) =
      (∑ q ∈ Icc 1 R, ∑ d ∈ Icc 1 (N/q), w d * B^(q*d)) +
        ∑ d ∈ Icc 1 R, ∑ q ∈ Icc (R+1) (N/d), w d * B^(q*d) :=
  split_hyperbola_weight w (fun n => B^n) N R hR hcross

end OMA.A093811Packed


namespace OMA.A093811Packed
open Finset

theorem score_small {n : ℕ} (hn : n < 100000) :
    (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < 2^39 := by
  have hc : n.divisors.card ≤ 100000 := by
    apply (card_le_card (t := range 100000) ?_).trans_eq (card_range 100000)
    exact fun d hd => mem_range.mpr ((Nat.divisor_le hd).trans_lt hn)
  have hlen : (Nat.digits 10 99999).length = 5 := by decide +kernel
  calc
    _ ≤ n.divisors.card • (9^5) := by
      apply Finset.sum_le_card_nsmul
      intro d hd
      have hd99 : d ≤ 99999 := (Nat.divisor_le hd).trans (by omega)
      calc
        _ ≤ 9^(Nat.digits 10 d).length := List.prod_le_pow_card _ _ fun i hi =>
          Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hi)
        _ ≤ 9^5 := Nat.pow_le_pow_right (by decide)
          ((Nat.le_length_digits_le 10 d 99999 hd99).trans_eq hlen)
    _ ≤ 100000 * 9^5 := by simpa only [nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right (9^5) hc
    _ < 2^39 := by decide

end OMA.A093811Packed


namespace OMA.A093811Packed
open Finset
open scoped Pointwise

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem score_99998 :
    (∑ d ∈ Nat.divisors 99998, (Nat.digits 10 d).prod) = 78735 := by
  have h₂ : Nat.Prime 2 := by decide
  have hp : Nat.Prime 49999 := by
    have hsmall : ∀ k : Fin 224, 2 ≤ k.val → ¬ k.val ∣ 49999 := by decide +kernel
    have hs : Nat.sqrt 49999 = 223 := by decide +kernel
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
    intro k hk hmax
    exact hsmall ⟨k, by omega⟩ hk
  have hdiv : Nat.divisors 99998 = ({1, 2} : Finset ℕ) * {1, 49999} := by
    rw [show (99998 : ℕ) = ([2, 49999] : List ℕ).prod by decide,
      List.nat_divisors_prod]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      h₂.divisors, hp.divisors]
  rw [hdiv]
  decide +kernel

end OMA.A093811Packed

namespace OMA.A093811Window

private def digitP : Nat → Nat → Nat
  | 0, _ => 1
  | fuel+1, n => if n = 0 then 1 else (n % 10) * digitP fuel (n/10)

private def geom (d len : Nat) : Nat :=
  ((1 <<< (40*d*len)) - 1) / ((1 <<< (40*d)) - 1)

private def explicitRow (q start : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => (explicitRow q start j) + (digitP 5 (start+j) <<< (40*q*j))

private def windowRow (lo hi root d : Nat) : Nat :=
  let first := max 1 ((lo+d-1)/d)
  let last := hi/d
  let left := if first ≤ last then
    explicitRow d first (last+1-first) <<< (40 * (d*first-lo)) else 0
  let top := max (root+1) first
  let right := if top ≤ last then
    (digitP 5 d * geom d (last+1-top)) <<< (40 * (d*top-lo)) else 0
  left+right

private def windowRows (lo hi root : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => windowRows lo hi root k + windowRow lo hi root (k+1)

private def windowCheck (lo hi : Nat) : Bool :=
  let sums := windowRows lo hi 316 316
  let mask := geom 1 (hi+1-lo)
  decide ((sums + (2^39-78735)*mask) &&& (mask <<< 39) = 0)

private theorem digitP_eq (k n : ℕ) (hn : n < 10^k) : digitP k n = (Nat.digits 10 n).prod := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, digitP]
  | succ k ih =>
    by_cases h : n = 0
    · simp [h, digitP]
    · rw [digitP, if_neg h, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.prod_cons]
      rw [ih (n / 10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using hn))]


end OMA.A093811Window

namespace OMA.A093811Packed
open Finset

private theorem ceil_le (lo q t : ℕ) (hq : 0 < q) :
    (lo+q-1)/q ≤ t ↔ lo ≤ q*t := by
  calc
    _ ↔ (lo+q-1)/q < t+1 := Nat.lt_succ_iff.symm
    _ ↔ lo+q-1 < (t+1)*q := Nat.div_lt_iff_lt_mul hq
    _ ↔ _ := by rw [Nat.succ_mul, Nat.mul_comm t q]; omega

private theorem lowerTrim (lo q a b : ℕ) (hq : 0 < q) :
    (Icc a b).filter (fun d => lo ≤ q*d) = Icc (max a ((lo+q-1)/q)) b := by
  ext d
  simp only [mem_filter, mem_Icc, max_le_iff, ceil_le lo q d hq]
  omega

private theorem trimmedRow (B lo q a b : ℕ) (hq : 0 < q) (f : ℕ → ℕ) :
    (∑ t ∈ Icc a b, f t * (if lo ≤ q*t then B^(q*t-lo) else 0)) =
       ∑ t ∈ Icc (max a ((lo+q-1)/q)) b, f t * B^(q*t-lo) := by
  rw [← lowerTrim lo q a b hq, sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases h : lo ≤ q*t <;> simp [h]

private theorem trimIndices (B lo hi : ℕ) (hlo : 1 ≤ lo) (f : ℕ → ℕ) :
    (∑ t ∈ Icc 1 hi, f t * (if lo ≤ t then B^(t-lo) else 0)) =
       ∑ t ∈ Icc lo hi, f t * B^(t-lo) := by
  have hf : (Icc 1 hi).filter (fun t => lo ≤ t) = Icc lo hi := by
    ext t
    simp only [mem_filter, mem_Icc]
    omega
  rw [← hf, sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases h : lo ≤ t <;> simp [h]

/-- Window-local hyperbola coefficients, in powers relative to the first index. -/
theorem windowConvolution (w : ℕ → ℕ) (B lo hi R : ℕ) (hlo : 1 ≤ lo)
    (hR : R ≤ hi) (hcross : hi < (R+1)*(R+1)) :
    (∑ n ∈ Icc lo hi, (∑ d ∈ n.divisors, w d) * B^(n-lo)) =
    ∑ q ∈ Icc 1 R,
      let first := max 1 ((lo+q-1)/q)
      let last := hi/q
      (∑ t ∈ Icc first last, w t * B^(q*t-lo)) +
        ∑ j ∈ Icc (max (R+1) first) last, w q * B^(j*q-lo) := by
  have h := split_hyperbola_weight w (fun n => if lo ≤ n then B^(n-lo) else 0) hi R hR hcross
  rw [trimIndices B lo hi hlo] at h
  rw [h, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hpos := (mem_Icc.mp hq).1
  dsimp only
  congr 1
  · exact trimmedRow B lo q 1 (hi/q) hpos w
  · have heq : max (R+1) (max 1 ((lo+q-1)/q)) = max (R+1) ((lo+q-1)/q) := by omega
    rw [heq]
    simpa only [Nat.mul_comm q] using trimmedRow B lo q (R+1) (hi/q) hpos (fun _ => w q)

end OMA.A093811Packed


namespace OMA.A093811Window
open Finset

private theorem geom_eq (d length : ℕ) (hd : 0 < d) :
    geom d length = ∑ j ∈ range length, ((2^40 : ℕ)^d)^j := by
  rw [geom, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.pow_mul 2 (40*d) length]
  have e := (Nat.geomSum_eq (m := 2^(40*d)) (Nat.one_lt_two_pow (by omega : 40*d ≠ 0)) length).symm
  simpa only [Nat.pow_mul 2 40 d] using e

private theorem explicitRow_eq (q start length : ℕ) :
    explicitRow q start length =
      ∑ j ∈ range length, digitP 5 (start+j) * (2^40 : ℕ)^(q*j) := by
  induction length with
  | zero => simp [explicitRow]
  | succ j ih =>
    rw [explicitRow, sum_range_succ, ih]
    congr 1
    rw [Nat.shiftLeft_eq, ← Nat.pow_mul, Nat.mul_assoc]

private theorem interval_shift (lo step first last : ℕ) (wt : ℕ → ℕ)
    (hlo : lo ≤ step*first) :
    (∑ j ∈ range (last+1-first), wt (first+j) * (2^40 : ℕ)^(step*j)) *
       (2^40 : ℕ)^(step*first-lo) =
      ∑ t ∈ Icc first last, wt t * (2^40 : ℕ)^(step*t-lo) := by
  rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Nat.mul_assoc, ← pow_add, Nat.mul_add]
  congr 2
  omega

private theorem ceiling_bound (lo d : ℕ) (hd : 0 < d) :
    lo ≤ d * max 1 ((lo+d-1)/d) := by
  have hr := Nat.mod_lt (lo+d-1) hd
  have he := Nat.mod_add_div (lo+d-1) d
  have h : lo ≤ d*((lo+d-1)/d) := by omega
  exact h.trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))

private theorem windowRow_eq (lo hi R d : ℕ) (hd : 0 < d) :
    let first := max 1 ((lo+d-1)/d)
    let last := hi/d
    let top := max (R+1) first
    windowRow lo hi R d =
      (∑ t ∈ Icc first last, digitP 5 t * (2^40 : ℕ)^(d*t-lo)) +
       ∑ j ∈ Icc top last, digitP 5 d * (2^40 : ℕ)^(j*d-lo) := by
  dsimp only
  let a := max 1 ((lo+d-1)/d)
  let b := hi/d
  let k := max (R+1) a
  have ha : lo ≤ d*a := ceiling_bound lo d hd
  have hk : lo ≤ d*k := ha.trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  unfold windowRow
  change (if a ≤ b then _ else _) + (if k ≤ b then _ else _) = _ + _
  congr 1
  · by_cases h : a ≤ b
    · rw [if_pos h, Nat.shiftLeft_eq, Nat.pow_mul, explicitRow_eq]
      exact interval_shift lo d a b (digitP 5) ha
    · rw [if_neg h, Icc_eq_empty_of_lt (Nat.lt_of_not_ge h), sum_empty]
  · by_cases h : k ≤ b
    · rw [if_pos h, Nat.shiftLeft_eq, Nat.pow_mul, geom_eq _ _ hd, mul_sum]
      have e := interval_shift lo d k b (fun _ => digitP 5 d) hk
      simpa only [← pow_mul, Nat.mul_assoc, Nat.mul_comm d] using e
    · rw [if_neg h, Icc_eq_empty_of_lt (Nat.lt_of_not_ge h), sum_empty]

end OMA.A093811Window

namespace OMA.A093811Window
open Finset

private def windowScore (n : ℕ) : ℕ := ∑ t ∈ n.divisors, digitP 5 t

private theorem windowRows_eq (lo hi R k : ℕ) :
    windowRows lo hi R k =
    ∑ q ∈ Icc 1 k,
      let first := max 1 ((lo+q-1)/q)
      let last := hi/q
      (∑ t ∈ Icc first last, digitP 5 t * (2^40 : ℕ)^(q*t-lo)) +
        ∑ j ∈ Icc (max (R+1) first) last, digitP 5 q * (2^40 : ℕ)^(j*q-lo) := by
  induction k with
  | zero => simp [windowRows]
  | succ k ih =>
    rw [windowRows, sum_Icc_succ_top (by omega), ih, windowRow_eq lo hi R (k+1) (by omega)]

private theorem windowScore_eq {n : ℕ} (hn : n < 100000) :
    windowScore n = (∑ t ∈ n.divisors, (Nat.digits 10 t).prod) := by
  apply sum_congr rfl
  intro t ht
  exact digitP_eq 5 t ((Nat.divisor_le ht).trans_lt hn)

/-- Every row is accounted for by one of the two sides of the hyperbola. -/
theorem windowAggregation (lo hi R : ℕ) (hlo : 1 ≤ lo) (hR : R ≤ hi)
    (hcross : hi < (R+1)*(R+1)) :
    windowRows lo hi R R =
       ∑ n ∈ Icc lo hi, windowScore n * (2^40 : ℕ)^(n-lo) := by
  rw [windowRows_eq]
  exact (OMA.A093811Packed.windowConvolution (digitP 5) (2^40) lo hi R hlo hR hcross).symm

end OMA.A093811Window


namespace OMA.A093811Window
open Finset

theorem windowPack_eq (lo hi : ℕ) :
    OMA.A093811Packed.lanePack 40 (hi+1-lo) (fun i => windowScore (lo+i)) =
      ∑ t ∈ Icc lo hi, windowScore t * (2^40 : ℕ)^(t-lo) := by
  rw [OMA.A093811Packed.lanePack_eq_sum, ← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp

private theorem geom_ones (n : ℕ) :
    geom 1 n = OMA.A093811Packed.lanePack 40 n (fun _ => 1) := by
  change OMA.A093811Packed.periodicQ 40 1 n = _
  exact OMA.A093811Packed.periodicQ_ones 40 n (by decide)

theorem strictWindow (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi < 100000)
    (hrows : windowRows lo hi 316 316 =
      ∑ t ∈ Icc lo hi, windowScore t * (2^40 : ℕ)^(t-lo))
    (hcheck : windowCheck lo hi = true) :
    ∀ i < hi+1-lo, windowScore (lo+i) < 78735 := by
  apply OMA.A093811Packed.allBelow_fromMask _ _ _ (by decide)
  · intro i hi'
    have hlt : lo+i < 100000 := by omega
    rw [windowScore_eq hlt]
    exact OMA.A093811Packed.score_small hlt
  · simpa only [windowCheck, decide_eq_true_eq, hrows, ← windowPack_eq, geom_ones,
      Nat.shiftLeft_eq, Nat.mul_comm _ (2^39)] using hcheck

end OMA.A093811Window

namespace OMA.A093811Window

private def valid (start width : ℕ) := ∀ j < width, windowScore (start+j) < 78735

private theorem fromCheck {start width : ℕ} (hs : 1 ≤ start) (hw : 0 < width)
    (hc : start+width ≤ 99998) (hr : 316 ≤ start+width-1)
    (h : windowCheck start (start+width-1) = true) : valid start width := by
  have hcross : start+width-1 < (316+1)*(316+1) := by omega
  have hrows := windowAggregation start (start+width-1) 316 hs hr hcross
  intro j hj
  exact strictWindow start (start+width-1) (by omega) (by omega) hrows h j (by omega)

private theorem join {start a b : ℕ} (l : valid start a) (r : valid (start+a) b) :
    valid start (a+b) := by
  intro j hj
  by_cases h : j < a
  · exact l j h
  · have hit := r (j-a) (by omega)
    simpa only [show start+a+(j-a) = start+j by omega] using hit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block1 : valid 1 316 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block317 : valid 317 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block573 : valid 573 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block829 : valid 829 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block1085 : valid 1085 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block1341 : valid 1341 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block1597 : valid 1597 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block1853 : valid 1853 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block2109 : valid 2109 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block2365 : valid 2365 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block2621 : valid 2621 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block2877 : valid 2877 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block3133 : valid 3133 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block3389 : valid 3389 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block3645 : valid 3645 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block3901 : valid 3901 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block4157 : valid 4157 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block4413 : valid 4413 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block4669 : valid 4669 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block4925 : valid 4925 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block5181 : valid 5181 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block5437 : valid 5437 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block5693 : valid 5693 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block5949 : valid 5949 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block6205 : valid 6205 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block6461 : valid 6461 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block6717 : valid 6717 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block6973 : valid 6973 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block7229 : valid 7229 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block7485 : valid 7485 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block7741 : valid 7741 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block7997 : valid 7997 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block8253 : valid 8253 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block8509 : valid 8509 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block8765 : valid 8765 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block9021 : valid 9021 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block9277 : valid 9277 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block9533 : valid 9533 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block9789 : valid 9789 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block10045 : valid 10045 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block10301 : valid 10301 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block10557 : valid 10557 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block10813 : valid 10813 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block11069 : valid 11069 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block11325 : valid 11325 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block11581 : valid 11581 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block11837 : valid 11837 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block12093 : valid 12093 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block12349 : valid 12349 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block12605 : valid 12605 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block12861 : valid 12861 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block13117 : valid 13117 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block13373 : valid 13373 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block13629 : valid 13629 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block13885 : valid 13885 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block14141 : valid 14141 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block14397 : valid 14397 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block14653 : valid 14653 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block14909 : valid 14909 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block15165 : valid 15165 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block15421 : valid 15421 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block15677 : valid 15677 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block15933 : valid 15933 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block16189 : valid 16189 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block16445 : valid 16445 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block16701 : valid 16701 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block16957 : valid 16957 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block17213 : valid 17213 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block17469 : valid 17469 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block17725 : valid 17725 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block17981 : valid 17981 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block18237 : valid 18237 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block18493 : valid 18493 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block18749 : valid 18749 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block19005 : valid 19005 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block19261 : valid 19261 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block19517 : valid 19517 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block19773 : valid 19773 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block20029 : valid 20029 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block20285 : valid 20285 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block20541 : valid 20541 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block20797 : valid 20797 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block21053 : valid 21053 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block21309 : valid 21309 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block21565 : valid 21565 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block21821 : valid 21821 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block22077 : valid 22077 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block22333 : valid 22333 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block22589 : valid 22589 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block22845 : valid 22845 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block23101 : valid 23101 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block23357 : valid 23357 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block23613 : valid 23613 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block23869 : valid 23869 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block24125 : valid 24125 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block24381 : valid 24381 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block24637 : valid 24637 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block24893 : valid 24893 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block25149 : valid 25149 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block25405 : valid 25405 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block25661 : valid 25661 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block25917 : valid 25917 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block26173 : valid 26173 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block26429 : valid 26429 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block26685 : valid 26685 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block26941 : valid 26941 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block27197 : valid 27197 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block27453 : valid 27453 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block27709 : valid 27709 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block27965 : valid 27965 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block28221 : valid 28221 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block28477 : valid 28477 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block28733 : valid 28733 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block28989 : valid 28989 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block29245 : valid 29245 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block29501 : valid 29501 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block29757 : valid 29757 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block30013 : valid 30013 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block30269 : valid 30269 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block30525 : valid 30525 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block30781 : valid 30781 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block31037 : valid 31037 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block31293 : valid 31293 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block31549 : valid 31549 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block31805 : valid 31805 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block32061 : valid 32061 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block32317 : valid 32317 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block32573 : valid 32573 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block32829 : valid 32829 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block33085 : valid 33085 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block33341 : valid 33341 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block33597 : valid 33597 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block33853 : valid 33853 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block34109 : valid 34109 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block34365 : valid 34365 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block34621 : valid 34621 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block34877 : valid 34877 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block35133 : valid 35133 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block35389 : valid 35389 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block35645 : valid 35645 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block35901 : valid 35901 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block36157 : valid 36157 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block36413 : valid 36413 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block36669 : valid 36669 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block36925 : valid 36925 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block37181 : valid 37181 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block37437 : valid 37437 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block37693 : valid 37693 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block37949 : valid 37949 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block38205 : valid 38205 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block38461 : valid 38461 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block38717 : valid 38717 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block38973 : valid 38973 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block39229 : valid 39229 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block39485 : valid 39485 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block39741 : valid 39741 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block39997 : valid 39997 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block40253 : valid 40253 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block40509 : valid 40509 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block40765 : valid 40765 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block41021 : valid 41021 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block41277 : valid 41277 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block41533 : valid 41533 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block41789 : valid 41789 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block42045 : valid 42045 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block42301 : valid 42301 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block42557 : valid 42557 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block42813 : valid 42813 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block43069 : valid 43069 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block43325 : valid 43325 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block43581 : valid 43581 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block43837 : valid 43837 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block44093 : valid 44093 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block44349 : valid 44349 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block44605 : valid 44605 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block44861 : valid 44861 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block45117 : valid 45117 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block45373 : valid 45373 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block45629 : valid 45629 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block45885 : valid 45885 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block46141 : valid 46141 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block46397 : valid 46397 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block46653 : valid 46653 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block46909 : valid 46909 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block47165 : valid 47165 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block47421 : valid 47421 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block47677 : valid 47677 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block47933 : valid 47933 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block48189 : valid 48189 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block48445 : valid 48445 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block48701 : valid 48701 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block48957 : valid 48957 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block49213 : valid 49213 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block49469 : valid 49469 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block49725 : valid 49725 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block49981 : valid 49981 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block50237 : valid 50237 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block50493 : valid 50493 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block50749 : valid 50749 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block51005 : valid 51005 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block51261 : valid 51261 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block51517 : valid 51517 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block51773 : valid 51773 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block52029 : valid 52029 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block52285 : valid 52285 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block52541 : valid 52541 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block52797 : valid 52797 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block53053 : valid 53053 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block53309 : valid 53309 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block53565 : valid 53565 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block53821 : valid 53821 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block54077 : valid 54077 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block54333 : valid 54333 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block54589 : valid 54589 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block54845 : valid 54845 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block55101 : valid 55101 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block55357 : valid 55357 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block55613 : valid 55613 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block55869 : valid 55869 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block56125 : valid 56125 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block56381 : valid 56381 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block56637 : valid 56637 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block56893 : valid 56893 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block57149 : valid 57149 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block57405 : valid 57405 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block57661 : valid 57661 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block57917 : valid 57917 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block58173 : valid 58173 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block58429 : valid 58429 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block58685 : valid 58685 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block58941 : valid 58941 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block59197 : valid 59197 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block59453 : valid 59453 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block59709 : valid 59709 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block59965 : valid 59965 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block60221 : valid 60221 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block60477 : valid 60477 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block60733 : valid 60733 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block60989 : valid 60989 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block61245 : valid 61245 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block61501 : valid 61501 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block61757 : valid 61757 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block62013 : valid 62013 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block62269 : valid 62269 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block62525 : valid 62525 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block62781 : valid 62781 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block63037 : valid 63037 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block63293 : valid 63293 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block63549 : valid 63549 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block63805 : valid 63805 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block64061 : valid 64061 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block64317 : valid 64317 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block64573 : valid 64573 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block64829 : valid 64829 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block65085 : valid 65085 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block65341 : valid 65341 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block65597 : valid 65597 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block65853 : valid 65853 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block66109 : valid 66109 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block66365 : valid 66365 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block66621 : valid 66621 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block66877 : valid 66877 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block67133 : valid 67133 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block67389 : valid 67389 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block67645 : valid 67645 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block67901 : valid 67901 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block68157 : valid 68157 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block68413 : valid 68413 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block68669 : valid 68669 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block68925 : valid 68925 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block69181 : valid 69181 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block69437 : valid 69437 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block69693 : valid 69693 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block69949 : valid 69949 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block70205 : valid 70205 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block70461 : valid 70461 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block70717 : valid 70717 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block70973 : valid 70973 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block71229 : valid 71229 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block71485 : valid 71485 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block71741 : valid 71741 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block71997 : valid 71997 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block72253 : valid 72253 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block72509 : valid 72509 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block72765 : valid 72765 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block73021 : valid 73021 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block73277 : valid 73277 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block73533 : valid 73533 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block73789 : valid 73789 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block74045 : valid 74045 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block74301 : valid 74301 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block74557 : valid 74557 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block74813 : valid 74813 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block75069 : valid 75069 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block75325 : valid 75325 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block75581 : valid 75581 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block75837 : valid 75837 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block76093 : valid 76093 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block76349 : valid 76349 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block76605 : valid 76605 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block76861 : valid 76861 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block77117 : valid 77117 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block77373 : valid 77373 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block77629 : valid 77629 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block77885 : valid 77885 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block78141 : valid 78141 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block78397 : valid 78397 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block78653 : valid 78653 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block78909 : valid 78909 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block79165 : valid 79165 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block79421 : valid 79421 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block79677 : valid 79677 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block79933 : valid 79933 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block80189 : valid 80189 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block80445 : valid 80445 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block80701 : valid 80701 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block80957 : valid 80957 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block81213 : valid 81213 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block81469 : valid 81469 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block81725 : valid 81725 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block81981 : valid 81981 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block82237 : valid 82237 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block82493 : valid 82493 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block82749 : valid 82749 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block83005 : valid 83005 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block83261 : valid 83261 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block83517 : valid 83517 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block83773 : valid 83773 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block84029 : valid 84029 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block84285 : valid 84285 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block84541 : valid 84541 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block84797 : valid 84797 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block85053 : valid 85053 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block85309 : valid 85309 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block85565 : valid 85565 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block85821 : valid 85821 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block86077 : valid 86077 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block86333 : valid 86333 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block86589 : valid 86589 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block86845 : valid 86845 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block87101 : valid 87101 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block87357 : valid 87357 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block87613 : valid 87613 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block87869 : valid 87869 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block88125 : valid 88125 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block88381 : valid 88381 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block88637 : valid 88637 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block88893 : valid 88893 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block89149 : valid 89149 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block89405 : valid 89405 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block89661 : valid 89661 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block89917 : valid 89917 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block90173 : valid 90173 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block90429 : valid 90429 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block90685 : valid 90685 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block90941 : valid 90941 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block91197 : valid 91197 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block91453 : valid 91453 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block91709 : valid 91709 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block91965 : valid 91965 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block92221 : valid 92221 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block92477 : valid 92477 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block92733 : valid 92733 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block92989 : valid 92989 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block93245 : valid 93245 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block93501 : valid 93501 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block93757 : valid 93757 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block94013 : valid 94013 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block94269 : valid 94269 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block94525 : valid 94525 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block94781 : valid 94781 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block95037 : valid 95037 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block95293 : valid 95293 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block95549 : valid 95549 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block95805 : valid 95805 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block96061 : valid 96061 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block96317 : valid 96317 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block96573 : valid 96573 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block96829 : valid 96829 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block97085 : valid 97085 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block97341 : valid 97341 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block97597 : valid 97597 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block97853 : valid 97853 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block98109 : valid 98109 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block98365 : valid 98365 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block98621 : valid 98621 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block98877 : valid 98877 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block99133 : valid 99133 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block99389 : valid 99389 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block99645 : valid 99645 256 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block99901 : valid 99901 97 :=
  fromCheck (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem interval317size512 : valid 317 512 := join (a := 256) (b := 256) block317 block573

private theorem interval1size828 : valid 1 828 := join (a := 316) (b := 512) block1 interval317size512

private theorem interval1085size512 : valid 1085 512 := join (a := 256) (b := 256) block1085 block1341

private theorem interval829size768 : valid 829 768 := join (a := 256) (b := 512) block829 interval1085size512

private theorem interval1size1596 : valid 1 1596 := join (a := 828) (b := 768) interval1size828 interval829size768

private theorem interval1853size512 : valid 1853 512 := join (a := 256) (b := 256) block1853 block2109

private theorem interval1597size768 : valid 1597 768 := join (a := 256) (b := 512) block1597 interval1853size512

private theorem interval2621size512 : valid 2621 512 := join (a := 256) (b := 256) block2621 block2877

private theorem interval2365size768 : valid 2365 768 := join (a := 256) (b := 512) block2365 interval2621size512

private theorem interval1597size1536 : valid 1597 1536 := join (a := 768) (b := 768) interval1597size768 interval2365size768

private theorem interval1size3132 : valid 1 3132 := join (a := 1596) (b := 1536) interval1size1596 interval1597size1536

private theorem interval3389size512 : valid 3389 512 := join (a := 256) (b := 256) block3389 block3645

private theorem interval3133size768 : valid 3133 768 := join (a := 256) (b := 512) block3133 interval3389size512

private theorem interval4157size512 : valid 4157 512 := join (a := 256) (b := 256) block4157 block4413

private theorem interval3901size768 : valid 3901 768 := join (a := 256) (b := 512) block3901 interval4157size512

private theorem interval3133size1536 : valid 3133 1536 := join (a := 768) (b := 768) interval3133size768 interval3901size768

private theorem interval4925size512 : valid 4925 512 := join (a := 256) (b := 256) block4925 block5181

private theorem interval4669size768 : valid 4669 768 := join (a := 256) (b := 512) block4669 interval4925size512

private theorem interval5693size512 : valid 5693 512 := join (a := 256) (b := 256) block5693 block5949

private theorem interval5437size768 : valid 5437 768 := join (a := 256) (b := 512) block5437 interval5693size512

private theorem interval4669size1536 : valid 4669 1536 := join (a := 768) (b := 768) interval4669size768 interval5437size768

private theorem interval3133size3072 : valid 3133 3072 := join (a := 1536) (b := 1536) interval3133size1536 interval4669size1536

private theorem interval1size6204 : valid 1 6204 := join (a := 3132) (b := 3072) interval1size3132 interval3133size3072

private theorem interval6461size512 : valid 6461 512 := join (a := 256) (b := 256) block6461 block6717

private theorem interval6205size768 : valid 6205 768 := join (a := 256) (b := 512) block6205 interval6461size512

private theorem interval7229size512 : valid 7229 512 := join (a := 256) (b := 256) block7229 block7485

private theorem interval6973size768 : valid 6973 768 := join (a := 256) (b := 512) block6973 interval7229size512

private theorem interval6205size1536 : valid 6205 1536 := join (a := 768) (b := 768) interval6205size768 interval6973size768

private theorem interval7997size512 : valid 7997 512 := join (a := 256) (b := 256) block7997 block8253

private theorem interval7741size768 : valid 7741 768 := join (a := 256) (b := 512) block7741 interval7997size512

private theorem interval8765size512 : valid 8765 512 := join (a := 256) (b := 256) block8765 block9021

private theorem interval8509size768 : valid 8509 768 := join (a := 256) (b := 512) block8509 interval8765size512

private theorem interval7741size1536 : valid 7741 1536 := join (a := 768) (b := 768) interval7741size768 interval8509size768

private theorem interval6205size3072 : valid 6205 3072 := join (a := 1536) (b := 1536) interval6205size1536 interval7741size1536

private theorem interval9533size512 : valid 9533 512 := join (a := 256) (b := 256) block9533 block9789

private theorem interval9277size768 : valid 9277 768 := join (a := 256) (b := 512) block9277 interval9533size512

private theorem interval10301size512 : valid 10301 512 := join (a := 256) (b := 256) block10301 block10557

private theorem interval10045size768 : valid 10045 768 := join (a := 256) (b := 512) block10045 interval10301size512

private theorem interval9277size1536 : valid 9277 1536 := join (a := 768) (b := 768) interval9277size768 interval10045size768

private theorem interval11069size512 : valid 11069 512 := join (a := 256) (b := 256) block11069 block11325

private theorem interval10813size768 : valid 10813 768 := join (a := 256) (b := 512) block10813 interval11069size512

private theorem interval11837size512 : valid 11837 512 := join (a := 256) (b := 256) block11837 block12093

private theorem interval11581size768 : valid 11581 768 := join (a := 256) (b := 512) block11581 interval11837size512

private theorem interval10813size1536 : valid 10813 1536 := join (a := 768) (b := 768) interval10813size768 interval11581size768

private theorem interval9277size3072 : valid 9277 3072 := join (a := 1536) (b := 1536) interval9277size1536 interval10813size1536

private theorem interval6205size6144 : valid 6205 6144 := join (a := 3072) (b := 3072) interval6205size3072 interval9277size3072

private theorem interval1size12348 : valid 1 12348 := join (a := 6204) (b := 6144) interval1size6204 interval6205size6144

private theorem interval12605size512 : valid 12605 512 := join (a := 256) (b := 256) block12605 block12861

private theorem interval12349size768 : valid 12349 768 := join (a := 256) (b := 512) block12349 interval12605size512

private theorem interval13373size512 : valid 13373 512 := join (a := 256) (b := 256) block13373 block13629

private theorem interval13117size768 : valid 13117 768 := join (a := 256) (b := 512) block13117 interval13373size512

private theorem interval12349size1536 : valid 12349 1536 := join (a := 768) (b := 768) interval12349size768 interval13117size768

private theorem interval14141size512 : valid 14141 512 := join (a := 256) (b := 256) block14141 block14397

private theorem interval13885size768 : valid 13885 768 := join (a := 256) (b := 512) block13885 interval14141size512

private theorem interval14909size512 : valid 14909 512 := join (a := 256) (b := 256) block14909 block15165

private theorem interval14653size768 : valid 14653 768 := join (a := 256) (b := 512) block14653 interval14909size512

private theorem interval13885size1536 : valid 13885 1536 := join (a := 768) (b := 768) interval13885size768 interval14653size768

private theorem interval12349size3072 : valid 12349 3072 := join (a := 1536) (b := 1536) interval12349size1536 interval13885size1536

private theorem interval15677size512 : valid 15677 512 := join (a := 256) (b := 256) block15677 block15933

private theorem interval15421size768 : valid 15421 768 := join (a := 256) (b := 512) block15421 interval15677size512

private theorem interval16445size512 : valid 16445 512 := join (a := 256) (b := 256) block16445 block16701

private theorem interval16189size768 : valid 16189 768 := join (a := 256) (b := 512) block16189 interval16445size512

private theorem interval15421size1536 : valid 15421 1536 := join (a := 768) (b := 768) interval15421size768 interval16189size768

private theorem interval17213size512 : valid 17213 512 := join (a := 256) (b := 256) block17213 block17469

private theorem interval16957size768 : valid 16957 768 := join (a := 256) (b := 512) block16957 interval17213size512

private theorem interval17981size512 : valid 17981 512 := join (a := 256) (b := 256) block17981 block18237

private theorem interval17725size768 : valid 17725 768 := join (a := 256) (b := 512) block17725 interval17981size512

private theorem interval16957size1536 : valid 16957 1536 := join (a := 768) (b := 768) interval16957size768 interval17725size768

private theorem interval15421size3072 : valid 15421 3072 := join (a := 1536) (b := 1536) interval15421size1536 interval16957size1536

private theorem interval12349size6144 : valid 12349 6144 := join (a := 3072) (b := 3072) interval12349size3072 interval15421size3072

private theorem interval18749size512 : valid 18749 512 := join (a := 256) (b := 256) block18749 block19005

private theorem interval18493size768 : valid 18493 768 := join (a := 256) (b := 512) block18493 interval18749size512

private theorem interval19517size512 : valid 19517 512 := join (a := 256) (b := 256) block19517 block19773

private theorem interval19261size768 : valid 19261 768 := join (a := 256) (b := 512) block19261 interval19517size512

private theorem interval18493size1536 : valid 18493 1536 := join (a := 768) (b := 768) interval18493size768 interval19261size768

private theorem interval20285size512 : valid 20285 512 := join (a := 256) (b := 256) block20285 block20541

private theorem interval20029size768 : valid 20029 768 := join (a := 256) (b := 512) block20029 interval20285size512

private theorem interval21053size512 : valid 21053 512 := join (a := 256) (b := 256) block21053 block21309

private theorem interval20797size768 : valid 20797 768 := join (a := 256) (b := 512) block20797 interval21053size512

private theorem interval20029size1536 : valid 20029 1536 := join (a := 768) (b := 768) interval20029size768 interval20797size768

private theorem interval18493size3072 : valid 18493 3072 := join (a := 1536) (b := 1536) interval18493size1536 interval20029size1536

private theorem interval21821size512 : valid 21821 512 := join (a := 256) (b := 256) block21821 block22077

private theorem interval21565size768 : valid 21565 768 := join (a := 256) (b := 512) block21565 interval21821size512

private theorem interval22589size512 : valid 22589 512 := join (a := 256) (b := 256) block22589 block22845

private theorem interval22333size768 : valid 22333 768 := join (a := 256) (b := 512) block22333 interval22589size512

private theorem interval21565size1536 : valid 21565 1536 := join (a := 768) (b := 768) interval21565size768 interval22333size768

private theorem interval23357size512 : valid 23357 512 := join (a := 256) (b := 256) block23357 block23613

private theorem interval23101size768 : valid 23101 768 := join (a := 256) (b := 512) block23101 interval23357size512

private theorem interval23869size512 : valid 23869 512 := join (a := 256) (b := 256) block23869 block24125

private theorem interval24381size512 : valid 24381 512 := join (a := 256) (b := 256) block24381 block24637

private theorem interval23869size1024 : valid 23869 1024 := join (a := 512) (b := 512) interval23869size512 interval24381size512

private theorem interval23101size1792 : valid 23101 1792 := join (a := 768) (b := 1024) interval23101size768 interval23869size1024

private theorem interval21565size3328 : valid 21565 3328 := join (a := 1536) (b := 1792) interval21565size1536 interval23101size1792

private theorem interval18493size6400 : valid 18493 6400 := join (a := 3072) (b := 3328) interval18493size3072 interval21565size3328

private theorem interval12349size12544 : valid 12349 12544 := join (a := 6144) (b := 6400) interval12349size6144 interval18493size6400

private theorem interval1size24892 : valid 1 24892 := join (a := 12348) (b := 12544) interval1size12348 interval12349size12544

private theorem interval25149size512 : valid 25149 512 := join (a := 256) (b := 256) block25149 block25405

private theorem interval24893size768 : valid 24893 768 := join (a := 256) (b := 512) block24893 interval25149size512

private theorem interval25917size512 : valid 25917 512 := join (a := 256) (b := 256) block25917 block26173

private theorem interval25661size768 : valid 25661 768 := join (a := 256) (b := 512) block25661 interval25917size512

private theorem interval24893size1536 : valid 24893 1536 := join (a := 768) (b := 768) interval24893size768 interval25661size768

private theorem interval26685size512 : valid 26685 512 := join (a := 256) (b := 256) block26685 block26941

private theorem interval26429size768 : valid 26429 768 := join (a := 256) (b := 512) block26429 interval26685size512

private theorem interval27453size512 : valid 27453 512 := join (a := 256) (b := 256) block27453 block27709

private theorem interval27197size768 : valid 27197 768 := join (a := 256) (b := 512) block27197 interval27453size512

private theorem interval26429size1536 : valid 26429 1536 := join (a := 768) (b := 768) interval26429size768 interval27197size768

private theorem interval24893size3072 : valid 24893 3072 := join (a := 1536) (b := 1536) interval24893size1536 interval26429size1536

private theorem interval28221size512 : valid 28221 512 := join (a := 256) (b := 256) block28221 block28477

private theorem interval27965size768 : valid 27965 768 := join (a := 256) (b := 512) block27965 interval28221size512

private theorem interval28989size512 : valid 28989 512 := join (a := 256) (b := 256) block28989 block29245

private theorem interval28733size768 : valid 28733 768 := join (a := 256) (b := 512) block28733 interval28989size512

private theorem interval27965size1536 : valid 27965 1536 := join (a := 768) (b := 768) interval27965size768 interval28733size768

private theorem interval29757size512 : valid 29757 512 := join (a := 256) (b := 256) block29757 block30013

private theorem interval29501size768 : valid 29501 768 := join (a := 256) (b := 512) block29501 interval29757size512

private theorem interval30525size512 : valid 30525 512 := join (a := 256) (b := 256) block30525 block30781

private theorem interval30269size768 : valid 30269 768 := join (a := 256) (b := 512) block30269 interval30525size512

private theorem interval29501size1536 : valid 29501 1536 := join (a := 768) (b := 768) interval29501size768 interval30269size768

private theorem interval27965size3072 : valid 27965 3072 := join (a := 1536) (b := 1536) interval27965size1536 interval29501size1536

private theorem interval24893size6144 : valid 24893 6144 := join (a := 3072) (b := 3072) interval24893size3072 interval27965size3072

private theorem interval31293size512 : valid 31293 512 := join (a := 256) (b := 256) block31293 block31549

private theorem interval31037size768 : valid 31037 768 := join (a := 256) (b := 512) block31037 interval31293size512

private theorem interval32061size512 : valid 32061 512 := join (a := 256) (b := 256) block32061 block32317

private theorem interval31805size768 : valid 31805 768 := join (a := 256) (b := 512) block31805 interval32061size512

private theorem interval31037size1536 : valid 31037 1536 := join (a := 768) (b := 768) interval31037size768 interval31805size768

private theorem interval32829size512 : valid 32829 512 := join (a := 256) (b := 256) block32829 block33085

private theorem interval32573size768 : valid 32573 768 := join (a := 256) (b := 512) block32573 interval32829size512

private theorem interval33597size512 : valid 33597 512 := join (a := 256) (b := 256) block33597 block33853

private theorem interval33341size768 : valid 33341 768 := join (a := 256) (b := 512) block33341 interval33597size512

private theorem interval32573size1536 : valid 32573 1536 := join (a := 768) (b := 768) interval32573size768 interval33341size768

private theorem interval31037size3072 : valid 31037 3072 := join (a := 1536) (b := 1536) interval31037size1536 interval32573size1536

private theorem interval34365size512 : valid 34365 512 := join (a := 256) (b := 256) block34365 block34621

private theorem interval34109size768 : valid 34109 768 := join (a := 256) (b := 512) block34109 interval34365size512

private theorem interval35133size512 : valid 35133 512 := join (a := 256) (b := 256) block35133 block35389

private theorem interval34877size768 : valid 34877 768 := join (a := 256) (b := 512) block34877 interval35133size512

private theorem interval34109size1536 : valid 34109 1536 := join (a := 768) (b := 768) interval34109size768 interval34877size768

private theorem interval35901size512 : valid 35901 512 := join (a := 256) (b := 256) block35901 block36157

private theorem interval35645size768 : valid 35645 768 := join (a := 256) (b := 512) block35645 interval35901size512

private theorem interval36413size512 : valid 36413 512 := join (a := 256) (b := 256) block36413 block36669

private theorem interval36925size512 : valid 36925 512 := join (a := 256) (b := 256) block36925 block37181

private theorem interval36413size1024 : valid 36413 1024 := join (a := 512) (b := 512) interval36413size512 interval36925size512

private theorem interval35645size1792 : valid 35645 1792 := join (a := 768) (b := 1024) interval35645size768 interval36413size1024

private theorem interval34109size3328 : valid 34109 3328 := join (a := 1536) (b := 1792) interval34109size1536 interval35645size1792

private theorem interval31037size6400 : valid 31037 6400 := join (a := 3072) (b := 3328) interval31037size3072 interval34109size3328

private theorem interval24893size12544 : valid 24893 12544 := join (a := 6144) (b := 6400) interval24893size6144 interval31037size6400

private theorem interval37693size512 : valid 37693 512 := join (a := 256) (b := 256) block37693 block37949

private theorem interval37437size768 : valid 37437 768 := join (a := 256) (b := 512) block37437 interval37693size512

private theorem interval38461size512 : valid 38461 512 := join (a := 256) (b := 256) block38461 block38717

private theorem interval38205size768 : valid 38205 768 := join (a := 256) (b := 512) block38205 interval38461size512

private theorem interval37437size1536 : valid 37437 1536 := join (a := 768) (b := 768) interval37437size768 interval38205size768

private theorem interval39229size512 : valid 39229 512 := join (a := 256) (b := 256) block39229 block39485

private theorem interval38973size768 : valid 38973 768 := join (a := 256) (b := 512) block38973 interval39229size512

private theorem interval39997size512 : valid 39997 512 := join (a := 256) (b := 256) block39997 block40253

private theorem interval39741size768 : valid 39741 768 := join (a := 256) (b := 512) block39741 interval39997size512

private theorem interval38973size1536 : valid 38973 1536 := join (a := 768) (b := 768) interval38973size768 interval39741size768

private theorem interval37437size3072 : valid 37437 3072 := join (a := 1536) (b := 1536) interval37437size1536 interval38973size1536

private theorem interval40765size512 : valid 40765 512 := join (a := 256) (b := 256) block40765 block41021

private theorem interval40509size768 : valid 40509 768 := join (a := 256) (b := 512) block40509 interval40765size512

private theorem interval41533size512 : valid 41533 512 := join (a := 256) (b := 256) block41533 block41789

private theorem interval41277size768 : valid 41277 768 := join (a := 256) (b := 512) block41277 interval41533size512

private theorem interval40509size1536 : valid 40509 1536 := join (a := 768) (b := 768) interval40509size768 interval41277size768

private theorem interval42301size512 : valid 42301 512 := join (a := 256) (b := 256) block42301 block42557

private theorem interval42045size768 : valid 42045 768 := join (a := 256) (b := 512) block42045 interval42301size512

private theorem interval43069size512 : valid 43069 512 := join (a := 256) (b := 256) block43069 block43325

private theorem interval42813size768 : valid 42813 768 := join (a := 256) (b := 512) block42813 interval43069size512

private theorem interval42045size1536 : valid 42045 1536 := join (a := 768) (b := 768) interval42045size768 interval42813size768

private theorem interval40509size3072 : valid 40509 3072 := join (a := 1536) (b := 1536) interval40509size1536 interval42045size1536

private theorem interval37437size6144 : valid 37437 6144 := join (a := 3072) (b := 3072) interval37437size3072 interval40509size3072

private theorem interval43837size512 : valid 43837 512 := join (a := 256) (b := 256) block43837 block44093

private theorem interval43581size768 : valid 43581 768 := join (a := 256) (b := 512) block43581 interval43837size512

private theorem interval44605size512 : valid 44605 512 := join (a := 256) (b := 256) block44605 block44861

private theorem interval44349size768 : valid 44349 768 := join (a := 256) (b := 512) block44349 interval44605size512

private theorem interval43581size1536 : valid 43581 1536 := join (a := 768) (b := 768) interval43581size768 interval44349size768

private theorem interval45373size512 : valid 45373 512 := join (a := 256) (b := 256) block45373 block45629

private theorem interval45117size768 : valid 45117 768 := join (a := 256) (b := 512) block45117 interval45373size512

private theorem interval46141size512 : valid 46141 512 := join (a := 256) (b := 256) block46141 block46397

private theorem interval45885size768 : valid 45885 768 := join (a := 256) (b := 512) block45885 interval46141size512

private theorem interval45117size1536 : valid 45117 1536 := join (a := 768) (b := 768) interval45117size768 interval45885size768

private theorem interval43581size3072 : valid 43581 3072 := join (a := 1536) (b := 1536) interval43581size1536 interval45117size1536

private theorem interval46909size512 : valid 46909 512 := join (a := 256) (b := 256) block46909 block47165

private theorem interval46653size768 : valid 46653 768 := join (a := 256) (b := 512) block46653 interval46909size512

private theorem interval47677size512 : valid 47677 512 := join (a := 256) (b := 256) block47677 block47933

private theorem interval47421size768 : valid 47421 768 := join (a := 256) (b := 512) block47421 interval47677size512

private theorem interval46653size1536 : valid 46653 1536 := join (a := 768) (b := 768) interval46653size768 interval47421size768

private theorem interval48445size512 : valid 48445 512 := join (a := 256) (b := 256) block48445 block48701

private theorem interval48189size768 : valid 48189 768 := join (a := 256) (b := 512) block48189 interval48445size512

private theorem interval48957size512 : valid 48957 512 := join (a := 256) (b := 256) block48957 block49213

private theorem interval49469size512 : valid 49469 512 := join (a := 256) (b := 256) block49469 block49725

private theorem interval48957size1024 : valid 48957 1024 := join (a := 512) (b := 512) interval48957size512 interval49469size512

private theorem interval48189size1792 : valid 48189 1792 := join (a := 768) (b := 1024) interval48189size768 interval48957size1024

private theorem interval46653size3328 : valid 46653 3328 := join (a := 1536) (b := 1792) interval46653size1536 interval48189size1792

private theorem interval43581size6400 : valid 43581 6400 := join (a := 3072) (b := 3328) interval43581size3072 interval46653size3328

private theorem interval37437size12544 : valid 37437 12544 := join (a := 6144) (b := 6400) interval37437size6144 interval43581size6400

private theorem interval24893size25088 : valid 24893 25088 := join (a := 12544) (b := 12544) interval24893size12544 interval37437size12544

private theorem interval1size49980 : valid 1 49980 := join (a := 24892) (b := 25088) interval1size24892 interval24893size25088

private theorem interval50237size512 : valid 50237 512 := join (a := 256) (b := 256) block50237 block50493

private theorem interval49981size768 : valid 49981 768 := join (a := 256) (b := 512) block49981 interval50237size512

private theorem interval51005size512 : valid 51005 512 := join (a := 256) (b := 256) block51005 block51261

private theorem interval50749size768 : valid 50749 768 := join (a := 256) (b := 512) block50749 interval51005size512

private theorem interval49981size1536 : valid 49981 1536 := join (a := 768) (b := 768) interval49981size768 interval50749size768

private theorem interval51773size512 : valid 51773 512 := join (a := 256) (b := 256) block51773 block52029

private theorem interval51517size768 : valid 51517 768 := join (a := 256) (b := 512) block51517 interval51773size512

private theorem interval52541size512 : valid 52541 512 := join (a := 256) (b := 256) block52541 block52797

private theorem interval52285size768 : valid 52285 768 := join (a := 256) (b := 512) block52285 interval52541size512

private theorem interval51517size1536 : valid 51517 1536 := join (a := 768) (b := 768) interval51517size768 interval52285size768

private theorem interval49981size3072 : valid 49981 3072 := join (a := 1536) (b := 1536) interval49981size1536 interval51517size1536

private theorem interval53309size512 : valid 53309 512 := join (a := 256) (b := 256) block53309 block53565

private theorem interval53053size768 : valid 53053 768 := join (a := 256) (b := 512) block53053 interval53309size512

private theorem interval54077size512 : valid 54077 512 := join (a := 256) (b := 256) block54077 block54333

private theorem interval53821size768 : valid 53821 768 := join (a := 256) (b := 512) block53821 interval54077size512

private theorem interval53053size1536 : valid 53053 1536 := join (a := 768) (b := 768) interval53053size768 interval53821size768

private theorem interval54845size512 : valid 54845 512 := join (a := 256) (b := 256) block54845 block55101

private theorem interval54589size768 : valid 54589 768 := join (a := 256) (b := 512) block54589 interval54845size512

private theorem interval55613size512 : valid 55613 512 := join (a := 256) (b := 256) block55613 block55869

private theorem interval55357size768 : valid 55357 768 := join (a := 256) (b := 512) block55357 interval55613size512

private theorem interval54589size1536 : valid 54589 1536 := join (a := 768) (b := 768) interval54589size768 interval55357size768

private theorem interval53053size3072 : valid 53053 3072 := join (a := 1536) (b := 1536) interval53053size1536 interval54589size1536

private theorem interval49981size6144 : valid 49981 6144 := join (a := 3072) (b := 3072) interval49981size3072 interval53053size3072

private theorem interval56381size512 : valid 56381 512 := join (a := 256) (b := 256) block56381 block56637

private theorem interval56125size768 : valid 56125 768 := join (a := 256) (b := 512) block56125 interval56381size512

private theorem interval57149size512 : valid 57149 512 := join (a := 256) (b := 256) block57149 block57405

private theorem interval56893size768 : valid 56893 768 := join (a := 256) (b := 512) block56893 interval57149size512

private theorem interval56125size1536 : valid 56125 1536 := join (a := 768) (b := 768) interval56125size768 interval56893size768

private theorem interval57917size512 : valid 57917 512 := join (a := 256) (b := 256) block57917 block58173

private theorem interval57661size768 : valid 57661 768 := join (a := 256) (b := 512) block57661 interval57917size512

private theorem interval58685size512 : valid 58685 512 := join (a := 256) (b := 256) block58685 block58941

private theorem interval58429size768 : valid 58429 768 := join (a := 256) (b := 512) block58429 interval58685size512

private theorem interval57661size1536 : valid 57661 1536 := join (a := 768) (b := 768) interval57661size768 interval58429size768

private theorem interval56125size3072 : valid 56125 3072 := join (a := 1536) (b := 1536) interval56125size1536 interval57661size1536

private theorem interval59453size512 : valid 59453 512 := join (a := 256) (b := 256) block59453 block59709

private theorem interval59197size768 : valid 59197 768 := join (a := 256) (b := 512) block59197 interval59453size512

private theorem interval60221size512 : valid 60221 512 := join (a := 256) (b := 256) block60221 block60477

private theorem interval59965size768 : valid 59965 768 := join (a := 256) (b := 512) block59965 interval60221size512

private theorem interval59197size1536 : valid 59197 1536 := join (a := 768) (b := 768) interval59197size768 interval59965size768

private theorem interval60989size512 : valid 60989 512 := join (a := 256) (b := 256) block60989 block61245

private theorem interval60733size768 : valid 60733 768 := join (a := 256) (b := 512) block60733 interval60989size512

private theorem interval61501size512 : valid 61501 512 := join (a := 256) (b := 256) block61501 block61757

private theorem interval62013size512 : valid 62013 512 := join (a := 256) (b := 256) block62013 block62269

private theorem interval61501size1024 : valid 61501 1024 := join (a := 512) (b := 512) interval61501size512 interval62013size512

private theorem interval60733size1792 : valid 60733 1792 := join (a := 768) (b := 1024) interval60733size768 interval61501size1024

private theorem interval59197size3328 : valid 59197 3328 := join (a := 1536) (b := 1792) interval59197size1536 interval60733size1792

private theorem interval56125size6400 : valid 56125 6400 := join (a := 3072) (b := 3328) interval56125size3072 interval59197size3328

private theorem interval49981size12544 : valid 49981 12544 := join (a := 6144) (b := 6400) interval49981size6144 interval56125size6400

private theorem interval62781size512 : valid 62781 512 := join (a := 256) (b := 256) block62781 block63037

private theorem interval62525size768 : valid 62525 768 := join (a := 256) (b := 512) block62525 interval62781size512

private theorem interval63549size512 : valid 63549 512 := join (a := 256) (b := 256) block63549 block63805

private theorem interval63293size768 : valid 63293 768 := join (a := 256) (b := 512) block63293 interval63549size512

private theorem interval62525size1536 : valid 62525 1536 := join (a := 768) (b := 768) interval62525size768 interval63293size768

private theorem interval64317size512 : valid 64317 512 := join (a := 256) (b := 256) block64317 block64573

private theorem interval64061size768 : valid 64061 768 := join (a := 256) (b := 512) block64061 interval64317size512

private theorem interval65085size512 : valid 65085 512 := join (a := 256) (b := 256) block65085 block65341

private theorem interval64829size768 : valid 64829 768 := join (a := 256) (b := 512) block64829 interval65085size512

private theorem interval64061size1536 : valid 64061 1536 := join (a := 768) (b := 768) interval64061size768 interval64829size768

private theorem interval62525size3072 : valid 62525 3072 := join (a := 1536) (b := 1536) interval62525size1536 interval64061size1536

private theorem interval65853size512 : valid 65853 512 := join (a := 256) (b := 256) block65853 block66109

private theorem interval65597size768 : valid 65597 768 := join (a := 256) (b := 512) block65597 interval65853size512

private theorem interval66621size512 : valid 66621 512 := join (a := 256) (b := 256) block66621 block66877

private theorem interval66365size768 : valid 66365 768 := join (a := 256) (b := 512) block66365 interval66621size512

private theorem interval65597size1536 : valid 65597 1536 := join (a := 768) (b := 768) interval65597size768 interval66365size768

private theorem interval67389size512 : valid 67389 512 := join (a := 256) (b := 256) block67389 block67645

private theorem interval67133size768 : valid 67133 768 := join (a := 256) (b := 512) block67133 interval67389size512

private theorem interval68157size512 : valid 68157 512 := join (a := 256) (b := 256) block68157 block68413

private theorem interval67901size768 : valid 67901 768 := join (a := 256) (b := 512) block67901 interval68157size512

private theorem interval67133size1536 : valid 67133 1536 := join (a := 768) (b := 768) interval67133size768 interval67901size768

private theorem interval65597size3072 : valid 65597 3072 := join (a := 1536) (b := 1536) interval65597size1536 interval67133size1536

private theorem interval62525size6144 : valid 62525 6144 := join (a := 3072) (b := 3072) interval62525size3072 interval65597size3072

private theorem interval68925size512 : valid 68925 512 := join (a := 256) (b := 256) block68925 block69181

private theorem interval68669size768 : valid 68669 768 := join (a := 256) (b := 512) block68669 interval68925size512

private theorem interval69693size512 : valid 69693 512 := join (a := 256) (b := 256) block69693 block69949

private theorem interval69437size768 : valid 69437 768 := join (a := 256) (b := 512) block69437 interval69693size512

private theorem interval68669size1536 : valid 68669 1536 := join (a := 768) (b := 768) interval68669size768 interval69437size768

private theorem interval70461size512 : valid 70461 512 := join (a := 256) (b := 256) block70461 block70717

private theorem interval70205size768 : valid 70205 768 := join (a := 256) (b := 512) block70205 interval70461size512

private theorem interval71229size512 : valid 71229 512 := join (a := 256) (b := 256) block71229 block71485

private theorem interval70973size768 : valid 70973 768 := join (a := 256) (b := 512) block70973 interval71229size512

private theorem interval70205size1536 : valid 70205 1536 := join (a := 768) (b := 768) interval70205size768 interval70973size768

private theorem interval68669size3072 : valid 68669 3072 := join (a := 1536) (b := 1536) interval68669size1536 interval70205size1536

private theorem interval71997size512 : valid 71997 512 := join (a := 256) (b := 256) block71997 block72253

private theorem interval71741size768 : valid 71741 768 := join (a := 256) (b := 512) block71741 interval71997size512

private theorem interval72765size512 : valid 72765 512 := join (a := 256) (b := 256) block72765 block73021

private theorem interval72509size768 : valid 72509 768 := join (a := 256) (b := 512) block72509 interval72765size512

private theorem interval71741size1536 : valid 71741 1536 := join (a := 768) (b := 768) interval71741size768 interval72509size768

private theorem interval73533size512 : valid 73533 512 := join (a := 256) (b := 256) block73533 block73789

private theorem interval73277size768 : valid 73277 768 := join (a := 256) (b := 512) block73277 interval73533size512

private theorem interval74045size512 : valid 74045 512 := join (a := 256) (b := 256) block74045 block74301

private theorem interval74557size512 : valid 74557 512 := join (a := 256) (b := 256) block74557 block74813

private theorem interval74045size1024 : valid 74045 1024 := join (a := 512) (b := 512) interval74045size512 interval74557size512

private theorem interval73277size1792 : valid 73277 1792 := join (a := 768) (b := 1024) interval73277size768 interval74045size1024

private theorem interval71741size3328 : valid 71741 3328 := join (a := 1536) (b := 1792) interval71741size1536 interval73277size1792

private theorem interval68669size6400 : valid 68669 6400 := join (a := 3072) (b := 3328) interval68669size3072 interval71741size3328

private theorem interval62525size12544 : valid 62525 12544 := join (a := 6144) (b := 6400) interval62525size6144 interval68669size6400

private theorem interval49981size25088 : valid 49981 25088 := join (a := 12544) (b := 12544) interval49981size12544 interval62525size12544

private theorem interval75325size512 : valid 75325 512 := join (a := 256) (b := 256) block75325 block75581

private theorem interval75069size768 : valid 75069 768 := join (a := 256) (b := 512) block75069 interval75325size512

private theorem interval76093size512 : valid 76093 512 := join (a := 256) (b := 256) block76093 block76349

private theorem interval75837size768 : valid 75837 768 := join (a := 256) (b := 512) block75837 interval76093size512

private theorem interval75069size1536 : valid 75069 1536 := join (a := 768) (b := 768) interval75069size768 interval75837size768

private theorem interval76861size512 : valid 76861 512 := join (a := 256) (b := 256) block76861 block77117

private theorem interval76605size768 : valid 76605 768 := join (a := 256) (b := 512) block76605 interval76861size512

private theorem interval77629size512 : valid 77629 512 := join (a := 256) (b := 256) block77629 block77885

private theorem interval77373size768 : valid 77373 768 := join (a := 256) (b := 512) block77373 interval77629size512

private theorem interval76605size1536 : valid 76605 1536 := join (a := 768) (b := 768) interval76605size768 interval77373size768

private theorem interval75069size3072 : valid 75069 3072 := join (a := 1536) (b := 1536) interval75069size1536 interval76605size1536

private theorem interval78397size512 : valid 78397 512 := join (a := 256) (b := 256) block78397 block78653

private theorem interval78141size768 : valid 78141 768 := join (a := 256) (b := 512) block78141 interval78397size512

private theorem interval79165size512 : valid 79165 512 := join (a := 256) (b := 256) block79165 block79421

private theorem interval78909size768 : valid 78909 768 := join (a := 256) (b := 512) block78909 interval79165size512

private theorem interval78141size1536 : valid 78141 1536 := join (a := 768) (b := 768) interval78141size768 interval78909size768

private theorem interval79933size512 : valid 79933 512 := join (a := 256) (b := 256) block79933 block80189

private theorem interval79677size768 : valid 79677 768 := join (a := 256) (b := 512) block79677 interval79933size512

private theorem interval80701size512 : valid 80701 512 := join (a := 256) (b := 256) block80701 block80957

private theorem interval80445size768 : valid 80445 768 := join (a := 256) (b := 512) block80445 interval80701size512

private theorem interval79677size1536 : valid 79677 1536 := join (a := 768) (b := 768) interval79677size768 interval80445size768

private theorem interval78141size3072 : valid 78141 3072 := join (a := 1536) (b := 1536) interval78141size1536 interval79677size1536

private theorem interval75069size6144 : valid 75069 6144 := join (a := 3072) (b := 3072) interval75069size3072 interval78141size3072

private theorem interval81469size512 : valid 81469 512 := join (a := 256) (b := 256) block81469 block81725

private theorem interval81213size768 : valid 81213 768 := join (a := 256) (b := 512) block81213 interval81469size512

private theorem interval82237size512 : valid 82237 512 := join (a := 256) (b := 256) block82237 block82493

private theorem interval81981size768 : valid 81981 768 := join (a := 256) (b := 512) block81981 interval82237size512

private theorem interval81213size1536 : valid 81213 1536 := join (a := 768) (b := 768) interval81213size768 interval81981size768

private theorem interval83005size512 : valid 83005 512 := join (a := 256) (b := 256) block83005 block83261

private theorem interval82749size768 : valid 82749 768 := join (a := 256) (b := 512) block82749 interval83005size512

private theorem interval83773size512 : valid 83773 512 := join (a := 256) (b := 256) block83773 block84029

private theorem interval83517size768 : valid 83517 768 := join (a := 256) (b := 512) block83517 interval83773size512

private theorem interval82749size1536 : valid 82749 1536 := join (a := 768) (b := 768) interval82749size768 interval83517size768

private theorem interval81213size3072 : valid 81213 3072 := join (a := 1536) (b := 1536) interval81213size1536 interval82749size1536

private theorem interval84541size512 : valid 84541 512 := join (a := 256) (b := 256) block84541 block84797

private theorem interval84285size768 : valid 84285 768 := join (a := 256) (b := 512) block84285 interval84541size512

private theorem interval85309size512 : valid 85309 512 := join (a := 256) (b := 256) block85309 block85565

private theorem interval85053size768 : valid 85053 768 := join (a := 256) (b := 512) block85053 interval85309size512

private theorem interval84285size1536 : valid 84285 1536 := join (a := 768) (b := 768) interval84285size768 interval85053size768

private theorem interval86077size512 : valid 86077 512 := join (a := 256) (b := 256) block86077 block86333

private theorem interval85821size768 : valid 85821 768 := join (a := 256) (b := 512) block85821 interval86077size512

private theorem interval86589size512 : valid 86589 512 := join (a := 256) (b := 256) block86589 block86845

private theorem interval87101size512 : valid 87101 512 := join (a := 256) (b := 256) block87101 block87357

private theorem interval86589size1024 : valid 86589 1024 := join (a := 512) (b := 512) interval86589size512 interval87101size512

private theorem interval85821size1792 : valid 85821 1792 := join (a := 768) (b := 1024) interval85821size768 interval86589size1024

private theorem interval84285size3328 : valid 84285 3328 := join (a := 1536) (b := 1792) interval84285size1536 interval85821size1792

private theorem interval81213size6400 : valid 81213 6400 := join (a := 3072) (b := 3328) interval81213size3072 interval84285size3328

private theorem interval75069size12544 : valid 75069 12544 := join (a := 6144) (b := 6400) interval75069size6144 interval81213size6400

private theorem interval87869size512 : valid 87869 512 := join (a := 256) (b := 256) block87869 block88125

private theorem interval87613size768 : valid 87613 768 := join (a := 256) (b := 512) block87613 interval87869size512

private theorem interval88637size512 : valid 88637 512 := join (a := 256) (b := 256) block88637 block88893

private theorem interval88381size768 : valid 88381 768 := join (a := 256) (b := 512) block88381 interval88637size512

private theorem interval87613size1536 : valid 87613 1536 := join (a := 768) (b := 768) interval87613size768 interval88381size768

private theorem interval89405size512 : valid 89405 512 := join (a := 256) (b := 256) block89405 block89661

private theorem interval89149size768 : valid 89149 768 := join (a := 256) (b := 512) block89149 interval89405size512

private theorem interval90173size512 : valid 90173 512 := join (a := 256) (b := 256) block90173 block90429

private theorem interval89917size768 : valid 89917 768 := join (a := 256) (b := 512) block89917 interval90173size512

private theorem interval89149size1536 : valid 89149 1536 := join (a := 768) (b := 768) interval89149size768 interval89917size768

private theorem interval87613size3072 : valid 87613 3072 := join (a := 1536) (b := 1536) interval87613size1536 interval89149size1536

private theorem interval90941size512 : valid 90941 512 := join (a := 256) (b := 256) block90941 block91197

private theorem interval90685size768 : valid 90685 768 := join (a := 256) (b := 512) block90685 interval90941size512

private theorem interval91709size512 : valid 91709 512 := join (a := 256) (b := 256) block91709 block91965

private theorem interval91453size768 : valid 91453 768 := join (a := 256) (b := 512) block91453 interval91709size512

private theorem interval90685size1536 : valid 90685 1536 := join (a := 768) (b := 768) interval90685size768 interval91453size768

private theorem interval92477size512 : valid 92477 512 := join (a := 256) (b := 256) block92477 block92733

private theorem interval92221size768 : valid 92221 768 := join (a := 256) (b := 512) block92221 interval92477size512

private theorem interval93245size512 : valid 93245 512 := join (a := 256) (b := 256) block93245 block93501

private theorem interval92989size768 : valid 92989 768 := join (a := 256) (b := 512) block92989 interval93245size512

private theorem interval92221size1536 : valid 92221 1536 := join (a := 768) (b := 768) interval92221size768 interval92989size768

private theorem interval90685size3072 : valid 90685 3072 := join (a := 1536) (b := 1536) interval90685size1536 interval92221size1536

private theorem interval87613size6144 : valid 87613 6144 := join (a := 3072) (b := 3072) interval87613size3072 interval90685size3072

private theorem interval94013size512 : valid 94013 512 := join (a := 256) (b := 256) block94013 block94269

private theorem interval93757size768 : valid 93757 768 := join (a := 256) (b := 512) block93757 interval94013size512

private theorem interval94781size512 : valid 94781 512 := join (a := 256) (b := 256) block94781 block95037

private theorem interval94525size768 : valid 94525 768 := join (a := 256) (b := 512) block94525 interval94781size512

private theorem interval93757size1536 : valid 93757 1536 := join (a := 768) (b := 768) interval93757size768 interval94525size768

private theorem interval95549size512 : valid 95549 512 := join (a := 256) (b := 256) block95549 block95805

private theorem interval95293size768 : valid 95293 768 := join (a := 256) (b := 512) block95293 interval95549size512

private theorem interval96317size512 : valid 96317 512 := join (a := 256) (b := 256) block96317 block96573

private theorem interval96061size768 : valid 96061 768 := join (a := 256) (b := 512) block96061 interval96317size512

private theorem interval95293size1536 : valid 95293 1536 := join (a := 768) (b := 768) interval95293size768 interval96061size768

private theorem interval93757size3072 : valid 93757 3072 := join (a := 1536) (b := 1536) interval93757size1536 interval95293size1536

private theorem interval97085size512 : valid 97085 512 := join (a := 256) (b := 256) block97085 block97341

private theorem interval96829size768 : valid 96829 768 := join (a := 256) (b := 512) block96829 interval97085size512

private theorem interval97853size512 : valid 97853 512 := join (a := 256) (b := 256) block97853 block98109

private theorem interval97597size768 : valid 97597 768 := join (a := 256) (b := 512) block97597 interval97853size512

private theorem interval96829size1536 : valid 96829 1536 := join (a := 768) (b := 768) interval96829size768 interval97597size768

private theorem interval98621size512 : valid 98621 512 := join (a := 256) (b := 256) block98621 block98877

private theorem interval98365size768 : valid 98365 768 := join (a := 256) (b := 512) block98365 interval98621size512

private theorem interval99133size512 : valid 99133 512 := join (a := 256) (b := 256) block99133 block99389

private theorem interval99645size353 : valid 99645 353 := join (a := 256) (b := 97) block99645 block99901

private theorem interval99133size865 : valid 99133 865 := join (a := 512) (b := 353) interval99133size512 interval99645size353

private theorem interval98365size1633 : valid 98365 1633 := join (a := 768) (b := 865) interval98365size768 interval99133size865

private theorem interval96829size3169 : valid 96829 3169 := join (a := 1536) (b := 1633) interval96829size1536 interval98365size1633

private theorem interval93757size6241 : valid 93757 6241 := join (a := 3072) (b := 3169) interval93757size3072 interval96829size3169

private theorem interval87613size12385 : valid 87613 12385 := join (a := 6144) (b := 6241) interval87613size6144 interval93757size6241

private theorem interval75069size24929 : valid 75069 24929 := join (a := 12544) (b := 12385) interval75069size12544 interval87613size12385

private theorem interval49981size50017 : valid 49981 50017 := join (a := 25088) (b := 24929) interval49981size25088 interval75069size24929

private theorem interval1size99997 : valid 1 99997 := join (a := 49980) (b := 50017) interval1size49980 interval49981size50017

theorem at_five_digits : OMA.S_oeis_a093811.recordAt 99998 := by
  refine ⟨by decide, ?_⟩
  intro m hm hlt
  change (∑ d ∈ Nat.divisors m, (Nat.digits 10 d).prod) < (∑ d ∈ Nat.divisors 99998, (Nat.digits 10 d).prod)
  rw [OMA.A093811Packed.score_99998, ← windowScore_eq (by omega : m < 100000)]
  have e := interval1size99997 (m-1) (by omega)
  simpa only [show 1+(m-1) = m by omega] using e

end OMA.A093811Window

theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R1.H1 :=
  OMA.A093811Window.at_five_digits
