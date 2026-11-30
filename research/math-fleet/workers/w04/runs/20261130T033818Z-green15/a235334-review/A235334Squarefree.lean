import OMAStatements.S_oeis_a235334

namespace A235334Review

/-- Two positive complementary pairs determine the quartic parameter. -/
theorem normalize (n : ℕ) (hn : 3 < n)
    (hall : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) :
    ∃ u : ℕ, 2 ≤ u ∧ n + 1 = 4 * u ^ 4 ∧ n = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) := by
  obtain ⟨s, hs⟩ := hall 1 n (by norm_num) (by omega) (one_mul n)
  have hs3 : 3 ≤ s := by nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hnt : n = t * (t + 2) := by nlinarith
  obtain ⟨r, hr⟩ := hall t (t + 2) (by omega) (by omega) hnt.symm
  have hre : Even (r * r) := ⟨t + 1, by omega⟩
  obtain ⟨u, rfl⟩ : Even r := (Nat.even_mul.mp hre).elim id id
  have hu : t + 1 = 2 * u ^ 2 := by nlinarith
  have hu2 : 2 ≤ u := by
    by_contra! h
    have hz : u = 0 ∨ u = 1 := by omega
    rcases hz with h0 | h1 <;> subst u <;> norm_num at hu <;> omega
  refine ⟨u, hu2, ?_, ?_⟩
  · calc
      n + 1 = 1 + n := Nat.add_comm _ _
      _ = (t + 1) * (t + 1) := hs
      _ = 4 * u ^ 4 := by rw [hu]; ring
  · symm
    rw [hnt]
    congr 1 <;> omega

end A235334Review

#check (_root_.A235334Review.normalize :
  ∀ n : ℕ, 3 < n →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) →
    ∃ u : ℕ, 2 ≤ u ∧ n + 1 = 4 * u ^ 4 ∧ n = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1))
#print axioms A235334Review.normalize

namespace A235334Review

/-- Cancelling a prime from a square of the form p(x+y) leaves another factor p. -/
private theorem scaledSquareSum {p x y : ℕ} (hp : p.Prime) (h : IsSquare (p * x + p * y)) :
    p ∣ x + y := by
  obtain ⟨r, hr⟩ := h
  have hrr : p ∣ r * r := ⟨x + y, by rw [← hr]; ring⟩
  obtain ⟨s, hs⟩ := (hp.dvd_mul.mp hrr).elim id id
  refine ⟨s * s, ?_⟩
  apply Nat.mul_left_cancel hp.pos
  calc
    p * (x + y) = r * r := by rw [← hr]; ring
    _ = p * (p * (s * s)) := by rw [hs]; ring

/-- The pairs (3,3m) and (9,m) exclude every positive multiple of nine. -/
private theorem nineImpossible {n : ℕ} (hn : 0 < n)
    (hall : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b))
    (h9 : 3 * 3 ∣ n) : False := by
  obtain ⟨m, hm⟩ := h9
  have hmpos : 0 < m := by omega
  have hdiv : 3 ∣ 1 + m := scaledSquareSum (by decide : Nat.Prime 3)
    (hall (3 * 1) (3 * m) (by decide) (by positivity) (by rw [hm]; ring))
  obtain ⟨r, hr⟩ := hall (3 * 3) m (by decide) hmpos hm.symm
  obtain ⟨q, hq⟩ := hdiv
  have hres : (r * r) % 3 = 2 := by omega
  have hmod : ((r % 3) * (r % 3)) % 3 = 2 := (Nat.mul_mod r r 3).symm.trans hres
  have hcases : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hcases with h | h | h <;> rw [h] at hmod <;> norm_num at hmod

/-- If one normalized factor contains a prime square, the other is ±2 modulo p.
The two pairs containing p show its square is 1 modulo p, forcing p to divide 3. -/
private theorem squareSidePrime {n p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = n) (hd : b = a + 2 ∨ a = b + 2) (hppa : p * p ∣ a)
    (hall : ∀ i j : ℕ, 0 < i → 0 < j → i * j = n → IsSquare (i + j)) : p ∣ 3 := by
  obtain ⟨k, hk⟩ := hppa
  have hppos := hp.pos
  have hkp : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz, Nat.mul_zero] at hk
    omega
  have h1 : p ∣ 1 + k * b := scaledSquareSum hp
    (hall (p * 1) (p * (k * b)) (by positivity) (by positivity) (by rw [← hab, hk]; ring))
  have h2 : p ∣ b + k := scaledSquareSum hp
    (hall (p * b) (p * k) (by positivity) (by positivity) (by rw [← hab, hk]; ring))
  have he1 : 1 + (k : ZMod p) * (b : ZMod p) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (1 + k * b) p).2 h1
  have he2 : (b : ZMod p) + (k : ZMod p) = 0 := by
    simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (b + k) p).2 h2
  have hb2 : (b : ZMod p) ^ 2 = 1 := by
    linear_combination (b : ZMod p) * he2 - he1
  have hpa : p ∣ a := ⟨p * k, by rw [hk]; ring⟩
  have ha0 := (ZMod.natCast_eq_zero_iff a p).2 hpa
  have hbpm : (b : ZMod p) = 2 ∨ (b : ZMod p) = -2 := by
    rcases hd with hd | hd
    · left
      rw [hd, Nat.cast_add, ha0]
      norm_num
    · right
      have he := congrArg (fun v : ℕ => (v : ZMod p)) hd
      change (a : ZMod p) = ((b + 2 : ℕ) : ZMod p) at he
      rw [Nat.cast_add, ha0] at he
      linear_combination -he
  have hzero : (3 : ZMod p) = 0 := by
    rcases hbpm with h | h <;> rw [h] at hb2 <;> linear_combination hb2
  exact (ZMod.natCast_eq_zero_iff 3 p).mp hzero

/-- Every positive integer whose positive complementary factor pairs have square sums
is squarefree. -/
theorem squarefree (n : ℕ) (hn : 0 < n)
    (hall : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) : Squarefree n := by
  by_cases hsmall : n ≤ 3
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with h | h | h <;> subst n
    · exact squarefree_one
    · exact Nat.prime_two.prime.squarefree
    · exact Nat.prime_three.prime.squarefree
  obtain ⟨u, hu, hquart, hfac⟩ := normalize n (by omega) hall
  let a := 2 * u ^ 2 - 1
  let b := 2 * u ^ 2 + 1
  have hupos : 0 < u := by omega
  have hus : 0 < u ^ 2 := by positivity
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hdiff : b = a + 2 := by dsimp [a, b]; omega
  have hab : a * b = n := hfac.symm
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hone : p ∣ n := (show p ∣ p * p from ⟨p, rfl⟩).trans hpp
  have hne2 : p ≠ 2 := by
    intro heq
    subst p
    omega
  have hp2 : ¬p ∣ 2 := by
    intro h
    have hlo := hp.two_le
    have hhi := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have hppab : p ^ 2 ∣ a * b := by simpa only [sq, hab] using hpp
  have hp3 : p ∣ 3 := by
    by_cases hpa : p ∣ a
    · have hpb : ¬p ∣ b := by
        intro hpb
        have hsub := Nat.dvd_sub hpb hpa
        have htwo : b - a = 2 := by omega
        rw [htwo] at hsub
        exact hp2 hsub
      have hd : p * p ∣ a := by
        simpa only [sq] using hp.prime.pow_dvd_of_dvd_mul_right 2 hpb hppab
      exact squareSidePrime hp ha hb hab (Or.inl hdiff) hd hall
    · have hd : p * p ∣ b := by
        simpa only [sq] using hp.prime.pow_dvd_of_dvd_mul_left 2 hpa hppab
      have hba : b * a = n := (Nat.mul_comm b a).trans hab
      exact squareSidePrime hp hb ha hba (Or.inr hdiff) hd hall
  have heq : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hp3).resolve_left hp.ne_one
  subst p
  exact nineImpossible hn hall hpp

end A235334Review

#check (_root_.A235334Review.squarefree :
  ∀ n : ℕ, 0 < n →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) → Squarefree n)
#print axioms A235334Review.squarefree
