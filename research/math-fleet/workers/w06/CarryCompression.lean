import Mathlib

/-!
Research helper, uncompiled draft. The high-block carry in doubling
P*q+j is exactly the corresponding carry in doubling q, provided 2*j<P.
This is the local arithmetic bridge for the quotient-carry count formula.
-/
namespace Research.Erdos396

theorem high_block_mod {P B q j : ℕ}
    (hP : 0 < P) (hB : 0 < B) (hj : j < P) :
    (P*q+j) % (P*B) = P*(q%B)+j := by
  have hr : q%B < B := Nat.mod_lt _ hB
  have hm := Nat.mul_le_mul_left P (show q%B+1 ≤ B by omega)
  rw [Nat.mul_add, mul_one] at hm
  have hlt : P*(q%B)+j < P*B := by omega
  have hjlt : j < P*B := by omega
  rw [Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hjlt,
    Nat.mod_eq_of_lt hlt]

theorem high_block_carry_iff {P B q j : ℕ}
    (hP : 0 < P) (hB : 0 < B) (hj : 2*j < P) :
    P*B ≤ 2*((P*q+j) % (P*B)) ↔ B ≤ 2*(q%B) := by
  rw [high_block_mod hP hB (show j < P by omega)]
  have he : 2*(P*(q%B)+j) = P*(2*(q%B))+2*j := by ring
  rw [he]
  constructor
  · intro hc
    by_contra! h
    have hm := Nat.mul_le_mul_left P (show 2*(q%B)+1 ≤ B by omega)
    rw [Nat.mul_add, mul_one] at hm
    omega
  · intro hc
    have hm := Nat.mul_le_mul_left P hc
    omega

end Research.Erdos396

example : ∀ {P B q j : ℕ}, 0 < P → 0 < B → 2*j < P →
    (P*B ≤ 2*((P*q+j) % (P*B)) ↔ B ≤ 2*(q%B)) := by
  intro P B q j hP hB hj
  exact _root_.Research.Erdos396.high_block_carry_iff hP hB hj

#print axioms Research.Erdos396.high_block_mod
#print axioms Research.Erdos396.high_block_carry_iff
