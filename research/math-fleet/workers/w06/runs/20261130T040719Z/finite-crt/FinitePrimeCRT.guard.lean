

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

#print axioms Research.Erdos396.FinitePrimeCRT.prime_power_residue_class
#print axioms Research.Erdos396.FinitePrimeCRT.window_payment_of_modEq
#print axioms Research.Erdos396.FinitePrimeCRT.window_avoidance_of_modEq
#print axioms Research.Erdos396.FinitePrimeCRT.finite_prime_payment_class
#print axioms Research.Erdos396.FinitePrimeCRT.finite_prime_payments_above
#print axioms FinitePrimeCRTStatementGuard.prime_power_residue_class_guard
#print axioms FinitePrimeCRTStatementGuard.window_payment_of_modEq_guard
#print axioms FinitePrimeCRTStatementGuard.window_avoidance_of_modEq_guard
#print axioms FinitePrimeCRTStatementGuard.finite_prime_payment_class_guard
#print axioms FinitePrimeCRTStatementGuard.finite_prime_payments_above_guard
