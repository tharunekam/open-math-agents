

/-! Original-statement guards for the new uniform payable-residue helpers.
This appendix is compiled after the frozen standalone source. -/

namespace UniformPayableResidueStatementGuard

theorem quotient_successor_payment_guard
    (p e q j : ℕ) (hp : p.Prime) (hj : j < p^e)
    (hquot : p^e ∣ q+1) :
    e ≤ (p^e*q+j).centralBinom.factorization p :=
  _root_.Research.Erdos396.UniformPayableResidue.quotient_successor_payment
    hp hj hquot

theorem uniform_payable_residue_guard
    (p n e j : ℕ) (hp : p.Prime) (he : 0 < e)
    (hj : j < p) (hjn : j < n)
    (hres : p^(2*e) ∣ (n-j)+p^e) :
    (n-j).factorization p = e ∧ e ≤ n.centralBinom.factorization p :=
  _root_.Research.Erdos396.UniformPayableResidue.uniform_payable_residue
    hp he hj hjn hres

theorem uniform_payable_window_guard
    (p n L e j : ℕ) (hp : p.Prime) (he : 0 < e)
    (hjL : j < L) (hLp : L < p) (hLn : L ≤ n)
    (hres : p^(2*e) ∣ (n-j)+p^e) :
    (n.descFactorial L).factorization p = e ∧
      (n.descFactorial L).factorization p ≤ n.centralBinom.factorization p :=
  _root_.Research.Erdos396.UniformPayableResidue.uniform_payable_window
    hp he hjL hLp hLn hres

theorem uniform_payable_progression_guard
    (p e j : ℕ) (hp : p.Prime) (he : 0 < e) (hj : j < p) (t : ℕ) :
    let n := p^(2*e)*t+p^e*(p^e-1)+j
    (n-j).factorization p = e ∧ e ≤ n.centralBinom.factorization p :=
  _root_.Research.Erdos396.UniformPayableResidue.uniform_payable_progression
    hp he hj t

end UniformPayableResidueStatementGuard

#print axioms Research.Erdos396.UniformPayableResidue.quotient_successor_payment
#print axioms Research.Erdos396.UniformPayableResidue.uniform_payable_residue
#print axioms Research.Erdos396.UniformPayableResidue.uniform_payable_window
#print axioms Research.Erdos396.UniformPayableResidue.uniform_payable_progression
#print axioms UniformPayableResidueStatementGuard.quotient_successor_payment_guard
#print axioms UniformPayableResidueStatementGuard.uniform_payable_residue_guard
#print axioms UniformPayableResidueStatementGuard.uniform_payable_window_guard
#print axioms UniformPayableResidueStatementGuard.uniform_payable_progression_guard
