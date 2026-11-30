
/-!
Independent original-statement guard for the complete universal boundary-carry
identity. Only primality and the lower-block remainder bound are assumed.
This appendix is compiled only after an exact successful author-source freeze.
-/

namespace IndependentBoundaryCarryReview

theorem exact_statement_guard :
    ∀ p e q j : _root_.Nat, _root_.Nat.Prime p → j < p^e →
      _root_.Nat.factorization (_root_.Nat.centralBinom (p^e*q+j)) p =
        _root_.Nat.factorization (_root_.Nat.centralBinom j) p +
        _root_.Nat.factorization (_root_.Nat.centralBinom q) p +
        (2*j / p^e) * _root_.Nat.factorization (2*q+1) p := by
  intro p e q j hp hj
  exact _root_.Research.Erdos396.BoundaryCarry.centralBinom_block_valuation hp hj

end IndependentBoundaryCarryReview

#print axioms _root_.Research.Erdos396.BoundaryCarry.centralBinom_block_valuation
#print axioms _root_.IndependentBoundaryCarryReview.exact_statement_guard
