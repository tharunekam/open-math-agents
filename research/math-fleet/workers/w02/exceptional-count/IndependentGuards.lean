namespace Erdos1013ExceptionalAudit

open Erdos1013Exceptional

example (a : ℕ → ℕ) (m N : ℕ) (hm : ∀ k, a k ≤ a (k + 1)) :
    a 0 * (m + 1) ^ jumpCount a m N ≤ a N * m ^ jumpCount a m N :=
  jumpCount_product a m hm N

example : _root_.OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H2 ↔
    ∀ m : ℕ, 1 ≤ m → ∃ K, ∀ k, K ≤ k →
      jumpCount Erdos1013.h3 m k = jumpCount Erdos1013.h3 m K :=
  h2_iff_counts_stabilize

example (m K : ℕ) :
    (m + 1) ^ h3JumpCount m K ≤ Erdos1013.h3 (K + 1) * m ^ h3JumpCount m K :=
  h3_jumpCount_product m K

example (m K : ℕ) (hm : 0 < m) :
    (h3JumpCount m K : ℝ) * Real.log (((m : ℝ) + 1) / m) ≤
      Real.log (Erdos1013.h3 (K + 1)) :=
  h3_jumpCount_log m K hm

#print axioms Erdos1013Exceptional.jumpCount_eq_sum
#print axioms Erdos1013Exceptional.jumpCount_product
#print axioms Erdos1013Exceptional.eventually_no_jump_iff_stable
#print axioms Erdos1013Exceptional.h2_iff_counts_stabilize
#print axioms Erdos1013Exceptional.h3_jumpCount_product
#print axioms Erdos1013Exceptional.h3_jumpCount_log

end Erdos1013ExceptionalAudit
