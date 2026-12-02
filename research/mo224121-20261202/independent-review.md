# Independent review of the dimension-two certificate

The reviewed file is Certificate2x2.lean, SHA-256 f45c79102aac814506cb684254ee0d62c8d64053fadd336867dd669bd93cc937. I checked this digest, inspected the final source and read the successful kernel and axiom log. The recorded run used Lean 4.33.1 and exited with status 0. This review did not rerun the compiler.

## The checked result

The theorem MO224121.det_first_k_two quantifies over all real x, y, t ≥ 0 and s > 0. It sets A = diag(1+x,1) and B = s(I+yvvᵀ), where v = (1,t)ᵀ. It proves precisely the first determinant inequality in MathOverflow 224121 at dimension n = 2 and exponent k = 2 for those matrices. The exponents are 8 and 4, and the two middle terms are the squares of ABBA and BAAB in the source order.

I independently expanded the two-by-two determinant as a quadratic in its scalar parameter and checked the three coefficients in gap_decomposition. In the certificate, P=A⁴, Q=(B/s)⁴ and u=s⁴. The constant and fourth-degree terms in u cancel. The three remaining coefficients use the correct mixed determinant signs. The recursive evaluation lemmas transport positivity of the nested integer coefficient lists to nonnegative real x, y, t. The zero-skipping multiplication discards a list term only when the interpreted coefficient is zero. The three finite Boolean sign tests use kernel reduction. Certificate2x2.log reports that c1_good, c2_good and c3_good each use no axioms. It lists exactly propext, Classical.choice and Quot.sound for the final real theorem. I found no proof hole, unsupported axiom or change to the matrix word ordering.

## Relation to the original matrices

There is a mathematical extension to arbitrary two-by-two Hermitian positive-definite pairs in this fixed case. A common positive scaling puts the smaller eigenvalue of A at one, and unitary conjugation diagonalizes A with the larger eigenvalue first. Both operations preserve the inequality. Under a common factor r, both sides are multiplied by r^16. For the scaled second matrix, let s be its smaller eigenvalue, δ its eigenvalue gap and w a unit eigenvector for its larger eigenvalue. A diagonal phase change preserving A makes both coordinates of w nonnegative. If w₁ > 0, choose t = w₂/w₁ and y = δ w₁²/s. Then B = s(I+yvvᵀ). If B is scalar or w₁ = 0, the two matrices commute. The determinant inequality is then an equality, since the matrix inside the right-hand determinant is (A⁴+B⁴)². These normalization, invariance and commuting-boundary arguments are outside the reviewed Lean theorem.

The source conjecture asks for two inequalities, in every dimension and for every positive integer exponent. This file verifies one normalized family for the first inequality at a single dimension and exponent. It neither settles the source conjecture nor gives a valid full-proof submission for it. A legitimate registered reduction would need a checked implication from explicitly stated remaining hypotheses to both inequalities for the whole target. No such reduction, upstream acceptance or merge is established by this certificate.

Source: https://mathoverflow.net/questions/224121/which-ordering-of-factors-is-needed-to-obtain-this-kind-of-determinantal-inequal
