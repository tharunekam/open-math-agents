# The first determinant inequality at dimension and exponent two

`MO224121.det_first_k_two` proves the following normalized real case in Lean 4.33.1. Let \(x,y,t\geq0\), \(s>0\), \(v=(1,t)^T\), \(A=\operatorname{diag}(1+x,1)\), and \(B=s(I+yvv^T)\). Then

\[
\det(A^4+B^4)^2\;\leq\;\det\bigl(A^8+(ABBA)^2+(BAAB)^2+B^8\bigr).
\]

This is a partial result for [MathOverflow 224121](https://mathoverflow.net/q/224121). The source asks for arbitrary positive-definite Hermitian matrices, arbitrary natural exponents, and an additional family of iterated products.

## Certificate and verification

Write \(B=sB_0\), \(P=A^4\), \(Q=B_0^4\), \(Z=(AB_0B_0A)^2+(B_0AAB_0)^2\), and \(u=s^4\). A two-by-two determinant identity expresses the gap as \(u c_1+u^2 c_2+u^3 c_3\). Each \(c_i\) is an integer polynomial in \(x,y,t\). The certificate defines the polynomial operations, proves that evaluation preserves them, checks that every coefficient is nonnegative, and transfers the checks back to real matrices. The three finite sign checks use Lean kernel reduction. The auxiliary SymPy calculation counts 62, 196, and 194 nonzero monomials, respectively.

- The standalone source `Certificate2x2.lean` has SHA-256 `f45c79102aac814506cb684254ee0d62c8d64053fadd336867dd669bd93cc937`.
- Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` checked the file with exit status 0 and no warnings. `Certificate2x2.log` contains the audit.
- The three coefficient checks have no axiom dependencies. The final theorem uses `propext`, `Classical.choice`, and `Quot.sound`.
- The environment uses `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

For reproduction, use the pinned environment with its Mathlib cache installed. The following command runs the same Lean compiler with the package search path supplied by Lake. Replace the last argument with the absolute path to the certificate.

```sh
cd /path/to/pinned/formal-conjectures
lake env lean -j 1 /absolute/path/to/Certificate2x2.lean
```

The recorded run invoked `lean -j 1` directly with `LEAN_PATH` set to the nine pinned dependencies' `.lake/build/lib/lean` directories and the checkout's corresponding build directory. The test held the local runtime's shared lock.

## Mathematical transfer to complex matrices

The following argument is informal. Given two positive-definite Hermitian matrices of size two, divide both by the smaller eigenvalue \(\lambda>0\) of the first. Unitary conjugation makes that matrix \(A=\operatorname{diag}(1+x,1)\) with \(x\geq0\). The spectral theorem writes the second matrix as \(s(I+\delta ww^*)\), with \(s>0\), \(\delta\geq0\), and \(\|w\|=1\). A diagonal unitary commutes with \(A\) and can make both coordinates of \(w\) real and nonnegative. If \(w_1>0\), take \(y=\delta w_1^2\) and \(t=w_2/w_1\). This gives exactly the real normal form in the theorem. If \(w_1=0\), the matrices are diagonal, and the inequality is an equality by scalar multiplication in each diagonal entry. The determinants are invariant under unitary conjugation. Multiplying both inputs by \(\lambda\) multiplies both sides by \(\lambda^{16}\).

The Lean file proves the displayed real normal form. The complex change of basis is presented above as a mathematical argument. Higher dimensions, arbitrary exponents, and the iterated-product family remain outside this certificate.
