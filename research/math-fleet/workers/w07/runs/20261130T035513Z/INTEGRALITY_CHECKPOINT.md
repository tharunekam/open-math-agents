# Complete all-index integrality: source-complete native-check candidate

This candidate has 28 Lean source modules and 198 named declarations. The
previous 22 modules and 154 declarations are preserved byte-for-byte from the
successful native run 46359691452. The new exact guard states: for every
natural n>=2 and prime q>n, the literal catalogue rational expression equals
some integer. No coefficient, parity or extra prime hypothesis remains.

## Mathematical assembly

Normalize C_1=1-X and C_d=Phi_d for d!=1. In the commutative group of units
of integer formal power series, the divisor product identity gives a Mobius
product formula for C_d. Each exponent 0, 1 or -1 agrees through degree n
with the corresponding finite Euler factor. Factors with index greater than
n cannot change that prefix. Reindexing the positive parts by Fin n gives
the exact finite Euler model.

For prime q>n not dividing d, the relevant Mobius exponents at dq are the
negatives of those at d. The normalized d=1 exception changes only degrees
0 and 1, so the actual cyclotomic coefficient pair is obtained for n>=2.
For actual divisors of n*primorial n, positivity and q-not-dividing-d follow
from existing checked arithmetic. The finite partition toggle then gives
integrality for n>=5. The checked n=2 and n=3 values and the even theorem
cover the remaining indices 2, 3 and 4.

## Verification boundary

The source chain and literal guard passed independent review. The final
bundle review is review/integrality-198-bundle-review.json. Native compilation
and all 198 actual axiom reports are pending for this exact candidate; source
review is not represented as a compiler verdict. Failure evidence will be
preserved and repairs will be tied to actual diagnostics.

The work formalizes the known integrality result. General nonnegativity
remains a separate obligation, and no full catalogue closure is asserted.
The precise literature limitation is recorded in math/SIGN_SOURCE_AMBIGUITY.md.

All project source and writes remain in tharunekam/open-math-agents. Only
pinned public Lean/Mathlib dependencies are compilation inputs. Hosted
verification and physical-device execution are recorded separately; no
connected device execution has been observed. The verification README has
commands for an existing pinned local runtime.
