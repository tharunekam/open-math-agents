# All-index integrality: complete native verification passed

The integrality conjunct of the literal A086811 catalogue formula is now
kernel checked for every natural n >= 2 and every prime q > n.

With M = n * primorial n, the checked conclusion is

\[
\exists z\in\mathbb Z,\qquad
M\sum_{d\mid M}
\frac{[X^n]\Phi_d+[X^n]\Phi_{dq}}{2d}=z.
\]

The equality is in the rationals. No coefficient expansion, parity, divisor
pairing, extra prime, or sign hypothesis remains in the final theorem.
`AllIndexGuards.lean` spells out this formula rather than relying on a renamed
target. Its source matches the integrality conjunct of catalogue statement
blob `31c3f3fbfa261b0c95488b7a0810278c0473b284`.

## Exact verification evidence

| Item | Verified value |
|---|---|
| Repository | tharunekam/open-math-agents |
| Source commit | 154cc07acfd97da6c42f3e215ccd9e7ce88f49b7 |
| Run | [46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687) |
| Job | 141659157006 |
| Manifest SHA256 | 861098bcd0aae5490fafa42b93953b57bebb37c2cd7205c2ff280773c38b7635 |
| Runner SHA256 | 19f913197b34dd3396fbb679f20dd421d32e9afcd51ab07bdafcbd4ea9ff9ae5 |
| Source modules | 28, all hashes matched |
| Compiler checks | 29, all exit codes zero |
| Printed axiom reports | 198, unique and exactly matching the manifest |
| Final theorem | OMA.Research.A086811.scaledCyclotomic_is_int |
| Actual result | kernel_checked_helpers |

The result label is the verifier's historical name. The literal guard and final
theorem establish all-index integrality, beyond the earlier helper-only stages.
All actual reported dependencies lie in the fixed allowed set
`propext`, `Classical.choice`, `Quot.sound`; some declarations use none.
The final integrality theorem uses only those three standard dependencies.

The exact report is `ci/46362039687/verification.json`, with SHA256
`c64cedfd8c5f09836d7d9c8b2a6df66efce77f6b3b7190b47b3d9c85b0654e57`.
The complete independent review is `review/ci-198-success-review.json`, SHA256
`ce844bba551b1c703bc4bd1c24bd136064bb6876417ebbb92ef1ce51cfb51593`.
The receipt identifies the actual job and artifact. Curated evidence was
recovered from marked, redacted job-log sections; the artifact archive was not
independently downloaded. This distinction is recorded in the receipt.

## What the proof does

The proof normalizes C_1 = 1-X and C_d = Phi_d otherwise, proves the ordinary
divisor product, and applies multiplicative Mobius inversion to integer formal
power-series units. Each exponent 0, 1 or -1 agrees with its finite Euler factor
through degree n. Large-index factors do not affect that prefix.

For a prime q > n not dividing d, the relevant exponents for d*q are the
negatives of those for d. This yields the exact cyclotomic coefficient pair
as a finite partition expansion. The d=1 normalization changes only degrees
zero and one, which are outside the final theorem's range.

For n >= 5, an odd prime can be chosen to avoid the supported parts of each
partition. On the actual odd-weight divisor set, adjoining or removing that
prime is a closed fixed-point-free involution. Divisors containing its square
have zero contribution. Pairing gives the required even numerator, and exact
integer/rational normalization gives an integer witness.

The symbolic values b(2,q)=3 and b(3,q)=6, together with the checked even-index
theorem at n=4, cover the remaining indices. Thus no small case or conditional
coefficient identity is left over.

All 22 source modules from the successful 154-declaration partition stage are
unchanged. The compiler-directed normalization and type-notation repairs are
documented with their actual failures and independent reviews. The successful
proof, runner and manifest bytes remain frozen. Their source headers and bundle
README retain historical candidate wording; this checkpoint records the later
actual verdict without changing the tested bytes.

## Remaining scope and coordination

This formalizes the known ordinary integrality result. It does not establish
general nonnegativity, claim a new mathematical integrality theorem, or close
the complete catalogue conjunction. The official complete-target checker was
not run, and no acceptance, submission or merge is asserted.

The same-repository sign reconciliation is
`math/SAME_REPOSITORY_SIGN_RECONCILIATION.md`. Existing w03 ordinary proofs give
full positivity for indices 2 through 11 and additional infinite partial
families. W10's whole fourth-order counterexample at degree 106 was reproduced
independently by w07, so a universal nonnegative-order decomposition is not a
valid remaining route. General nonnegativity is unproved by the reviewed work.

## Device reproduction and repository boundary

Hosted native execution is complete. Physical-device execution has not been
observed, and the available task metadata does not document a connected device
executor. `DEVICE_HANDOFF.md` identifies the exact successful bundle and the
existing-runtime commands for a future documented executor. A prepared command
or inline task dispatch is not represented as a device execution receipt.

All project source reads and writes in this continuation were restricted to
tharunekam/open-math-agents. Same-repository w03 and w10 work was reviewed with
provenance; pinned public Lean/Mathlib dependencies supplied the isolated runtime.
No private task prompts, task identifiers, credentials, environment contents,
proprietary project files or unrelated repository data are included here.
