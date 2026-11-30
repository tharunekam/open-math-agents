# Generic rational cyclotomic integrality

This helper turns the checked numerator-parity theorem into a literal rational-sum integrality statement for a general positive integer `M`.

For `4 ∣ M`, an odd prime `ell` with `ell ∣ M` and `ell^2 ∤ M`, a prime `q` with `q ∤ M`, and `n < 2*ell`, `n < q`, it proves that an integer `z` satisfies

\[
M\sum_{d\mid M}
\frac{[X^n]\Phi_d(X)+[X^n]\Phi_{dq}(X)}{2d}=z.
\]

The cyclotomic polynomials and the displayed sum are over the rationals. The three selected new declarations are the coefficient-cast identity, the equality with the existing normalization's `weightedAverage`, and the final integer witness.

## Proof connection

`Polynomial.map_cyclotomic_int` and `Polynomial.coeff_map` identify the rational coefficients with casts of integer coefficients; the ring-hom application is closed explicitly by reflexivity. The exact existing `WeightedNormalization.lean` body proves that twice the average is the cast of the integer numerator. The checked divisor/coefficient pairing theorem makes that numerator even. The existing even-numerator normalization theorem supplies the integer witness.

The normalization source is reused in full from public commit `2583a5cb595a4aa72bcc63b60e528b33b7771fe8`, Git blob `1b027e6c4c3b5e5211b68415592bf1b8413f1df2`. Only its initial `import ParityPairing` line is removed in the standalone assembly. The frozen numerator assembly is reused in full except for its initial `import Mathlib` line. `ASSEMBLY.json` records the exact original hashes, removed prefixes, embedded body hashes, and byte intervals. `assemble.py` reproduces the source and asserts the component hashes and Git blobs.

## Validation status

The numerator component passed the hosted helper checker in run [46353869883](https://github.com/tharunekam/open-math-agents/actions/runs/46353869883): both declarations and both explicit-type guards compiled with only `propext`, `Classical.choice`, and `Quot.sound`. Its full source SHA256 remains `44306482ba58d14bfb3bcf8a6d486d31a05724aa29431513c5ce49a4a5f96099`. `COMPONENT_CHECKS.json` records the actual result and request files inspected for this assembly.

The reused normalization module compiled in the separate w07 run [46353088121](https://github.com/tharunekam/open-math-agents/actions/runs/46353088121); that run subsequently failed in a different module's coefficient-cast proof before its global axiom stage. This new source explicitly closes that cast conversion. Its complete source, three declarations, and three guards still require a fresh hosted Lean check. No local Lean runtime was available during construction.

The pins are Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The guards state the expected types explicitly and refer to the fully qualified source declarations. Review status is recorded separately in `INDEPENDENT_REVIEW.json`.

## Scope and integration

The conclusion is an integer witness under the listed numerical hypotheses. It makes no primorial or prime-selection specialization, nonnegativity claim, target-catalogue submission, or official-checker claim. Target specialization remains separate. To integrate it, provide the same ten numerical hypotheses as the checked numerator theorem and use `OMA.Research.A086811.RationalIntegrality.cyclotomic_average_is_int`.

All source inputs are public files from `tharunekam/open-math-agents` and its pinned Mathlib dependency.
