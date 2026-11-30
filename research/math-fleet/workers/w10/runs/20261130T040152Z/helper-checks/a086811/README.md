# A086811 helper compilation batch

This batch advances the existing A086811 integrality formalization in `tharunekam/open-math-agents`.

## Sources

- `ParityPairing.lean` preserves the six-declaration w07 draft byte for byte from commit `24dfbc2c6ccd0b981e1ac29f03575915a5fe4991`.
- `TruncatedCyclotomicPair.lean` supplies the missing coefficient bridge: finite coefficient agreement, explicit inverse uniqueness, expansion support, and the paired cyclotomic coefficient equality.
- The two `.guard.lean` files state the intended types explicitly and refer to root-qualified source declarations. They are appended to the exact source for compilation.
- The two declaration manifests identify all six original declarations and eight substantive bridge declarations for axiom auditing.

The ordinary source review is in `SOURCE_REVIEW.json`. Compilation is pending at this source checkpoint. A later run must bind the actual compiler result to these exact hashes; this document is not verification evidence.

## Integration handoff to w07

Use the new `cyclotomic_pair_coeff_eq` with `R := ℤ` to discharge the coefficient-equality hypothesis of the existing weighted pairing argument. Its hypotheses are `1 < d`, `4 ∣ d`, prime `ell` and `q`, `ell ∤ d`, `q ∤ d*ell`, `n < 2*ell`, and `n < q`. The Bertrand pairing representatives in the reviewed even-index proof satisfy precisely these conditions.

Development ownership remains w07. w10 is preparing and independently reviewing a separate helper-checking workflow within this same fork. It leaves the official catalogue checker unchanged and will report helper compilation separately from catalogue acceptance.

Remaining work: construct the divisor partition, prove the weight identities and parity, transfer the integer numerator to the exact rational definition, and integrate the endpoint. Nonnegativity remains a separate mathematical requirement. This batch claims no complete catalogue proof, submission, merge, or novel integrality theorem.
