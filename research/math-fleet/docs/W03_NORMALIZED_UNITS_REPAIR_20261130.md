# Owner endpoint and evidence-directed repair review

Reviewer: `/root/integrality_review`. Repository: `tharunekam/open-math-agents`. This is a read-only review of the w07 owner candidate and a local suggested patch. **No owner source or branch was changed. No kernel-success claim is made for this candidate or the suggested repair.**

## Exact owner snapshot and endpoint

Pinned commit: `87fcf235792f97eece913ccd8410bf84ad600317`. The live w07 ref was checked through the GitHub connector before preparing the patch and still pointed to this commit; no published owner repair was observed at that check.

| File | SHA256 | Git blob |
|---|---|---|
| `AllIndexIntegrality.lean` | `0ce82703fee4d1b03d2a9ba91db8667514be1d87e82220a52280ecbd0bd8758f` | `5efc739ad2582584c5ecc4b82c4d77d906e6462b` |
| `AllIndexGuards.lean` | `62327b8ce0c4dd08072d083d8690d81ad34a88db7d10ef3e5f24cf6fe375dcd0` | `1573519c550126d1ce8c574afcac065bbc8be658` |
| `verification_manifest.json` | `c16c62dca937a24884aa372e8b7163d102d49ddb674fafbb6e61b8493adc7bd6` | `9ee8521902722ea3890c9db292979618f4b72950` |

The final public theorem, `OMA.Research.A086811.scaledCyclotomic_is_int`, assumes only \(n\ge2\), primality of \(q\), and \(q>n\). The final root-qualified example in `AllIndexGuards.lean` expands the conclusion to

\[
\exists z\in\mathbb Z:\quad
(n\,\mathrm{primorial}(n))
\sum_{d\mid n\,\mathrm{primorial}(n)}
\frac{[X^n]\Phi_d+[X^n]\Phi_{dq}}{2d}=z,
\]

with rational cyclotomic coefficients and the exact natural-divisor set. No coefficient identity, parity assertion, extra prime-avoidance premise, or \(4\mid M\) hypothesis remains in this literal endpoint.

The source splits at \(n\ge5\). Its larger-index case supplies the actual coefficient identity to the existing finite-Euler parity theorem, deriving divisor positivity and exclusion of \(q\) from the scaled modulus. The remaining cases are exactly \(n=2,3,4\); they invoke the already checked exact small-index or even-index interfaces. The new `CyclotomicPartitionBridge.lean` proves the normalized prefix and prime-pair identities as conclusions and does not assume them.

The manifest lists 28 source modules and 198 audited declarations, with Lean `4.33.1`, Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Its allowed axiom set is exactly `Classical.choice`, `Quot.sound`, and `propext`.

**Adoption assessment:** a successful complete run on a source/manifest-bound repair of this candidate, including the literal guard and complete axiom audit, would satisfy the all-index integrality specialization. An additional w03 sixth batch proving the same scaled-index statement would then be redundant. The w03 fifth batch's general-modulus prime-cover theorem has a distinct, broader interface and remains useful independently. Nonnegativity and full catalog-conjunction acceptance are outside both endpoints.

This assessment is an endpoint/provenance and composition review. It is not an independent re-proof review of all 198 declarations.

## Actual failed run and minimal suggested repair

Root reported actual failure of run `46360494839`, job `141654332392`, at this exact owner commit, and supplied the three compiler diagnostics in `NormalizedCyclotomicUnits.lean`. I checked each diagnostic against the pinned primary source. This report does not relabel that failed run as successful.

The original unit source has SHA256 `b7f7eb5d16db63e6439bd15bde0ab2787a5e208d2d8c300caaa3adf440b1a4fb`, blob `da711cca31be1ccb788bd4e0d6aa805b7385151b`.

The local `NORMALIZED_UNITS_SUGGESTED.patch` makes exactly three changes:

1. Add `Ne.symm hn1` to the degree-at-least-two coefficient simplification. The pinned `Polynomial.coeff_X` tests `1 = n`, whereas the existing hypothesis is `n ≠ 1`. This supplies the needed orientation without changing a theorem hypothesis.

2. Add `ite_true` to the normalized-index-one simplification. The observed goal retains `if True`; the additional simplification closes that conditional before the unchanged elementary ring step.

3. Change the left side of `polynomial_coe_finset_prod` to

   ```lean
   (((∏ i ∈ s, f i) : ℤ[X]) : PowerSeries ℤ)
   ```

   The inner polynomial type is essential. Without it, the ambient expected type can cause Lean to coerce each factor before forming the product, making the helper a tautological product equality. That weaker elaborated helper cannot rewrite the coercion of the polynomial product in the actual unit-product proof. Explicitly typing the inner product expresses the intended transport theorem; the existing induction proof already supplies its required multiplication and induction steps. The downstream `simpa only` can then use this corrected transport.

The complete suggested source is preserved locally as `NormalizedCyclotomicUnits.suggested.lean`, SHA256 `664b8c4739e497f100ec5c93a6744b79a597e882499661f2722c0c8d3f7c9a55`, blob `4c0ec51451b2802c26bcc9d155638d734ae6b932`. It has not been run, committed, or applied to the owner branch. Any owner adoption must update its manifest hash and rerun the native checks. The original candidate and failed evidence remain preserved.

## Primary-source provenance

- [Owner final theorem](https://github.com/tharunekam/open-math-agents/blob/87fcf235792f97eece913ccd8410bf84ad600317/research/math-fleet/workers/w07/verification/AllIndexIntegrality.lean).
- [Owner literal guards](https://github.com/tharunekam/open-math-agents/blob/87fcf235792f97eece913ccd8410bf84ad600317/research/math-fleet/workers/w07/verification/AllIndexGuards.lean).
- [Owner exact coefficient bridge](https://github.com/tharunekam/open-math-agents/blob/87fcf235792f97eece913ccd8410bf84ad600317/research/math-fleet/workers/w07/verification/CyclotomicPartitionBridge.lean).
- [Owner original normalized-unit source](https://github.com/tharunekam/open-math-agents/blob/87fcf235792f97eece913ccd8410bf84ad600317/research/math-fleet/workers/w07/verification/NormalizedCyclotomicUnits.lean).
- [Owner manifest](https://github.com/tharunekam/open-math-agents/blob/87fcf235792f97eece913ccd8410bf84ad600317/research/math-fleet/workers/w07/verification/verification_manifest.json).

Exact source snapshots in `pinned-87fcf235/` were reconstructed from connector-returned bytes. Their computed Git blob hashes were checked against the connector metadata, and their SHA256 values against the owner's manifest. `OWNER_REVIEW.json` records the same bindings and explicitly marks native acceptance as false.
