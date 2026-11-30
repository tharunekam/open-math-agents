# Independent review: all-index A086811 integrality

## Result and scope

The literal A086811 rational expression is now supported by a successful native Lean proof of integrality for **every natural n≥2 and every prime q>n**. The reviewed source is commit **154cc07acfd97da6c42f3e215ccd9e7ce88f49b7** in **tharunekam/open-math-agents**. [Run 46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687), job 141659157006, compiled all 28 modules and the separate axiom audit successfully.

This result proves the integrality conjunct. General nonnegativity remains unestablished by this proof, and the official complete-target checker was not run. No novelty or priority assessment is made.

The earlier 154-target result remains a separate, frozen conditional stage. Its coefficient-identity assumption is actually discharged in the new final theorem; it has not merely been omitted from the description.

## Exact final statement

The named declaration is:

    OMA.Research.A086811.scaledCyclotomic_is_int
      {n q : ℕ} (hn : 2 ≤ n) (hq : q.Prime) (hnq : n < q) :
      ∃ z : ℤ, scaledCyclotomic n q = (z : ℚ)

The final anonymous example in [AllIndexGuards.lean](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexGuards.lean) states the complete formula directly:

\[
\forall n,q\in\mathbb N,\quad
2\le n,\ q\text{ prime},\ n<q
\ \Longrightarrow\
\exists z\in\mathbb Z,\quad
(n\,\operatorname{primorial}(n))
\sum_{d\mid n\operatorname{primorial}(n)}
\frac{[X^n]\Phi_d+[X^n]\Phi_{dq}}{2d}=z.
\]

The displayed expression is interpreted in \(\mathbb Q\). The guard directly applies the root-qualified final theorem and compiled with exit zero. It has no even-index restriction, coefficient-identity hypothesis, parity hypothesis, auxiliary-prime assumption, or sign conclusion.

I fetched statements/oeis-a086811.lean at the same successful commit. Its blob is unchanged: 31c3f3fbfa261b0c95488b7a0810278c0473b284, SHA256 c913033fa25d2396fc04528348d4ed86ae546885b39a0201975e8b87459df05d. After expanding M n and ignoring whitespace, its b formula is textually identical to scaledCyclotomic. The literal guard contains that same formula. This comparison checks the divisor range, scaling factor, denominator 2d, degree n, cyclotomic index dq, and rational coefficient ring.

## How the conditional assumption is discharged

The new chain uses normalized cyclotomic polynomials C₁=1−X and C_d=Φ_d for d≠1. Their constant coefficients are 1, so they define units of integer formal power series. The cyclotomic divisor product becomes 1−X^d. Multiplicative Möbius inversion gives the exact finite divisor product with exponents μ(d/j).

The finite Euler factors are identified with the corresponding units through degree n for each of the three Möbius values 0, 1, and −1. The negative exponent uses a finite geometric series whose remainder begins in degree j(n+1)>n. Factors indexed above n are removed only after proving their coefficient prefixes are 1; nondivisors contribute exponent zero. Positive part indices, the artificial unit at index zero, and n=0 in the supporting truncation lemma are handled explicitly.

For a prime q>n with q∤d, the relevant exponents at dq are the negatives of those at d. The proof derives q∤j for every positive part j≤n. Normalization at d=1 is used correctly: C₁ and Φ₁ are compared only at the requested degree n≥2, where their coefficients agree, rather than as whole polynomials or whole prefixes.

This proves cyclotomicPair_eq_finiteEulerPair. In scaledCyclotomic_is_int_ge_five, d is an actual divisor of n·primorial(n); its positivity and q∤d are derived internally. The proved coefficient identity is supplied to the earlier conditional theorem. The already checked partition-dependent toggle then proves parity for n≥5. The final case split covers n=2,3,4 with the exact values at 2 and 3 and the checked even-index theorem at 4.

I reused the frozen review and native result for the unchanged 154-target stage. This follow-through examined the new bridge, the final literal guard, and the actual compiler-directed changes; it did not repeat the proof audit of unchanged components.

## Narrow repairs and source continuity

All 22 earlier modules remain byte-identical to the successful 154-target stage at e58d580d4b9968762a997f25470607a1a381349c. The five new candidate modules were initially copied byte-identically from fa72b48cb0952efd84735743f7e7c5915cbb94bc.

Two owner-authored repairs followed actual compiler failures:

1. In NormalizedCyclotomicUnits, two simplification steps were made explicit and the auxiliary finite-product coercion identity received an inner polynomial type annotation. That annotation corrects the elaborated domain of the auxiliary product; this is not described as an unchanged auxiliary signature. The final coefficient bridge and integrality statements were unchanged.
2. In SeriesEulerFactor, exactly eight occurrences of ℤ[X] were replaced by explicit Polynomial ℤ. Whole-file comparison confirms that this was the complete change to that module.

The final named theorem and its literal guard are unchanged from the initial 198-target integration. The verifier’s earlier integration changes were limited to fixed module/import/namespace/section inventories, its final audit import, and the workflow’s diagnostic list. Runtime and axiom-checking logic were unchanged through these repairs.

## Native evidence

The successful push run is bound to repository tharunekam/open-math-agents, branch research/math-fleet/w07, and source commit 154cc07acfd97da6c42f3e215ccd9e7ce88f49b7. It reports kernel_checked_helpers, exit 0, and official_checker_run = false.

All **28 source modules plus AxiomAudit—29 compiler checks—exit zero**. This includes the actual bridge, AllIndexIntegrality, and AllIndexGuards. I independently parsed **198 unique raw axiom reports** and compared them with both the manifest and a separately enumerated expected declaration set. There are no missing or extra reports; every raw axiom set agrees with the verification JSON.

Every reported axiom is in {propext, Classical.choice, Quot.sound}. The actual coefficient bridge, the n≥5 integrality theorem, and the final all-index theorem each have exactly those three. The 198 targets include definitions and supporting declarations. The three new anonymous guards are checked by successful module compilation; the named theorems they apply are explicitly axiom-audited.

The observed runtime is Lean 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Existing dependency imports were reused; this review does not attest an independent clean rebuild.

Manifest SHA256: **861098bcd0aae5490fafa42b93953b57bebb37c2cd7205c2ff280773c38b7635**.

Artifact: **15351011595**, upload-reported size **16,602 bytes**, upload-reported ZIP SHA256 **96c187bdee6e07a2f4124d62f91e10947045cb02be9b8b49ef8aaddf68536276**. This review used decoded job-log evidence and preserved the extracted verification JSON and raw axiom text. Independent archive-download verification is supplied separately.

SOURCE_BINDINGS.json records exact Git blobs and SHA256 identities for all 28 modules, the manifest, and the same-commit literal statement. Every module’s independently hashed bytes match the successful native report. The review files contain no private workspace or conversation identifiers.

No source repair, repository or control mutation, CI rerun, target claim, or external-project refresh was performed by this review. The frozen all-even and 154-stage reviews were preserved unchanged.
