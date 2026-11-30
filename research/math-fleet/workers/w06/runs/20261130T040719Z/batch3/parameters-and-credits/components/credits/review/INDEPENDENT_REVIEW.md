# Independent review: across-host H2 credit totals

**Mathematical and exact-guard review: PASS. Source inspection finds no definite elaboration defect. Kernel status: UNCOMPILED.**

The reviewed source is `H2CreditTotals.lean`, SHA256 `3cc9fcf728a7b0ea38aba336a9cea9416eb632aa05e80d7cb0b53d84e79c0d3a`; its guard is `feeddc9e421f4b3c92c83b8ee79d6742ee1639505946cb392b716839eb5b9b55`; its two-declaration map is `fae8afeac537e86c2dade3e3fefe1b1cb66100670e44e4a3a2ede54de411938f`. All input files remain unchanged. The JSON companion records byte counts and derivative intake hashes.

## Frozen row total

The literal summand is zero unless u<v. Only inside that strict branch does the proof invoke the distinct-host overlap assumption; `ne_of_lt huv` supplies precisely u!=v. At inactive stages, including u=v, the proof bounds zero by a nonnegative majorant and never applies H7 there.

With beta=4/(mu*p*n), the exact bound is

    total <= beta*(2*p^2*n)*sum_u w(u,k)
          <= beta*(2*p^2*n)*(p*n/mu)
           = 8*p^2*n/mu^2.

The coefficient used to multiply H8 is nonnegative. Positivity of mu,p,n justifies every denominator cancellation. No upper bound on mu or p is required for this row theorem. No assumption relating the abstract finite host cardinality to the real parameter n is missing: all size dependence already appears explicitly in H7 and H8.

## Frozen column total

The statement has all three active-stage conditions: u<v, y in D_v, and y in D_u. For y outside D_v the whole sum is exactly zero, and the right-degree estimate is never invoked. Inside D_v, dropping the chronology restriction adds only nonnegative terms. The D_u indicator is retained inside the sum over labels.

The finite sum interchange gives

    beta * sum_k 1[y in A_k] * w(v,k)
                 * sum_u 1[y in D_u] * w(u,k).

H9 is applied only in the branch y in A_k. Multiplication by w(v,k) is valid because that weight is nonnegative. Factoring the resulting constant leaves the exact H5 sum over the eligible labels, and H5 is used with the established proof y in D_v.

The resulting coefficient is exactly

    beta*(10*p^2*n/mu)*((1+p)*mu*(p*n/2))
      = 20*(1+p)*p^2*n/mu.

The final comparison follows from 20*(1+p)*mu<=25: p<=1/4 bounds20*(1+p) by25, and mu<=1 can be multiplied by that nonnegative factor. Clearing the positive mu^2 denominator gives the target25*p^2*n/mu^2. All signs are explicit. The proof does not treat conditional H9 or H5 as universal hypotheses.

## Source and guard fidelity

The source uses finite sum interchange, constant-factor distribution, nonnegative multiplication, case splits on the exact predicates, and field normalization with explicit nonzero denominator proofs. The inequality directions and equality rearrangements match the intended derivation. No generic indicator helper with a fixed hidden decidability witness is introduced here. Actual elaboration nevertheless remains a required next check.

Both root-qualified named guards state the complete credit formulas with their zero branches, all nonnegative-weight and parameter assumptions, the distinct-host overlap condition, conditional H9, and conditional H5. The guards do not replace the result by an alias or add the desired total as a premise. There are two source declarations, two guards, and four requested axiom reports.

The deployed adapter's pure source-policy/assembly check accepts the exact source and the guard with only its print commands removed. This is not a compiler result. No numerical test, compiler call, remote action, or author edit was performed by the reviewer. Matching-pool marginal instantiation, actual-history increment identities, and successful schedule existence remain separate obligations.
