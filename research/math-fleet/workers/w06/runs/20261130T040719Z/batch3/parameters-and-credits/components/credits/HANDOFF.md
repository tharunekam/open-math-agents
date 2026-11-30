# Across-host frozen credit totals for Erdos743 H2

## Status and scope

This packet contains two complete attempted Lean proofs and two named, literal statement guards. **The credit source is uncompiled.** No kernel verdict is claimed for it. Its author has not run a compiler or changed a remote branch or workflow. Independent source review has been requested separately.

The packet belongs to complementary worker run `w06-complementary-lean-7cf1dcf2-f795-4b3e-bd68-1c5966f2a8e2` with no exact target claim. It supplies the global deterministic credit bounds used by the already reviewed ordinary H2 argument. It neither constructs the legal history nor proves the complete H2 target.

Files are `H2CreditTotals.lean`, `H2CreditTotalsGuard.lean`, and `declarations.json`. Public declarations are `FleetH2Credits.row_credit_total_le` and `FleetH2Credits.column_credit_total_le`. Their guards use namespace `FleetH2CreditsGuard` and the suffix `_guard`. The guard file contains four paired axiom-print commands. The JSON binds each source declaration to its guard.

## Literal formulas and source assumptions

Write beta = 4/(mu*p*n). For hosts u,v and guest k, the row credit is

    aR(u,v,k) = if u < v then beta*w(u,k)*|D(u) intersect D(v)| else 0.

For a destination y the column credit is

    aC(u,v,y) = if u < v and y in D(v) and y in D(u)
               then beta*sum_{k : y in A(k)} w(v,k)*w(u,k)
               else 0.

Both formulas appear literally in the theorem and guard conclusions. There is no opaque or replaceable credit definition. In particular, the chronology freezes every test after its own host; the column test is identically zero outside its own destination set.

The generic host type is finite and linearly ordered. The column theorem additionally requires finitely many guest labels. Destinations can have any type. The weights are nonnegative real numbers; the H2 application uses real casts of the original natural fiber cardinalities. The positive real parameter n is not assumed to equal the generic host cardinality, since that identity is unnecessary for these implications.

The row theorem uses positive mu,p,n, nonnegative weights, the original distinct-host overlap bound H7, and the per-guest mass bound H8. It does not require an overlap estimate for u=v: the proof invokes H7 only after obtaining u<v.

The column theorem uses positive mu,p,n, mu <= 1, p <= 1/4, nonnegative weights, H9 with its original premise y in A(k), and the upper right-degree estimate H5 with its original premise y in D(v). In the H2 target H5 is a two-sided `near` condition around mu*(p*n/2); only its upper half is needed here. No hypothesis is extended to an ineligible label or to a destination outside D(v).

## Row calculation

For active terms H7 gives |D(u) intersect D(v)| <= 2*p^2*n. Nonnegative inactive terms allow the restricted host sum to be bounded by the full host sum. H8 then gives

    sum_u aR(u,v,k)
      <= beta*(2*p^2*n)*sum_u w(u,k)
      <= beta*(2*p^2*n)*(p*n/mu)
       = 8*p^2*n/mu^2.

The Lean proof factors the finite sum and cancels the positive denominators explicitly. There is no independence or probabilistic assumption.

## Column calculation, including eligibility

If y is outside D(v), every credit is zero. If y is in D(v), chronology can be dropped because all weights and beta are nonnegative. Exchanging the two finite sums gives

    sum_u aC(u,v,y)
      <= beta*sum_{k : y in A(k)} w(v,k)
                  *(sum_{u : y in D(u)} w(u,k)).

H9 applies only inside the branch where y in A(k) has been proved. Its bound 10*p^2*n/mu, followed by the eligible right-degree estimate, yields

    sum_u aC(u,v,y)
      <= beta*(10*p^2*n/mu)*((1+p)*mu*(p*n/2))
       = 20*(1+p)*p^2*n/mu
      <= 25*p^2*n/mu^2.

The last inequality follows from 20*(1+p)*mu <= 25, using mu <= 1 and p <= 1/4. Positivity justifies multiplication by the denominators. The source uses `le_div_iff₀` for the positive denominator on the right of this comparison.

## Integration boundary

The matching-damage packet supplies one-stage mean-damage bounds with these credits after identifying tokens, labels, and destinations. This packet supplies their sums across hosts. Since every credit is nonnegative, any prefix credit total is at most the displayed full total. The existing potential choice and budget helpers can then use the uniform larger bound 25*p^2*n/mu^2.

The remaining H2 integration must still define the legal history, translate the actual stage damage into these literal formulas, preserve eligibility, construct each admissible matching pool, and run the finite schedule induction. The global credit bounds do not assume these conclusions and do not claim them.

## Immutable provenance

The exact target is in the selected repository `tharunekam/open-math-agents`, commit `528f38f78a24a16b211dc1bb4b27fe3e1b376221`, path `reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean`, Git blob `66668b714da69477fcc672afcba8906d04f32be6`, SHA256 `c48dd0360c7c6aa379fc0ce1ba091437ce5b97e0afbf563721346a3229f00328`. Its local copy is `fleet_w01_w05/TargetReduction.lean`.

The ordinary proof is section 5 of `H2_MATH_PROOF_AUDIT.md`, SHA256 `49d3edfeadbe28f804ccd61bafd694c6335ed9d816bfc56ebdf0c5ad73c13a17`, published in the same repository at commit `1b3d03c391b7b7231d7669f2396f86eb45263115`, path `research/math-fleet/workers/w05/reviews/20261130T0331Z/erdos743/H2_MATH_PROOF_AUDIT.md`, Git blob `91b166d50ae35565e3d1092d8209152d33d0e555`. This packet formalizes that existing argument; it does not claim a new ordinary mathematical proof.

## Compiler obligations

The compiler must check the finite conditional-sum rewrites, multiplication and summation order, cancellation of positive denominators, and the final inequality conversion. Both original-statement guards must elaborate unchanged and all four axiom reports must exclude `sorryAx`. No authored placeholder, axiom, or admission occurs in this packet. A failed elaboration that inserts a recovery `sorryAx` would still be a failed verification.

No numerical tests are needed for this exact finite-sum implication. Independent review and actual kernel verification remain separate gates. File hashes and byte lengths are recorded in `CANDIDATE_MANIFEST.json`.
