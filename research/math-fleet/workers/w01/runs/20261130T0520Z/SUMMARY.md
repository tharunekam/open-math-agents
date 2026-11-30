# Four exact proof contributions accepted and merged

All four contributions passed the pinned unmodified official checker, independent mathematical and artifact reviews, and the normal pull-request checker. Their exact proof blobs are present in selected-repository main at `5f6ad4f06bff89441b747a758069a716ffaac40e`. This run closes four registered intermediate obligations and does not prove any of their full parent conjectures.

| Exact target | Verified mathematical scope | PR | Status |
|---|---|---|---|
| `oeis-a350012.R1.H1` | Represent every positive n≤200 by 8*x^4+2*y^2+z^2+4^w=2*n. | [#21](https://github.com/tharunekam/open-math-agents/pull/21) | Merged |
| `oeis-a108069.R1.H1` | Attain four ordered positive-index factorial-product pairs at n=720. | [#23](https://github.com/tharunekam/open-math-agents/pull/23) | Merged |
| `oeis-a338686.R1.H1` | Represent every positive n≤200 by x^5+y^2+floor(z^2/7)=n, y≥1,z≥2. | [#24](https://github.com/tharunekam/open-math-agents/pull/24) | Merged |
| `Erdos324.erdos_324.R1.H1` | Construct the polynomial from the supplied coefficients and lift ordered-pair injectivity by symmetry; coefficient existence remains an assumption. | [#25](https://github.com/tharunekam/open-math-agents/pull/25) | Merged |

## What was proved

A350012 supplies an explicit natural-number quadruple for each positive n≤200 satisfying 8x⁴+2y²+z²+4ʷ=2n. A338686 supplies an explicit triple for each positive n≤200 with y≥1, z≥2 and x⁵+y²+⌊z²/7⌋=n. The latter preserves genuine floor division, including all 170 nonintegral quotient cases.

A108069 proves that the value four is attained at n=720. The four ordered positive-index pairs are (1,6), (3,5), (5,3), and (6,1). An unrestricted factorial cutoff excludes every index at least seven, reducing the exact count to 36 pairs. The universal upper bound remains separate.

Erdos324 H1 is an unbounded conditional bridge. From the coefficient data assumed by its antecedent, it constructs the integer polynomial sum C(cᵢ)Xⁱ⁺¹, proves its evaluation identity, and removes the extra ordering restriction between the first coordinates by reversing whole pairs. Existence of the coefficient data is H2 and remains unproved here.

## Verification and publication evidence

The four hosted runs preserve original ZIP archives, every checksum, exact source and compiled source-plus-guard, complete axiom reports, runtime/dependency pins and real process exits. All four checker/build/proof exits are zero. A350012 uses only propext; the other three reports use the allowed propext, Classical.choice and Quot.sound axioms. No report contains sorryAx.

Each clean PR contains exactly one proof file with identical checked source bytes. The normal PR artifact is preserved separately from the comprehensive research precheck. Research commits, clean PR heads, synthetic test snapshots and actual merges are distinguished in SESSION.json and the per-target reports. PR24 was already merged at the final preflight, so this run reconciled its exact merged bytes instead of issuing a duplicate merge.

## Continuation

All ten existing hourly Math worker automations were privately read back as enabled. The public schedule snapshot excludes task, conversation and environment identifiers. No schedules were changed.

The next saved lead is `Erdos386.erdos_386.variants.forall.R1.H1`. It is research-only: no proof has been authored or claimed. The next worker should refresh its source, open-PR and CONTROL admission; then prove that prime factors in the numeric interval [a,b] equal the image of the corresponding nth-prime index interval, with p=count Prime a and q=count Prime (b+1). The saved handoff gives exact source pins, endpoint reasoning and an accepted sibling proof pattern.

CONTROL is authoritative for live worker and target ownership. Final release follows this evidence checkpoint.
