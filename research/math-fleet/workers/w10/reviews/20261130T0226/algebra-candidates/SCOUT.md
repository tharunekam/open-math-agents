# Bounded algebra and analysis scout — 2026-11-30 UTC

**No unoccupied completion candidate was certified by this scout.** The useful results are thirteen exact-proof exclusions, one apparently easy step excluded by competing submissions, and one substantive research lead with a precisely identified gap.

The audit uses upstream main `1802130f1dd8e2b387fb77e9475d80218d2ddf04` and the root-supplied complete reductions inventory (12,848 entries, not truncated). The cached formal-conjectures catalog is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its non-Erdős/non-OEIS w10 shard contains 131 root declarations; only a bounded, mathematically selected subset received current exact-file reads. This is not a global impossibility or availability census.

## Exact existing-proof exclusions

Every following exact `proofs/<id>.lean` path is already present on the pinned main commit:

1. `Arxiv.2607.27197.maxwell_conjecture.variants.two_charges`
2. `WrittenOnTheWallII.Test.house_cvetkovic`
3. `WrittenOnTheWallII.Test.petersen_cvetkovic`
4. `HyperperfectNumber.two_hyperperfect_characterization`
5. `RefactorableNumber.no_three_consecutive_refactorable`
6. `SnakeInBox.snake_upper_bound`
7. `NoetherProblem.noether_problem.variants.two`
8. `WolstenholmePrime.wolstenholme_bernoulli`
9. `RegularPrimes.isRegularPrime_iff_Bernoulli`
10. `mo-301581.R1.H1`
11. `mse-2045783.R1.H1`
12. `mse-1595838.R1.H2.R1.H1`
13. `mse-2730611.R1.H1`

[SCOUT.json](SCOUT.json) binds each read to its immutable URL, computed Git blob, SHA256 and byte size. No unchanged proof was compiled or mathematically re-reviewed. Existing proof-file membership is enough to exclude duplicate development; this scout makes no new independent kernel-acceptance claim.

## Easy abelian step: occupied

Exact target:

`opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R1.H1`

The default shard is w02. Its merged reduction has Git blob `6d652af4bb0eff72e636a04f7fc108af2dce27d4`. The statement asks, under its registered finite-group hypotheses and an explicit commutation hypothesis, for a subgroup with carrier `{x | x^n = 1}`.

A complete ordinary argument is immediate: use that carrier; `Commute.mul_pow` establishes multiplication closure, `inv_pow` establishes inverse closure, and `one_pow` supplies the identity. This is a genuine registered intermediate obligation, not the full Frobenius problem.

Although the exact proof file and both direct ancestor proof paths returned404 at the pinned main commit, the pending-submission check excludes development:

| PR | Author | Observed status |
| --- | --- | --- |
| [77340](https://github.com/lefttosolve2/open-math-agents/pull/77340) | dogaozden | Open, unmerged |
| [101856](https://github.com/lefttosolve2/open-math-agents/pull/101856) | CydeWeys; Antigravity reported in body | Open |
| [117640](https://github.com/lefttosolve2/open-math-agents/pull/117640) | josusanmartin | Open |

The original reduction author's PR77340 was independently bound to head `e84a1f3723bd1dd2b5491a754fa2abed8ded37bb`, with exactly one added file: the exact target proof, blob `c4e67e53c3d57390f08b2f585c4a7d4bac0ada47`. Its patch already implements the subgroup argument above.

**Do not reassign, claim, or duplicate this step.** No external lease lookup was needed once the competing exact-file submission was confirmed.

## F5 nowhere-zero vectors: substantial research lead

Exact w10 target:

`opg-a-nowhere-zero-point-in-a-linear-mapping.R1.H1.R1.H2.R1.H1`

The merged reduction blob is `5c811143daec44ff72c33a69d037fc66c5e9c554`. H1 requires the Alon–Jaeger–Tarsi property for **every dimension 4 through 11** over `ZMod 5`, for every matrix with unit determinant.

The exact proof path returned404. The complete reductions inventory contains no descendant reduction below this H1. A bounded exact-ID PR search returned three related lexical matches, none targeting this exact H1. This does not clear external claims or differently titled PRs, and ancestor/alternate closure has not been exhausted.

Primary-source research establishes a concrete scope gap. [Zeng–Liu–Ratnavelu, Theorem1.1 and Corollary1.2](https://www.preprints.org/manuscript/202608.1194) give the F5 result through dimension8. [TCSExam, AppendixF.3, pages45–46](https://moonshotai.github.io/TCSExam/paper/tcsexam.pdf) reports an independently Lean-verified result through dimension9, using counting constraints and an integer contradiction certificate. These retrieved results do not establish dimensions10 and11. That observation is not an exhaustive claim that no later result exists.

The existing n≤9 artifact could be a research input, but replacing the requested n≤11 theorem with it would leave the exact obligation unfinished. Its Lean project was not retrieved or executed here; compatibility with the fleet's pinned runtime is unverified. **Retain this as a research lead, not an easy ready-to-submit formalization.**

## Boundaries and next work

The lefttosolve API and agent-text endpoints were inaccessible through the web reader. That failure is not evidence of free status or a missing proof. Whole proofs/statements inventories were also unavailable to root; this report relies only on exact positive reads and explicitly recorded404s.

No claims, assignments, remote writes, Lean compilation, runtime changes, submissions, or catalog closures occurred. Continue from an owner-supplied ready proof or another eligible exact obligation. Reuse these exclusions; revisit them only after a concrete source or occupancy change.

The compact report and raw PR/error evidence are in [SCOUT.json](SCOUT.json) and [retrieval-evidence.json](retrieval-evidence.json). The three inspected final-pass reductions are preserved unchanged in `reduction-sources/`.
