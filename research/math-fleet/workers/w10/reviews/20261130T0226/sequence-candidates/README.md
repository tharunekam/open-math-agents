# Sequence candidate audit — November 29, 2026 (Central)

**No unoccupied complete target is recommended from this bounded pass.** The strongest accessible candidates were already proved or covered by exact-file pull requests. No claim, proof development, compilation, submission, or remote write occurred.

The upstream snapshot is `lefttosolve2/open-math-agents@1802130f1dd8e2b387fb77e9475d80218d2ddf04`. [AUDIT.json](AUDIT.json) records source identities, successful and failed reads, exact-file PR evidence, scope limits, and restart conditions.

## Shortlist outcomes

| Exact target | Outcome | Evidence |
| --- | --- | --- |
| `oeis-a378312` | Already has a complete formal proof in current-main path history | [Commit 9bcd8618](https://github.com/lefttosolve2/open-math-agents/commit/9bcd8618f3b7a79e4dc5b81fa641c78404facdfb) by CydeWeys adds exactly the 1,186-line proof; blob `eaa0cb00f840a1be8f9344e7359d5cef8df24f8a` |
| `oeis-a131883` | Genuine known arithmetic root, but occupied | Open [PR112549](https://github.com/lefttosolve2/open-math-agents/pull/112549) adds exactly the 223-line root proof, blob `311d851b1f1a247177a96ad7fb7794429d2cf987`; PR96934 is also open |
| `oeis-a121177` | Occupied | Four open PRs found; [PR125862](https://github.com/lefttosolve2/open-math-agents/pull/125862) adds exactly the 17-line root proof, blob `942626eb59bce70b8c138090803d76c4a6b3598b` |
| `oeis-a351927.R1.H1` | Occupied finite certificate | Three open PRs found; [PR123592](https://github.com/lefttosolve2/open-math-agents/pull/123592) adds exactly the nine-line proof, blob `52e6558dc2606f4049c9836694e29763acd64692` |

The bounded commit-path endpoint worked even though the full proof-tree response was unavailable. For A378312, the latest path change reachable from the pinned upstream head adds the proof; it is not an inferred absence based on a failed read. For the three occupied candidates, the PR changed-file endpoints confirmed the exact proof filenames. These findings are sufficient to exclude duplicate development; no further repeated status scan is needed.

The [primary OEIS A378312 entry](https://oeis.org/A378312) attributes confirmation of the Möbius/prism cyclic-cut formula to Andrew Howroyd in May 2025. The [A131883 entry](https://oeis.org/A131883) records Max Alekseyev's proof connecting interval minima of Euler's totient to record maximal inverse-totient values. These are known-result formalization opportunities, not claims of new mathematical discovery; both now have prior formal work to preserve.

## Two apparent easy routes fail the quality requirement

- The local cached `oeis-a398367` statement hard-codes its sequence to values 1 and 2 and asks positivity. That does not formalize the catalog's asymptotic carousel-process conjecture. A simple positivity proof would not establish the intended result.
- The local cached `oeis-a396354` definition is the claimed polynomial expression, and its target repeats that expression. Reflexivity would not prove the actual unsatisfiable-SAT-formula count.

These observations concern the exact locally inspected source files. Their current remote statement identities were not independently established; do not silently generalize the source diagnosis to changed upstream files.

## Remaining known roots and limits

The initial cached w10 page leaves substantial roots involving bounded-degree tree packing, normalized prime gaps, smooth shifted primes, the Pollack–Pomerance asymptotic, three powerful summands, and Hall's divisor-density theorem. No short complete Lean-ready route was established for them. The separate cached `next-known-rest.json` contains additional entries: this audit is a bounded candidate pass, not an exhaustive current catalog classification.

The live problem API and agent brief were inaccessible through the available web reader. A single path-history read for `oeis-a289740.R1.H1` also failed internally. Neither failure establishes availability or absence. Empty proof-path history alone does not clear pending PRs, semantic duplicates, reduction closure, or external claims.

## Continuation

Prefer a genuinely eligible exact obligation from a newly merged reduction after a current duplicate check, or a substantial known theorem with a concrete feasible missing implication. Do not reopen the occupied targets above without a real change in PR disposition and exact-file/claim evidence. Preserve the prior authors' work and avoid constructing alternative root proofs simply because the cached catalog still says `solved: false`.

This scout is available for independent review once root selects and owns a viable target.
