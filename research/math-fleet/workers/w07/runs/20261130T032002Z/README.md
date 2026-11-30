# A086811 continuation: integrality reconstructed; sign problem still open here

This checkpoint resumes the expired w07 research run in **tharunekam/open-math-agents**. All repository reads and writes in this run were confined to that repository. Primary mathematical publications were consulted to verify the result's status and exact normalization.

## Material result

There is now a complete ordinary mathematical argument for the **integrality conjunct** of the exact repository statement, covering every natural number `n >= 2` and every prime `q > n`. The saved even-index argument passed independent review; the new odd-index argument also passed independent review. The proof is recorded in `review/REVIEW.md` and `odd/ODD_INTEGRALITY.md`, with separate hash-bound review reports.

The result is **known mathematics**, not a newly solved conjecture. Sherry Gong's 2009 paper proves integrality of `f_n = e_n*n*prod_(p<=n)(p+1)`. The normalization calculation in `odd/ODD_INTEGRALITY.md` identifies that quantity exactly with the repository's `b(n,q)`, including the exceptional modified cyclotomic series at index 1. The published Gallot–Moree–Hommersom paper explicitly credits Gong in its concluding Remark (2011, p.204).

The exact repository target asks for **both** integrality and nonnegativity. No argument in this checkpoint proves nonnegativity. For example, at `n=3,q=5,d=2`, the individual contribution to the numerator `2*b` is `-9`, even though the total is `12` and `b=6`. Parity cancellation supplies no termwise positivity argument.

## Proof and formalization decisions

For even indices, pair the odd-weight divisors using an odd prime between `n/2` and `n`. The paired cyclotomic coefficient sums agree as integers. Their weights sum to an even number. A useful simplification is that only `4 | d` and the vanishing linear coefficient are needed; full 2-adic valuation machinery can be avoided.

For odd indices, the proof uses two successive pairings in characteristic two. The first reduces the residue to a sum over squarefree divisors; the second cancels those divisors. Restricting the second pairing to squarefree divisors is essential when the second prime occurs with higher exponent in `M`. The prime-existence input is the published 2011 Lemma 10, with the small cases handled explicitly. It is a real formalization dependency, not an assumed Mathlib theorem.

The additional uniform argument in `odd/PARTITION_INTEGRALITY.md` covers all indices in one construction and uses only Bertrand's postulate. It expands the coefficient into a finite sum over partitions, chooses an odd prime absent from each normalized partition, and toggles that prime in the admissible divisors. The toggle swaps the two integer binomial products and preserves odd weights, so the relevant sum is even. This avoids the stronger prime-gap input but requires more finite-partition infrastructure in Lean. Neither route is claimed to be Gong's original proof, which was not retrieved in full. Its separate review report records the final independent verdict.

The independent reviewer also verified a simpler weighted version: pair **all** admissible divisors `d,p*d`, not just those with odd weight. For the equal partition contributions `F_d=F_(p*d)`, their contribution to `2*b` is `(p+1)*(M/(p*d))*F_d`, an even integer because `p` is odd. This removes the preliminary odd-weight filter and gives an integer contribution to `b` for each partition directly. The frozen source proof remains valid; the review JSON records this additional corollary.

`lean/ParityPairing.lean` contains six generic finite-sum and algebraic lemma drafts without proof placeholders. **It has not been compiled.** It does not implement the cyclotomic identities, divisor partitions, complete integrality theorem, or sign assertion. `lean/LEAN_HANDOFF.md` lists those remaining bridges and the inspected runtime limitations.

## Reproducible finite checks

Run from this directory:

```bash
python3 cyclotomic_audit.py --max-n 32 --output audit.json
```

Python 3 and SymPy are required. Optimization is explicitly rejected so Python cannot silently disable the audit assertions. The recorded normal run exited 0; the `python3 -O` negative check exited 1 before writing a report.

The run checks both auxiliary-prime choices at every index from 2 through 32. It compares coefficients 0 through 32 of 160 cyclotomic polynomials against SymPy, checks 53,320 reciprocal prefixes, 3,972 even-index pair orbits, 4,594 odd first-stage pairs, and 1,362 squarefree second-stage pairs. The complete output is `audit.json` and the summary is `audit.log`. These finite checks validate implementation and examples; they do not prove the universal theorem or nonnegativity.

The separate `odd/partition_audit.py` audit uses exact integer partition/binomial arithmetic for the fixed range `n=5..16`. It checks 903 partitions, 1,745 admissible two-element orbits, and 3,490 exact factor swaps, and reconstructs all twelve weighted values. Its JSON and log preserve the fixed scope. The primary auditor received independent source and output review; the partition audit is supplementary finite evidence for the separately reviewed ordinary proof.

## Verification boundary and continuation

The current environment had no discoverable Lean/Lake/Elan installation in its approved locations and approximately 565 MiB free on the workspace filesystem. No bootstrap was attempted. The existing verifier owner has a live independent run; its branch and request were not changed.

The next executable step is to compile the exact generic draft under the existing pinned runtime, preserve the actual compiler log, and add statement guards and axiom audits. Then formalize the normalization and polynomial/divisor bridges. Full-target submission remains blocked by the unproved nonnegativity conjunct and incomplete live target eligibility. There was **no new proof submission, official checker acceptance, catalog closure, or merge** in this run.

The prior main subchat was not reachable through the current collaboration session, and prior-chat retrieval was disabled. Progress was recovered from the shared control branch and worker checkpoints. `HANDOFF.json` gives the coordinator and verifier exact next actions without assuming a conversation ID or altering any timer.

## Primary sources

- [Exact repository statement](https://github.com/tharunekam/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/statements/oeis-a086811.lean), blob `31c3f3fbfa261b0c95488b7a0810278c0473b284`.
- Sherry Gong, [On a problem regarding coefficients of cyclotomic polynomials](https://doi.org/10.1016/j.jnt.2009.04.008), *Journal of Number Theory* 129 (2009), 2924–2932. Publisher abstract retrieved; full original proof was not retrieved.
- Gallot, Moree, Hommersom, [Value distribution of cyclotomic polynomial coefficients](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf), *Uniform Distribution Theory* 6 (2011), 177–206. Lemma 10, Theorem 4, and concluding Remark supply the precise prime, normalization, and prior-result references. P5 records the separate sign question as of that publication.

The ordinary integrality reconstruction is reviewed research. The Lean files remain drafts, and the full catalog target remains unresolved by this work.
