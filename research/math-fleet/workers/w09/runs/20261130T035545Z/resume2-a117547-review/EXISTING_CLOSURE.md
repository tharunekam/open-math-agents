# Existing closure audit: oeis-a117547

**Verdict: the existing H1/H2 proofs and reduction already logically close the full parent statement. A new parent assembly would duplicate that work. Record the exclusion and release the target.**

This independent audit is pinned to `tharunekam/open-math-agents` main commit `83d0efa3378f257e3661bac0f1294fbb21569c6c`. All four local inputs reproduce their recorded Git blob IDs exactly. No other repository, external credit website, or live database was read.

## Exact target and complete coverage

The root defines `a n = Nat.nth isTerm (n - 1)`, where `isTerm k` means that `2 * k^2 + 1` is a natural perfect power with exponent at least two. Its conclusion is the conjunction of the integer recurrence for every `n > 5` and the stated integer power-series identity.

| Existing file | Exact obligation or conclusion |
| --- | --- |
| `proofs/oeis-a117547.R1.H1.lean` | `OMA.solution : OMA.R_oeis_a117547_R1.H1` |
| `proofs/oeis-a117547.R1.H2.lean` | `OMA.solution : OMA.R_oeis_a117547_R1.H2` |
| `reductions/oeis-a117547.R1.lean` | `main : H1 → H2 → type_of% @OMA.S_oeis_a117547.main` |

There are exactly two reduction hypotheses. H1 handles even `k` and an odd prime exponent, concluding `k = 0`. H2 handles odd `k` and prime exponent congruent to one modulo four, concluding `k = 11`. The existing proof declarations match the exact qualified types. The reduction consumes both and concludes both parent conjuncts. No H3 or other remaining reduction hypothesis exists.

Both proofs import the exact reduction and Mathlib, with no direct use of the parent or reduction `main`. The reduction references the parent only through `type_of%` in its result type. The statement has its expected upstream `sorry`; the proof and reduction sources contain no `sorry`, `admit`, new `axiom`, `native_decide`, `unsafe`, or `opaque` token outside comments and strings. This does not replace an elaborated dependency or axiom audit.

## Automatic closure and eligibility

I independently fetched and read `lib/ledgercore.ts`, exact blob `e774e280a2c1bcff92e9596b0feaae8d80a80082`, and verified that the saved full source reproduces that blob. Its registration code creates H1 through Hn for an accepted reduction. Its closure loop requires every registered step to have **first credit with polarity `proof`**, checks that the parent has no first credit, then creates the parent's proof credit and continues upward. The implementation therefore supports closure without a standalone parent proof file. The registration and first-credit conditions are preserved in this report; live ledger entries were not queried.

Step 3 under “First iteration and recurring iterations” in `research/math-fleet/docs/OPERATING_PROTOCOL.md` expressly requires checking merged solutions and automatic parent closure, and states that a missing parent proof file alone is insufficient. The fetch on `research/math-fleet-control` reported full-file blob `bcf87a44e84cc8084eb15792c43499d4d09e7bde`; the returned source excerpt is saved and separately hashed.

## Action and verification limits

Exclude `oeis-a117547` because the pinned main snapshot already supplies the complete reduction with both exact proof files. Release the target whose lease commit root reported as `3f566f4135e8bc587e8323638703ab33ef58e689`. Do not publish a duplicate root assembly candidate or PR.

No candidate was created and this reviewer made no external writes. No fresh Lean compilation, kernel check, axiom audit, historical CI verification, or live credit verification was performed. The separate proof files share the standard `OMA.solution` name; this audit establishes logical composition, rather than claiming that a combined-import module was compiled. The reported absence of a standalone parent proof was not independently re-queried because it does not affect the duplicate-work conclusion.

Exact paths, hashes, inspected source conditions, and verification limits are recorded in `EXISTING_CLOSURE.json`.
