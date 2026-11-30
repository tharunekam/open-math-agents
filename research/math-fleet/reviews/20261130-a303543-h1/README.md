# A303543 H1: independent source and hosted-verdict review

The exact finite target `oeis-a303543.R1.H1` passed independent arithmetic and statement review and the unchanged official checker. The source gives valid witnesses for every integer from 2 through 300. This completes the finite H1; the unrestricted H2 and parent conjecture remain open.

## Source, exact statement, and actual receipt

The reviewed [proof PR 33](https://github.com/tharunekam/open-math-agents/pull/33) has head `bc6e24c9da95c40cd1653fab57a2726c878b015e`. Its proof SHA-256 is `d7ba19286c061a51e5ef22f2a5d39023e72de7ec9dd1810bfadb2e23435dead5` and Git blob is `8cc64ba264829e65469624e8b5dd7094ba849a9f`. The actual workflow merge `e9a87cd67e4074576da355fd6156c66d70654c25` contains the same proof blob and changes only this proof from its fixed base `9b070864d45f608dd5f3a25c4c9df7e217fbebbe`.

The registered proposition says that for every natural `n <= 300`, if `1 < n`, there are natural `a, b, k, m`, with `k > 0` and `m > 0`, satisfying `a^2 + b^2 + catalan k + catalan m = n`. An independent recurrence computes the Catalan values and validates every literal witness in its actual branch. A second sumset enumeration covers the same 299 integers.

[Normal checker run 46373856024](https://github.com/tharunekam/open-math-agents/actions/runs/46373856024), job `141696689312`, completed successfully. The downloaded original artifact `15354954724` is included byte for byte. Its ZIP SHA-256 is `ff2d782c213c4ee0d58ff097b1a77a38e1f028fc0fb3f55c68d763d7d0999d99`, matching GitHub's artifact digest. Its actual verdict is `accepted`, for the exact target `OMA.R_oeis_a303543_R1.H1`, with the single axiom report `propext`, `Classical.choice`, `Quot.sound`.

The checker and linter snapshots match the previously reviewed main versions byte for byte. The checker appends a root-qualified statement guard and rejects forbidden axioms. The normal workflow archives only `verdict.json` and `pr.txt`; it does not archive the full generated compilation unit. Consequently the expected guard in the audit report is reconstructed from the frozen checker, not presented as a captured runtime file. The source snapshots here are independently retrieved Git objects.

## Reproduce the independent reviews

From this directory, run:

```sh
python audit_source.py
python audit_hosted.py
```

These replay exact integer arithmetic, source identities, and the downloaded receipt's bindings. They do not run a new Lean compilation. The native acceptance claim comes from the linked actual workflow and its preserved verdict.

`SOURCEREVIEW.md` explains the complete finite proof and the remaining scope. It also proves that any fixed finite collection of Catalan shifts misses infinitely many integers, by the Chinese remainder theorem and the obstruction to a sum of two squares at primes congruent to 3 modulo 4. The five Catalan values used in H1 already fail at 562, although `562 = 5^2 + 20^2 + C_3 + C_6`. This does not refute the unrestricted conjecture.

## Adoption

This is an additive independent review proposal into the live w02 owner's research branch. It does not change the candidate proof, worker state, leases, CONTROL, checker, workflow, reduction, or catalogue. The source snapshots and verifier snapshots are evidence under this review directory. The owner retains responsibility for current admission, retargeting the proof PR to main, and the final merge at the verified head. No repository-acceptance event beyond the observed successful run is inferred from this review.
