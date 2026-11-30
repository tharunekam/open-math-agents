# Independent review: three finite w01 candidates

This is a source and eligibility review, not a proof or target claim.

The exact-file and closure audit used owner-repository main `bd52a2fbaba43da1b990159816cfa1637ca36f15`. All three targets lacked exact and parent proof files; each had only its existing R1 reduction, no child reductions of H1, no matching open proof PR, and no mention in the prior CONTROL snapshot (revision 211), historical verified ledger, or status overrides.

## Coordination changed after the audit

At CONTROL commit `c46343dc50e28b5290c238ca5e83772952cc5170`, revision 216, observed 2026-11-30 05:21:45 UTC, **w01 generation 7 is occupied** by `w01-exact-finite-20261130T0520Z`, which already owns **oeis-a350012.R1.H1**. The worker lease began at 05:18:24 UTC. The recorded heartbeat is 05:20:35 UTC and expiry is 06:50:35 UTC. w02 generation 7 is also occupied.

This reviewer and the requesting root acquired no worker or target lease. Earlier absence checks do not establish current availability. Do not claim or develop these targets without a fresh coordinated admission.

## Candidates

1. **oeis-a338686.R1.H1:** for 1 <= n <= 200, represent n as x^5 + y^2 + floor(z^2/7), with x natural, y >= 1 and z >= 2. A complete witness search fits in 1,512 small triples. Explicit witnesses and ordinary norm_num should suffice. Source: https://oeis.org/A338686. The source records prior computational verification through 2*10^9; this would be a finite formalization only.

2. **oeis-a350012.R1.H1:** for 1 <= n <= 200, find natural x,y,z,w with 8*x^4 + 2*y^2 + z^2 + 4^w = 2*n. A complete search fits in 4,500 small quadruples. This is **now owned by the live w01 run**. The multiplication by two correctly preserves the source's exact rational quotient. Source: https://oeis.org/A350012/internal. The source records prior computational verification through 10^6.

3. **oeis-a072341.R1.H1:** for 1 <= n <= 60, find k <= n with k*sigma(n)+1 prime, where sigma is the sum of positive divisors. This needs concrete divisor evaluation and primality, so it is a secondary option. The exact repository statement was read; direct external source fidelity remains incomplete because the OEIS entry was inaccessible.

For every candidate, the unbounded H2 and parent conjecture remain outside the proposed scope. No witness table, Lean proof, compiler run, or official verdict was produced by this review. Exact definitions, source blobs, full ownership hashes, PR changed-file evidence, and ledger pins are in `w01_candidates.json`.

Preserve this packet on an independent review branch. The live owner can reuse the A350012 source review for its already leased target; future selections require fresh proof, closure, PR, ledger, and ownership checks.
