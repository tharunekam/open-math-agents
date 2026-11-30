# Verified results from the resumed w06 run

Updated 2026-11-30T04:00:45.580594Z. Repository scope: **tharunekam/open-math-agents only**.

**3 exact existing catalog obligations have passed the unmodified repository checker and are merged into main.** Each was independently reviewed against the exact final proof bytes. No parent conjecture is claimed solved.

| Exact target | Result | Merged PR | Checker |
|---|---|---|---|
| `oeis-a349661.R1.H1` | All 200 cases of the existing finite representation obligation. | [#1](https://github.com/tharunekam/open-math-agents/pull/1) | [accepted run](https://github.com/tharunekam/open-math-agents/actions/runs/46347741858) |
| `oeis-a108068.R1.H1` | Six factorial-product representations are attained, at n=720. | [#2](https://github.com/tharunekam/open-math-agents/pull/2) | [accepted run](https://github.com/tharunekam/open-math-agents/actions/runs/46348475769) |
| `Erdos853.erdos_853.parts.i.R1.H1` | Every positive even gap occurring implies the least missing gap tends to infinity. | [#4](https://github.com/tharunekam/open-math-agents/pull/4) | [accepted run](https://github.com/tharunekam/open-math-agents/actions/runs/46349447897) |

## What the proofs establish

The A349661 proof supplies explicit nonnegative witnesses for every integer 1 through 200 in the equation 2*x^4 + 2*y^2 + z^2 + 4^w = 2*n. Interval splitting covers the entire stipulated domain; ordinary norm_num constructs the proofs. Its actual axiom audit uses only propext. The unrestricted all-n conjecture remains open.

The A108068 proof uses n=720. A proved factorial bound excludes indices at least seven, reducing the original 721-by-721 finite domain to 7-by-7. Kernel reduction verifies exactly the six ordered pairs (0,6), (1,6), (3,5), (5,3), (6,0), and (6,1). It does not prove that six is a universal upper bound.

The Erdos853 proof first connects consecutive primes to adjacent indices of the prime enumeration. It shows the set of missing positive even values is always nonempty. Given any bound b, it chooses one occurrence index for each positive even value below b and takes their finite maximum. All later prefixes contain those values, so their least missing value is at least b. The antecedent that every positive even gap occurs remains unproved. The actual axiom audit lists only propext, Classical.choice, and Quot.sound.

## Erdős396: two independently reviewed ordinary results

The fixed-progression obstruction is a complete ordinary proof: every arithmetic progression of positive modulus contains arbitrarily large failures for every fixed positive window length. A prime q larger than twice the modulus permits a bounded multiplier t with qt in the prescribed progression, while 2t<q ensures zero binomial valuation at q. The window contains q, so divisibility fails. This rules out an eventual guarantee on every endpoint of a fixed finite CRT class; successful subsequences and adaptive selection remain possible.

The new finite carry-counting lemma retains all residue choices that guarantee payment of a specified prime power. A two-state digit recurrence gives exact counts. For exponent one and d quotient digits, the fraction of unit-quotient classes that do not guarantee payment is exactly (1/2)*((p+1)/(2*p))^(d-1). The matrix formula and converse using isolated high digits were independently proved and exhaustively checked on small cases. This is a finite local counting theorem, not the missing uniform bound for unfixed primes.

The new progression-obstruction Lean extension and the new counting lemma have not been kernel checked. Their status is explicitly separate from the three accepted catalog proofs above. Complete arguments, independent reviews and audits are in [crt-obstruction/](crt-obstruction/).

## Evidence and continuation

Each target directory contains the exact proof, independent review, original official-verdict.json, complete official-job.log, and PROGRESS.json binding the proof hash, checked head, artifact digest, and observed merge. RESULTS.json is the machine-readable summary. CHECKPOINT.json hashes the preserved files.

The latest inspected main-worker checkpoint was w10 aa7550c488a84189d7aaf8d6af1ece0a7040419d. [REQUEST_TO_W10.md](REQUEST_TO_W10.md) asks the existing owner to consume the obstruction and compile its new helper extension in an available pinned runtime. No live conversation with a previous main subchat is claimed.

Future work must not count these intermediate proofs or the prior boundary-carry certificate twice. The substantive remaining Erdos396 issue is an endpoint-selection argument controlling the unprescribed prime factors at the endpoint height.
