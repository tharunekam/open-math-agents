# Continuing exact proof work

This isolated branch records exact finite proofs and a completed Green14 optimization experiment.
It does not create target claims, change fleet leases, submit normal proof PRs, or
alter the official checker. Results must be read from the actual completed run.

## Existing finite obligations

The two files in `finite/` implement the registered H1 statements:

| Target | Exact scope | Independent literal checks |
|---|---|---:|
| `oeis-a276825.R1.H1` | Every integer 2 through 300 is a positive cube plus a positive integer with at most two prime factors, counted with multiplicity. | 299 |
| `oeis-a387940.R1.H1` | For every integer 1 through 300 there is a squarefree semiprime k with n²+k a square. | 300 |

The unbounded H2 statements and parent conjectures are separate obligations.
`run_finite.py` binds exact source, reduction, statement, checker, linter and runtime
identities, then runs the unchanged `tools/check.sh`. Acceptance requires its actual
exact-target verdict and allowed-axiom report. The original check is run [46373481396](https://github.com/tharunekam/open-math-agents/actions/runs/46373481396), at exact head `29295efc39dfda3a54f5508f48629fef2c1f7b51`. A276825 was accepted in 22.668 seconds with only the three standard permitted axioms. A387940 was rejected because the original semiprime `decide` terms had no synthesized `Decidable (Nat.IsSemiprime k)` instance.

The current A387940 source changes only those 300 semiprime fields. Each uses `Nat.Prime.mul_isAlmostPrime_two` with the existing two literal prime factors and two kernel-decided primality proofs. Its source SHA256 is `f0f1d74bd6ecb8f352fc8962c57ef871d36dd6e95881cc6230d73f76afb60bed`. All witnesses, Squarefree fields, square identities, theorem type and bounds remain unchanged. The repaired source requires its own actual checker result. The current workflow runs only this failed obligation; it does not rerun accepted A276825 or the completed cache comparison.

Reproduce the independent narrow repair audit, including all 300 literal prime products and square identities, with:

```bash
python3 research/continuation-proof-review/finite/repair/audit.py
```

The original `review_proof_sources.py` and `PROOF_SOURCE_REVIEW.json` are historical records of the first source pair. Their exact original proof bytes remain available at commit `29295efc39dfda3a54f5508f48629fef2c1f7b51`. That original script is intentionally frozen to those hashes.

## Completed Green14 cached convolution pilot

The `cache/` pair compares the authenticated cut82 diagnostic with a 251-byte
algorithm change. It caches the convolution used to select a candidate progression;
erasing one possible red point updates that count by subtraction. The selector,
raw-action validity checks, closure proofs, endpoint, options and type guards are
unchanged. The independent source review gives the algebraic invariant and checks
the original sources can be recovered exactly by reversing the edits.

The completed job built the original registered reduction chain after clearing only its
generated object namespaces. It then compiled baseline and candidate in separate
processes on the same hosted machine, each with a 300-second cap and the same
Lean flags. Each must produce four complete, correctly named allowed-axiom reports.
Actual source, log, resource, runtime, and object fingerprints are retained.

This pilot proves only its printed conditional endpoint and its unconditional
cut82 fact. Its `CutEvidence` parameter remains explicit. The already completed
215-cut modular certificate is separate. Runtime improvement, if observed in this
pair, does not establish a whole-target speedup or ordinary publication acceptance.

The actual paired result was 23.871 seconds / 9,951,576 KiB for baseline and 23.467 seconds / 9,958,620 KiB for the cache candidate. Both exact checks passed. A single 0.404-second difference does not establish a repeatable performance benefit, and peak memory increased slightly. No larger cache benchmark is planned from this result; the original four-bit implementation remains the publication preference.

All jobs use read-only tokens and do not save or overwrite the shared cache.
