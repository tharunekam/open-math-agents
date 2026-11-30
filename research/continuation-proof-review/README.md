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

The current A387940 source changes only those 300 semiprime fields. Each uses `Nat.Prime.mul_isAlmostPrime_two` with the existing two literal prime factors and two kernel-decided primality proofs. Its source SHA256 is `f0f1d74bd6ecb8f352fc8962c57ef871d36dd6e95881cc6230d73f76afb60bed`. All witnesses, Squarefree fields, square identities, theorem type and bounds remain unchanged. The repaired source passed the unchanged official checker in [run46375358125](https://github.com/tharunekam/open-math-agents/actions/runs/46375358125), at exact support head `e76a477a28e5f3180e0da953c58d078f2ee756d8`: exit0, 40.456 seconds, and the three permitted transitive axioms. That repair workflow ran only A387940; it did not repeat A276825 or the cache comparison.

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

## Clean candidate-head publication gate

Both finite proofs now have authenticated accepted support-run checks. The fleet
coordinator requires a check bound to the actual clean publication commit before
publication is authorized. The current workflow therefore checks these immutable
one-file candidate commits, using separate support and candidate checkouts:

| Target | Candidate head | Exact sole base |
|---|---|---|
| A276825 H1 | `16df41548b5241cecba4692285280ae25ff8825b` | `7ebd31f312e008e4ab3c633acc6b36d22688cd82` |
| A387940 H1 | `c8e1b5557cb93e20fa0bf603a8346e275356be5f` | `7ebd31f312e008e4ab3c633acc6b36d22688cd82` |

`run_clean_finite.py` verifies actual candidate HEAD, sole parent, exactly one
added canonical proof file, committed source bytes and all unchanged official
inputs before running `tools/check.sh` from the candidate checkout. It never copies
an uncommitted proof into that checkout. The receipt separates `workflow_head`
from `candidate_head`; previous accepted runs are not relabeled as checking a
different head. Exact source and input bindings are checked again afterward.

The frozen independent review is `clean/INDEPENDENT_SOURCE_REVIEW.json`. Actual
accepted results for these two candidate heads are still required, followed by
normal PR verification and integration. Workflow path filters prevent evidence-only
updates from repeating the checks. No additional cache experiment runs here.
