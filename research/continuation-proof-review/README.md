# Continuing exact proof work

This isolated branch checks concrete next candidates and a Green14 optimization.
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
exact-target verdict and allowed-axiom report. The branch initially contains
independently reviewed source; the workflow supplies the compiler result.

Reproduce the independent literal-witness review from a checkout with:

```bash
python3 research/continuation-proof-review/finite/review_proof_sources.py --proof-dir research/continuation-proof-review/finite
```

## Green14 cached convolution pilot

The `cache/` pair compares the authenticated cut82 diagnostic with a 251-byte
algorithm change. It caches the convolution used to select a candidate progression;
erasing one possible red point updates that count by subtraction. The selector,
raw-action validity checks, closure proofs, endpoint, options and type guards are
unchanged. The independent source review gives the algebraic invariant and checks
the original sources can be recovered exactly by reversing the edits.

The job builds the original registered reduction chain after clearing only its
generated object namespaces. It then compiles baseline and candidate in separate
processes on the same hosted machine, each with a 300-second cap and the same
Lean flags. Each must produce four complete, correctly named allowed-axiom reports.
Actual source, log, resource, runtime, and object fingerprints are retained.

This pilot proves only its printed conditional endpoint and its unconditional
cut82 fact. Its `CutEvidence` parameter remains explicit. The already completed
215-cut modular certificate is separate. Runtime improvement, if observed in this
pair, does not establish a whole-target speedup or ordinary publication acceptance.

Both jobs use read-only tokens and do not save or overwrite the shared cache.
