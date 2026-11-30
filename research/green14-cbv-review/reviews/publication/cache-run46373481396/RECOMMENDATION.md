# Cached-convolution result: checked, without a material performance benefit

Both exact guarded cut-82 sources passed in
[run 46373481396](https://github.com/tharunekam/open-math-agents/actions/runs/46373481396),
cache job 141695495472, at commit
`29295efc39dfda3a54f5508f48629fef2c1f7b51`.

| Measurement | Original baseline | Cached convolution | Cached minus original |
| --- | ---: | ---: | ---: |
| Actual compiler exit | 0 | 0 | — |
| Runner elapsed seconds | 23.871 | 23.467 | −0.404 (−1.69%) |
| GNU time elapsed seconds | 23.85 | 23.44 | −0.41 |
| Maximum RSS, KiB | 9,951,576 | 9,958,620 | +7,044 (+0.071%) |
| Guarded source bytes | 396,786 | 397,037 | +251 |

Each source produced exactly four complete, distinct expected axiom reports:
the conditional endpoint theorem, the private checked cut-82 fact, and their two
typed guards. Every report used only `propext`, `Classical.choice`, and
`Quot.sound`. Neither compiler log contained an error or `sorryAx`. Both ran in
fresh processes on the same runner with `-j1 -DElab.async=false -M10000` and a
300-second limit.

The 0.404-second difference is small and comes from one sequential pair, with the
baseline first. It does not establish a repeatable improvement, and peak memory
increased slightly. The extra cache is mathematically valid and the exact
candidate now has a successful kernel-checked cut, but this result does not
resolve the one-file publication bottleneck.

**Recommendation:** preserve the checked source and result, keep the original
four-bit implementation as the publication preference, and do not spend a
separate approximately 20-minute terminal-2044 run on this cache change. Continue
the owner’s existing canonical terminal/reduction route. No additional cache
variant or repeated timing run is proposed from this evidence.

The artifact ZIP (15356070748) was authenticated against GitHub's digest entirely
in memory: 268,310 bytes, SHA256
`9e1004fb23e8c45609a20b770acc4814738d625c7d10510e53769e25435783cd`.
Exact sources, raw logs, timing files, provenance and results are retained here.
`audit_results.py` independently cross-checks the source bytes, pinned runtime,
named reports, process exits and result hashes. The emitted object hashes are
reports from the exact pinned runner; objects were intentionally omitted from
the artifact, so they were not independently rehashed from the archive.

This test establishes an unconditional proof of the same finite cut-82
obligation and a conditional endpoint theorem with explicit `CutEvidence`. It
does not establish the entire H1 in the normal one-file checker. Both
`full_target_proved` and `official_acceptance` remain false.
