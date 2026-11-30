# Independent intake review: uniform payable residue

**Pass: the published intake preserves the reviewed source and all four original types, and passes the exact w10 adapter's input-policy and root-reference checks. Kernel status remains uncompiled.**

Repository: `tharunekam/open-math-agents`.
Published input commit: `b8df61e89d697685a3bcd8e0ffdc637039433280`.
Verifier implementation: `23d1ce8a6dbfe829ad749cb226b05e92c54b0160`, adapter blob `d53a17bf75a46212c8b9df658bfbea31e96bc28f`.

| Input | Git blob | SHA256 |
|---|---|---|
| `source.lean` | `bd69e86ce691d2d8aad3518a4188033da6ac501e` | `ffe0e60bbe0d773432fdbeda8eeac827fbb9932ec149eca68c33f400c9e2614f` |
| `guard.lean` | `e19a9dc4bda81c4428539760704668230e742c03` | `a635b85ef1f7c3ea0d88e0d3466432ca12e17a60e6dd193699e9b43dca8392bc` |

Both files are under `research/math-fleet/workers/w06/runs/20261130T040719Z/uniform-payable-residue/verifier-input/`. Each remote file was fetched from the exact commit, compared byte for byte with the local published copy, and checked against its Git blob identity.

`source.lean` is unchanged from the mathematically reviewed standalone source. `guard.lean` differs from the reviewed guard appendix only by deleting exactly its eight `#print axioms` commands; all four named guard declarations, explicit types, and root-qualified applications remain unchanged. The verifier generates those eight audit commands itself.

A pure invocation of the reviewed adapter's `assembled_bytes` accepted both files and all four declaration/guard pairs. The resulting assembled SHA256 is `14be7b36224e5ea25632a6be96ceb3fb03b5cd86f7afb1cd041738dd8641db53`; its generated audit suffix SHA256 is `5358b480ab800d89ba217d8ee2d2c0661104dd2ad626169ac548e6eabee763ec`. This was an intake compatibility check, with no Git subprocess, network action, workflow rerun, or Lean invocation.

The source mathematical conclusions and limitations are those in `UNIFORM_PAYABLE_RESIDUE_INDEPENDENT_REVIEW.md`. Any later `kernel_checked` claim must come from the actual hosted compiler evidence for these exact bytes and all eight actual axiom reports. This report does not authorize changing the current w10 owner's branch or request.
