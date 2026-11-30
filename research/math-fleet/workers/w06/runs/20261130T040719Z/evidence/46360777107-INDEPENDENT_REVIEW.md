# W06 third hosted run: independent evidence review

**The evidence supports eleven additional named declarations and twenty-two paired source/guard reports. The batch remains `rejected`, and GitHub correctly reports `failure`.**

## Exact binding

- [Run 46360777107](https://github.com/tharunekam/open-math-agents/actions/runs/46360777107), attempt 1, owner branch `research/math-fleet/w06`.
- Workflow commit `21bd37a571473b1c67ece8c6baa4b33b7a9ca4e3`; source commit `ace7c36348f3b3976e2e3dd35e300f7e42cd6956`.
- Artifact `15350242151`; ZIP SHA-256 `fd42c056b579fdf7b5b77b89f840ab5000f366dd41c7de4a5bdd19e11732301e`. The independently retrieved GitHub artifact digest matches this ZIP.
- Request SHA-256 `8371c04cccd6a2cf16eb9325f60bc7f9b79eacf4dadb7d4c37b08d6fbb4c0a33`; verification key `b6f874834bae25976e4d9cdec27b91596415384a17572cc6a19f438c5a1bf664`.

All 35 manifest entries and the exact 36-file set pass independent byte checks. ZIP members equal the extracted files and have canonical unique paths without symlink entries. All eight immutable owner-repository source/guard blobs match the actual bytes and previously reviewed intake hashes. Every assembled source and generated audit suffix reconstructs exactly.

## Compiler evidence

| Module | Requested declarations | Accepted declarations | Accepted paired reports | Exit | Errors |
|---|---:|---:|---:|---:|---:|
| `leaf-history` | 11 | 0 | 0 | 1 | 26 |
| `matching-damage` | 7 | 0 | 0 | 1 | 3 |
| `factor-pool` | 4 | 4 | 8 | 0 | 0 |
| `parameters-and-credits` | 7 | 7 | 14 | 0 | 0 |

The accepted source/guard reports are complete, unique, and agree across the real compile logs, per-module axiom files, and result record. Their only transitive axioms are drawn from `propext`, `Classical.choice`, and `Quot.sound`. Neither accepted log has a compiler error or `sorryAx`. All four invocations are the fixed `lake env lean` command, with the expected path and 600-second timeout; none timed out.

The leaf-history and matching-damage modules remain rejected. Their full diagnostics and transitive `sorryAx` reports are preserved, and neither receives an accepted axiom file or partial declaration credit. Clean reports for some declarations inside a rejected module do not change this conservative verdict. Repairs require separate exact-byte verification.

The new accepted results are four degree/cut-to-pool statements and seven parameter/credit statements. Together the three audited runs establish **39 distinct requested source declarations and 78 paired accepted axiom reports**. Reused scalar lemmas, old checked factor proofs, and other copied prefixes are not counted again.

## Environment and limits

The runtime records before and after checking are byte-identical and equal to both earlier audited runs, including Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, all nine dependency revisions, and the manifest hash. Workflow/adapter hashes remain unchanged. The trigger delta contains only the request and its two intake-review records.

The artifact reviewer authored the factor/cut source family; a separate agent performed its independent mathematical/source review before compilation. This report checks hosted compiler evidence and its provenance. It preserves `official_checked = false` and `catalog_acceptance = false`, and does not claim either original Erdős target has been proved. The normal trust boundary of the reviewed hosted adapter and pinned public compiler/library artifacts remains.

A bounded scan found no strong credential-token or private-key pattern in these exact 36 files; it makes no claim about unexamined sources. The JSON records all inputs, qualified declaration/guard names, log hashes, failure reports, runtime revisions, and verified manifest entries. No new compiler run or remote mutation occurred during this audit.
