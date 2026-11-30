# W06 second hosted run: independent evidence review

**Verdict: all nineteen named source declarations and thirty-eight paired source/guard axiom reports pass. The batch is `kernel_checked`, and the observed GitHub conclusion is `success`.**

## Exact evidence binding

- Repository `tharunekam/open-math-agents`; branch `research/math-fleet/w06`; [run 46357744652](https://github.com/tharunekam/open-math-agents/actions/runs/46357744652), attempt 1.
- Workflow commit `64edc176203c540b494756f3ac89ca6fbed96fe8`; source commit `c2ecb1d3aa578007613629f8b3155974963de942`.
- Artifact ID `15349591060`; ZIP SHA-256 `2d6377e412c20878bd3b49a18b1c5910b6b84b92922c6b0650daf783a82001ed`.
- Request SHA-256 `573c5c3154e722d4a9e3f4d923ba0f4d531117798d9740433adeb996fd8d1955`.
- Verification key `7c0a870386721c38e0cea785748230790d69744d20676561b01b333b54fb8a03`.

The review independently verified all 37 manifest entries, the exact 38-file set, each ZIP member against extracted bytes, canonical paths, uniqueness, and absence of symlink entries. All eight input Git blobs were independently read at the immutable owner-repository commit and matched the actual source/guard bytes and SHA-256 values. Each also equals its locally published source bytes. The assembled compiler input and generated paired audit suffix were reconstructed exactly.

## Actual accepted declarations

| Module | Source declarations | Paired axiom reports | Compiler exit |
|---|---:|---:|---:|
| `potential-schedule` | 6 | 12 | 0 |
| `incidence-second-moment` | 4 | 8 | 0 |
| `variance-cuts` | 5 | 10 | 0 |
| `h2-budget` | 4 | 8 | 0 |

Every report is complete and unique by exact qualified declaration name. The actual compile logs, each module’s `axioms.json`, and `result.json` agree. All accepted transitive axioms lie in `{propext, Classical.choice, Quot.sound}`. No accepted log contains `sorryAx` or a compiler error. Each recorded command is the fixed `lake env lean` invocation with the expected path and 600-second timeout; none timed out.

The potential and incidence sources are the repaired exact versions, with the same literal guard bytes as the first attempt. Their earlier rejected logs and transitive `sorryAx` reports remain preserved; this successful run does not relabel the earlier attempt. The four uniform-payment and five CRT declarations were not recompiled. Together the two audited runs support **28 distinct named source declarations and 56 paired accepted axiom reports**, with no duplicate prefix counted as a new result.

## Stable environment and boundary

The before/after runtime records are byte-identical and match the first audited run: Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, public build environment `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, all nine package revisions, and the manifest hash. The workflow and adapter hashes remain the independently reviewed deployment hashes. The trigger fence changed only the w06 request file.

This audit accessed the owner repository and exact session artifacts only. A bounded scan found no strong credential-token or private-key pattern in the exact 38 artifact files. It does not extend that finding to unexamined sources.

## Limits and reviewer disclosure

The artifact reviewer authored `variance-cuts`; a separate agent reviewed that source before compilation. This report checks the actual hosted compiler evidence and its provenance. It does not present the reviewer as an independent mathematical author-reviewer for that component.

The accepted evidence establishes the named helper statements at the recorded hashes. It preserves `official_checked = false` and `catalog_acceptance = false`; it does not prove either original Erdős target or claim end-to-end novelty. The newly authored finite factor-cut bridge was not part of this run and remains uncompiled. The normal trust boundary of the reviewed hosted adapter and pinned public compiler/library artifacts remains.

The accompanying JSON records all declaration/guard names, exact input bindings, log hashes, runtime revisions, and the complete verified manifest. No new compiler run or repository mutation was performed during this audit.
