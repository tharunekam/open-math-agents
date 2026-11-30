# Seventh hosted run: independent evidence review

**Evidence integrity audit PASS. All four complete modules are REJECTED, so this run adds zero accepted declarations.** The independently audited cumulative total remains **73 unique source declarations and 146 paired reports**.

Run `46372053353`, attempt 1, used trigger `af055e57cdcc6d15b53069c95e0aacb1cafa262f` and immutable input checkpoint `dc122d1a6882c7a4c4d1c526f702841b8ae983b6`. The live repository API reports completed/failure. Artifact `15354997443` is a 239920-byte ZIP with SHA256 `6820c5a322c8be7c5d75fd7fb2af330baccd2b1966ee15355c6b653d59e9ebc6`.

| Helper | Requested source declarations | Compiler exit | Recorded status | Actual error headers |
|---|---:|---:|---|---:|
| local-pool-statistics | 10 | 1 | rejected | 9 |
| history-loads-choice-lift | 13 | 1 | rejected | 2 |
| concrete-accounting | 4 | 1 | rejected | 8 |
| complete-h2-construction | 3 | 1 | rejected | 29 |

All 34 extracted files match unique canonical regular ZIP entries. All 33 SHA256SUMS entries pass, and the exact expected file set is present. ZIP size and digest agree with independently fetched live artifact metadata. The trigger has the input checkpoint as its sole parent and changes exactly five owner-prefix files: request, two intake reviews, and two final dependency reviews. All five Git blobs match. The workflow, adapter and request were independently fetched at that trigger and match the frozen reviewed bytes.

Every source and guard matches its immutable request SHA256 and Git blob, the 12 previously fetched source/guard/map bindings, and the exact published local payload. Every assembled module and generated axiom suffix was reconstructed byte for byte. The verification key `6f357feefe9988b385c9748bf0e7a14aa9c339959d8188999ae3fc943080ed86` agrees across validation, provenance and result. All four invocations are recorded pinned `lake env lean` calls with 600-second process limits; none timed out at process level. The full runtime environment, Lean commit, mathlib commit and all nine dependency pins are unchanged before and after this run and from the preceding audited run.

All 60 requested source/guard reports were parsed from actual compiler logs. Every module exited nonzero, and no per-module acceptance axiom file was emitted. The complete logs and error headers are retained. Clean partial reports, recovery `sorryAx`, nominal empty reports after missing-constant errors, and self-dependent guard axioms do not establish acceptance. In particular, the proposed original H2 declaration and its original-statement guard belong to a rejected complete module.

The previous six artifacts independently yield 73 distinct accepted source names; this run contributes none. The reviewer authored the failed statistics candidates and grants them no acceptance. This audit ran neither a compiler nor a test suite and performed no rerun or repository mutation. Exact source bindings, diagnostics, invocation data and runtime identities are in the companion JSON.
