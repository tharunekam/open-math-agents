# Sixth hosted run: independent evidence review

**Evidence audit PASS; aggregate run REJECTED. Exactly 23 new source declarations and 46 paired reports are accepted.** The cumulative independently audited total is 73 unique source declarations and 146 paired reports. The two failed combined modules receive no partial declaration credit.

Run `46369328699`, attempt 1, used workflow trigger `20a45715acd3e690164007f9d2dcc6831954a3b4` and immutable input checkpoint `54ee1b7930a006b850f62cbd229dc5658bf144cf`. The live repository API reports completed/failure. Artifact `15354320495` has ZIP SHA256 `9a091a8203bc6dd2f28756c8bf25ce52464a5a4cf778fc9efd7ad5e37d415259`.

| Helper | Compiler exit | Recorded status | Accepted source declarations | Accepted paired reports | Actual error headers |
|---|---:|---|---:|---:|---:|
| leaf-history-schedule | 0 | kernel_checked | 15 | 30 | 0 |
| local-pool-statistics | 1 | rejected | 0 | 0 | 15 |
| budget-credit-prefixes | 0 | kernel_checked | 8 | 16 | 0 |
| history-loads-choice-lift | 1 | rejected | 0 | 0 | 2 |

All 36 extracted files equal their unique canonical ZIP members. All 35 SHA256SUMS entries pass, with an exact expected file set. The ZIP size and digest match the independently fetched live artifact metadata. The trigger has exactly the input checkpoint as its parent and changes only the request and the two intake review files; their actual Git blobs match. The workflow, adapter and request were independently fetched at the trigger and match the reviewed exact bytes.

Every source and guard matches its request SHA256 and Git blob and the twelve previously independently fetched input files. Every assembled module and eight-line-or-larger audit suffix was reconstructed exactly. The verification key is `808f64d65521429878cdf36b5d99b71542a72e5f9c22231795b522fefa2b513d` throughout request validation, provenance and result. The recorded calls are actual pinned `lake env lean` invocations, with 600-second process limits and no process timeout. Lean 4.33.1, its exact commit, the pinned mathlib and all nine dependency commits are unchanged before/after this run and from the preceding audited run.

All 92 requested source/guard reports were parsed from the actual logs. The two accepted modules exit zero, have no compiler errors, and contain exactly their 46 expected paired reports using only `propext`, `Classical.choice` and `Quot.sound` where needed. Those reports agree exactly with both per-module axiom files and result.json. This accepts the original-token/history/schedule 15 family and the concrete budget/prefix 8 family.

The local-pool/statistics module retains local-host transport errors, two statistics tactic heartbeat failures with their declaration-level timeout diagnostics, and downstream missing-constant errors. Its local-host source and guard carry recovery `sorryAx`; the missing statistics declarations also produce nominal empty reports and self-dependent guard axioms. The history/lift module retains its final lift declaration timeout and downstream missing-constant error. All such reports are failed recovery output. Even the clean HostHistoryLoads and earlier lift reports in that rejected module receive zero credit.

No original H2 closure or catalog acceptance follows from this audit. The reviewer authored the two failed statistics candidates and grants them no acceptance; their separate mathematical review is unchanged. This review invoked no compiler or test suite and performed no rerun or repository mutation. The full exact identities, error headers, accepted names and runtime environment are in the companion JSON.
