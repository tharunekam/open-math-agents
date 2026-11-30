# Independent review: w09 helper request and statement guards

## Disposition and exact review identity

**Ready for a reviewable request-only PR to `research/math-fleet/w10`.** No correction to the frozen request, sources, or guards is requested. This disposition covers preparation of that PR only. It is not a merge, dispatch, request-acceptance, compilation, kernel, or catalog verdict.

The proposed w10 diff must consist of exactly:

`research/math-fleet/helper-verifier/request.json`

The request is 5,349 bytes with SHA-256 `93529c7f379e81bcd2b8947e37e8bf1d29de30b97a2255aa719efc35752c9303` and Git blob `a1faa6988829f7b0a67313153011af4bcda423d9`.

The complete local packet manifest is bound by SHA-256 `8666566683cb711daa7e7bfa53c0097ebaaea5f194e2435f338ada9f67ccab9c`. All 19 entries in that manifest were independently checked for byte length, SHA-256, and Git blob identity. Its intended changed-path list contains only the request path above. Packet documentation, copied adapter files, source snapshots, guards, and reviews must remain outside the w10 PR diff.

The adapter verification key is:

`e3ba80db1eedcccfcc394dc99d026d74531a84c1c0546a5b70da8fe250ab604b`.

## 1. Immutable source and guard binding

All four file contents were independently fetched at the exact requested commit and repository path in `tharunekam/open-math-agents`, then compared with the locally reviewed bytes.

The source prefix is `research/math-fleet/workers/w09/runs/20261130T035545Z/resume2-counting/`.

| Source filename | Commit | SHA-256 |
| --- | --- | --- |
| `KernelLiftCounting.lean` | `18f3b8c2fa36fcb7fb6352e7424ca46ced77fd11` | `9e98d91b0311de3e3573fc33d8e0f74109069c2f9321257e79bfa64e14148974` |
| `CoarseContainerArithmetic.lean` | `7410370fefec79f61127bd15e7ad28d14ca948ee` | `bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652` |

Both guards are committed at `533b4209d0714ed1e5c212ff5124387b229ccc7b`, under `research/math-fleet/workers/w09/runs/20261130T035545Z/resume2-helper-request/guards/`.

| Guard filename | SHA-256 | Git blob |
| --- | --- | --- |
| `KernelLiftCounting.guard.lean` | `1f8fb553a0932223530d7adda314214e39944282609b8aec7b210651a2897ee5` | `3e48a9aa6d8f3f8f6e69b73193e9bde2b3c5ae49` |
| `CoarseContainerArithmetic.guard.lean` | `9642f562126fe07fc43e059c94d4d9d8a7690cd61230f74eede19edad7834718` | `484a6aae03c7896d2e5d50e6a646718a7755f970` |

The sources have Git blobs `7ab4100a0e0b0af734ac1375811c711fe1942206` and `1f2069a5b4cfe49bf1016c46a7306bb51ada924c`, respectively. Their ordinary source-review records are included in the packet with the previously reviewed hashes.

These identities do not depend on the future request PR or squash-merge SHA. The guard/source commits are independently reachable immutable inputs, so a squash merge cannot invalidate their identities by rewriting the request branch history.

## 2. Full theorem-type guards and axiom-report coverage

The guards were read in full and compared with all public theorem statements in the two sources. Every hypothesis and conclusion matches, including:

- The kernel reconstruction hypotheses and map-equality orientation.
- Arbitrary index types, tuple membership, projected generators, and identity padding.
- Finite group/seed assumptions and arbitrary family/kernel predicates.
- Actual second-projection generation in the product statements.
- All numerical bounds, positivity thresholds, empty-list scope, and dyadic hypotheses in the arithmetic helper.

The 12 counting theorem names and six arithmetic theorem names occur once each in the request, with corresponding separately named guards. No public source theorem is omitted, and no statement is weakened. A whitespace/qualification-normalized header comparison independently agrees with the manual review.

Every helper theorem reference is explicitly `_root_` qualified. Custom product homomorphism/kernel references inside expected types are also root qualified. Standard Mathlib types and notation are resolved normally; neither exact source introduces a competing shadow declaration.

The three product definitions `firstHom`, `secondHom`, and `firstKernel` are reviewed source dependencies, not three additional requested theorem results. The guards do not separately restate their extensional definitions. Their semantics are supplied by the frozen source and its earlier independent review; the checked claim remains the 18 listed theorem types.

The existing adapter appends an actual axiom command for both sides of every declaration pair:

| Helper | Source theorem/guard pairs | Required actual reports |
| --- | ---: | ---: |
| Counting | 12 | 24 |
| Arithmetic | 6 | 12 |
| Total | 18 | 36 |

The generated suffixes contain exactly these 36 canonical names. The complete expected-name lists are recorded in `final-offline-validation.json`. No actual axiom output has yet been produced. A future successful result must contain one complete, unique report for every source and guard name and no extra report. The allowed transitive axioms are only `propext`, `Classical.choice`, and `Quot.sound`.

## 3. Schema and execution boundary

The reviewed existing adapter is `research/math-fleet/helper-verifier/verify.py`, Git blob `d53a17bf75a46212c8b9df658bfbea31e96bc28f`, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. It was read at w10 commit `a868b1b36b8a454cede7e0b803dce14e944a251a` and independently confirmed byte-identical at the refreshed w10 head.

The exact existing adapter's pure validation and assembly functions were run locally. The final request passes its fixed schema, immutable reference syntax, declaration limits, source/guard policy, hashes, and byte limits. The two sources and guards total 21,890 bytes, below the 1 MiB batch cap.

The request has only the permitted root keys, helper identities, immutable source/guard references, and declaration pairs. It contains no commands, shell fragments, compiler flags, environment settings, hooks, mutable refs, runtime pins, or alternate repository selector. The source repository is fixed to `tharunekam/open-math-agents`, and all four file paths are within its canonical w09 worker directory.

The guards contain no imports or execution commands. The sources import Mathlib and pass the deployed policy. The prepared binder script was reviewed as an offline construction aid; it is not part of the w10 diff or a command field supplied to CI.

Independent reconstruction produced the same prepared bytes:

| Assembled helper | SHA-256 |
| --- | --- |
| Counting source + guard + generated axiom suffix | `ef380d1f0fb4e0362d9253384bf190ff03055f0e7da93c6cfc916f4cda0d90b7` |
| Arithmetic source + guard + generated axiom suffix | `05c27495087c14868ff9373ee6d737063b5d068ffa7d21b819cbf1ac53452fbf` |

No adapter fetch, environment-setup, compiler, result-finalization, or dispatch operation was invoked locally.

The lexical policy is not a general sandbox for arbitrary Lean code. This review relies on the exact independently reviewed sources and guards, the deployed adapter, and the existing pinned runtime. The workflow still fetches its fixed public formal-conjectures/Mathlib/Elan dependencies; this request cannot select new dependency sources. This review did not fetch or inspect those external repositories.

The contents-reader checks establish exact bytes at the requested commit/path. They do not independently establish Git tree modes. The adapter's preparation step must still verify that each fetched input has mode `100644`, the specified tree blob, and the expected UTF-8 bytes before compilation.

## 4. Current base, active owner, and squash contract

The final live read was observed at **2026-11-30 04:34:51 UTC**:

- w10 head: `54d57de0e84c153db614f43c6623c4ae05bd8203`.
- Active request: `a086811-generic-numerator-parity-20261130`, with helper `a086811-numerator-parity`.
- CONTROL commit: `d76aad149a0cbd78d1aa6a11f3169e4f04e20343`, revision 152.
- w10 owner: generation 4, run `w10-kernel-helper-20261130T035618Z-root`.
- Lease expiration: `2026-11-30T06:00:15Z`.
- Workflow and adapter bytes: unchanged from the inspected deployment.

The packet's earlier CONTROL revision 151 is a historical snapshot; the later read confirms the same owner and lease. Neither snapshot is a permanent authorization to overwrite the active request.

For the proposed reviewable PR, refresh the destination head and construct a clean branch from w10 with only the request-file replacement. Do not base the PR on w09 or include source/guard commits in its ancestry diff. PR creation alone does not trigger this push-only helper workflow.

The active w10 owner must choose when to merge the request. A later **single-commit squash merge** is compatible with the deployed event validator: the new w10 commit has one parent, the push's `before` must equal that parent, and its `after` must equal the workflow commit. The resulting diff must contain only permitted paths; this proposal narrows that to the one request path.

An ordinary two-parent merge or a push spanning multiple new commits fails that event contract. Recheck the actual base, active request, owner, and final diff before any merge. This review does not approve an immediate merge, direct w10 update, cancellation of an active run, or workflow dispatch.

## 5. Outstanding evidence

No request was accepted and neither helper was compiled during this review. The future owner-controlled run must still establish:

1. Actual immutable tree modes and source acquisition.
2. Exact compiler and dependency identities before and after the run.
3. Successful compilation of the assembled source and named guards.
4. All 36 complete actual allowed-axiom reports.
5. Matching downloaded evidence and file hashes.

Even success would establish only the named helper statements, not the complete container theorem, H2, a catalog closure, or novelty. The original mathematical reviews retain their uncompiled status until that exact evidence exists.

No remote write, PR creation, merge, dispatch, lease change, or active-request overwrite was performed by this reviewer.
