# Reviewed helper request packet

This packet prepares one bounded helper batch for the existing `math-fleet-helper` adapter in `tharunekam/open-math-agents`. It changes no workflow or verifier, invokes no local Lean runtime, dispatches no job, and claims no catalogue result.

## Exact request

`request.json` is the complete adapter input. Its SHA-256 is:

`93529c7f379e81bcd2b8947e37e8bf1d29de30b97a2255aa719efc35752c9303`

Its verification key is:

`e3ba80db1eedcccfcc394dc99d026d74531a84c1c0546a5b70da8fe250ab604b`

| Helper | Immutable source commit | Source SHA-256 | Named source theorems |
| --- | --- | --- | ---: |
| KernelLiftCounting | `18f3b8c2fa36fcb7fb6352e7424ca46ced77fd11` | `9e98d91b0311de3e3573fc33d8e0f74109069c2f9321257e79bfa64e14148974` | 12 |
| CoarseContainerArithmetic | `7410370fefec79f61127bd15e7ad28d14ca948ee` | `bace6dc2d66c8eb36c1092710da7f474c377baa53625ea05b6ad4864ac116652` | 6 |

The source paths share the prefix `research/math-fleet/workers/w09/runs/20261130T035545Z/resume2-counting/`, followed by the respective `.lean` filename.

Both guards are committed at `533b4209d0714ed1e5c212ff5124387b229ccc7b` under `research/math-fleet/workers/w09/runs/20261130T035545Z/resume2-helper-request/guards/`:

| Guard | SHA-256 | Git blob |
| --- | --- | --- |
| KernelLiftCounting.guard.lean | `1f8fb553a0932223530d7adda314214e39944282609b8aec7b210651a2897ee5` | `3e48a9aa6d8f3f8f6e69b73193e9bde2b3c5ae49` |
| CoarseContainerArithmetic.guard.lean | `9642f562126fe07fc43e059c94d4d9d8a7690cd61230f74eede19edad7834718` | `484a6aae03c7896d2e5d50e6a646718a7755f970` |

Every public source theorem has a separately named, explicitly typed guard. Every guard refers to the source through `_root_`. The three product-homomorphism/kernel definitions are reviewed dependencies of these theorems; they are not counted as additional theorem results. The adapter must produce 36 complete actual axiom reports: one for each of the 18 source theorems and one for each of their guards. The expected names are enumerated in `request.json` and the generated audit suffixes. Actual axiom sets remain unknown until compilation; the policy permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Source review provenance

The counting source review is committed at `18f3b8c2fa36fcb7fb6352e7424ca46ced77fd11`, path `research/math-fleet/workers/w09/runs/20261130T035545Z/resume2-counting-review/REVIEW.json`, SHA-256 `68e1edef428760062271fefc8cf7ef996b5cf8b83f7ee2b4f6ce280e2f270f6c`.

The arithmetic source review is committed at `03c92ea6584bf55e75f7d716ea1ac3d450ba5aee`, path `research/math-fleet/workers/w09/runs/20261130T035545Z/resume2-arithmetic-review/REVIEW.json`, SHA-256 `0d83088655524c291d12621c9808686a9fb86515213b2f5dd4929b7b5ffba7cd`.

Exact local copies of these records are in `reviews/`. Both verdicts explicitly exclude compilation and kernel acceptance. `/root/repository_scope_audit` additionally reviewed the complete guard types against the source and independently reconstructed the same assembled-file hashes.

## Offline adapter checks

The selected adapter snapshot is unchanged `verify.py` from w10 commit `a868b1b36b8a454cede7e0b803dce14e944a251a`, Git blob `d53a17bf75a46212c8b9df658bfbea31e96bc28f`, SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. A fresh w10 read confirmed the same blob after its branch advanced. The workflow blob is `4bc9b37dcad76f7f7b7222e01c9d847cc67b28a2`.

`bind_request.py` runs the unmodified adapter's schema validation, source/guard policy checks, byte-identity checks, and source-plus-guard assembly functions. It also compares all theorem statement headers after removing only root qualification and whitespace. All 18 headers match. It invokes no adapter fetch, setup, environment, compilation, or finalization operation.

Reproduce this preparation from the packet directory:

```bash
python3 bind_request.py --guard-commit 533b4209d0714ed1e5c212ff5124387b229ccc7b
```

The actual immutable guard commit was read back through the repository connector before binding. The offline script cannot establish remote existence by itself. `IMMUTABLE_READBACK.json` records the separate receipts. Actual Git mode checks are performed again by the existing adapter before compilation.

The assembled files have SHA-256:

- Counting: `ef380d1f0fb4e0362d9253384bf190ff03055f0e7da93c6cfc916f4cda0d90b7`.
- Arithmetic: `05c27495087c14868ff9373ee6d737063b5d068ffa7d21b819cbf1ac53452fbf`.

These assembled files and audit suffixes are review artifacts. The existing adapter will reconstruct them from the immutable source and guard references. The request does not supply a command, flag, environment variable, alternate repository, or runtime pin.

## Request-only PR and squash-merge contract

The latest inspected w10 branch tip is `54d57de0e84c153db614f43c6623c4ae05bd8203`. This is a snapshot, not a permanent expected head. CONTROL revision 151 records the live w10 generation-4 owner, run `w10-kernel-helper-20261130T035618Z-root`, with lease expiration `2026-11-30T06:00:15Z`. Opening a reviewable PR does not grant that worker's ownership or authorize an uncoordinated overwrite of its active request.

1. Refresh the w10 tip, current request, and owner lease. Have the active owner coordinate when this batch should enter the shared verification lane.
2. Create a clean request branch from that current **w10 tip**. Do not base it on the w09 source branch or merge the source/guard history into w10.
3. Change exactly `research/math-fleet/helper-verifier/request.json`, using this packet's exact `request.json` bytes. Do not add packet documentation, source snapshots, guards, review records, workflow changes, or verifier changes to this PR.
4. Target the PR at `research/math-fleet/w10`. PR creation alone runs no helper compilation: the existing workflow is triggered by a qualifying push to w10.
5. After owner coordination and independent request review, use a **squash merge** producing one new nonmerge commit on w10. Its sole parent must equal the push event's `before`, and the event's `after` must be that new commit. A normal merge commit has two parents and is rejected. A push containing source/guard commits or unrelated path changes is also rejected.
6. Record the actual squash SHA, workflow run, and artifact. Require the emitted source and guard identities, assembled hashes, runtime pins, compiler exit codes, and all 36 actual allowed-axiom reports before calling either helper kernel checked.

A request-only squash merge is compatible with the adapter's one-commit-push contract. The workflow shares the existing `math-fleet-verify` concurrency lane and does not cancel an active run. It uses the already deployed fixed public mathematical dependency and cache policy; this request introduces no new repository or dependency source.

No PR, merge, direct w10 push, job dispatch, or helper compilation was performed by the packet preparation. The official catalogue checker remains outside this helper workflow. Even a successful helper result would not establish the parent H2 theorem or a new mathematical novelty claim.
