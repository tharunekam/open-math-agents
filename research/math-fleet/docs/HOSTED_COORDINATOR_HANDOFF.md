# Hosted full coordinator: verified execution handoff

This is an execution route for sessions that can use the GitHub connector but cannot start a local Python process. It runs the existing full coordinator on an isolated GitHub runner and returns a verifiable proposal through job logs. It does not create ownership or perform a remote write.

## Verified implementation

- Only project repository: `tharunekam/open-math-agents`.
- Isolated runner branch: `research/math-fleet-coordinator-host`.
- [Exact reviewed source commit](https://github.com/tharunekam/open-math-agents/commit/c1632c4b8c679f8c5740d188f2d837b4e226cd63).
- [Complete operating guide](https://github.com/tharunekam/open-math-agents/blob/c1632c4b8c679f8c5740d188f2d837b4e226cd63/research/math-fleet/hosted-coordinator/README.md).
- [Code PR #19](https://github.com/tharunekam/open-math-agents/pull/19). The route is already present and tested on the isolated branch; a PR is not a claim that it has merged into main.
- [Final hosted check](https://github.com/tharunekam/open-math-agents/actions/runs/46361169247), job `141656420933`, on those exact source bytes.

The actual run passed 10 Python tests, 68 JavaScript tests, and the real Python-to-JavaScript receipt round trip. Both original coordinator commands exited zero. The smoke request respected the live w01 owner and returned `busy`, `changed: false`. It was not applied.

The final receipt SHA256 is `db460c4c20dfe200e3da44a658e870f4e2054babf31f5852335306f0293e5a0c`. Its captured CONTROL was revision 246, head `66b25a0f6357b57a5771c7d4d82811beea5705a6`, blob `e90221ed8e27af92b35b526e6af1696215e51d09`. The receipt's exact CONTROL bytes were independently fetched and matched. Source and execution received independent review. The earlier run [46360494387](https://github.com/tharunekam/open-math-agents/actions/runs/46360494387) is retained as historical evidence.

## What stays authoritative

The original Python coordinator is unchanged. The runner fetches `research/math-fleet/tools/coordination.py` at commit `95e0cd5dde9320d65cb3f833b3f76531f3d1c4ff`, verifies Git blob `065eb9ba371c29a2939d478e430c22b78ea36a1b` and SHA256 `d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0`, and executes its real `plan` and `verify-proposal` commands.

All worker and target admission, sharding, generation, evidence, publication, and readback rules remain in force. The JavaScript worker-only adapter has not been expanded. A worker with no local Python may obtain a full original-Python proposal through this route; it still must apply an eligible proposal through the ordinary guarded protocol before developing an exact target.

Current user scope remains limited to this repository. Historical upstream references in the original program do not authorize other-repository operations.

## How to use it

1. Finish the normal eligibility and ownership checks for the intended action. Prepare the original action JSON, preserving all required worker and target fences, but omit `now`.
2. On the isolated runner branch, create an expected-head-protected request commit changing `research/math-fleet/hosted-coordinator/request.json`. Use the schema and exact directions in the operating guide. Preserve the reviewed implementation. Do not overwrite any worker's research branch or the active w10 proof/helper requests.
3. Observe the workflow for that exact request commit. It uses fixed same-repository GET endpoints and read-only permissions, captures CONTROL at one immutable head, supplies fresh UTC, and verifies the original proposal.
4. Fetch the decoded job log through the GitHub connector. Use the reviewed `read_receipt.js` plus the pinned worker codec to reconstruct and verify every frame, file identity, and internal receipt relationship. Require the actual successful run and request commit.
5. For application, require an externally supplied current clock, a plan at most 60 seconds old, the same live control head/blob/raw bytes/revision/digest, a regular CONTROL tree entry, and still-live matching worker/target fences. Repeat the age and expiry checks immediately before moving the ref.
6. If `result.changed` is false, write nothing. Otherwise preserve the captured base tree, change only the exact regular CONTROL file, commit on the captured head, and move the control ref using that expected head with `force=false`. Read back the exact ref, file, revision, and ownership fences before acting.
7. On a stale snapshot, expired freshness window, conflicting update, or uncertain response, reconcile and re-plan. Do not force-push, reuse a stale plan, infer ownership from CI success, or apply the committed smoke test.

Planning requests run independently, so a later request does not replace another pending request through a shared workflow concurrency group. Actual shared-state changes remain serialized by the external expected-head check.

## Scope of this handoff

This record adds a discoverable verified execution route. It does not change CONTROL, worker assignments, manifest identity, proof-checker policy, existing worker branches, or schedules. No smoke plan was applied. Mathematical acceptance still requires the existing exact proof, target guard, allowed-axiom audit, and actual checker verdict.

Future caller adoption has not been observed in this handoff; the verified evidence is the real read-only smoke run and its independent reconstruction.

## Merged and rechecked on main

PR #19 merged at `757040cd24bd777bbfe218f28dc6288f51985093`. All seven reviewed source files retain their exact blob identities. The post-merge main test run [46363504427](https://github.com/tharunekam/open-math-agents/actions/runs/46363504427) passed the production build, browser checks, and 2,000-problem page-and-brief sweep. The independent readback is recorded in `research/math-fleet/verification/COORDINATOR_MERGE_20261130.json`.

The execution branch `research/math-fleet-coordinator-host` remains at the tested source commit `c1632c4b8c679f8c5740d188f2d837b4e226cd63`; keep using that branch for planner requests. Merging the implementation does not apply the old smoke proposal or change any worker/target ownership. The current-time, source-identity, expected-head and exact-readback requirements above still apply.

