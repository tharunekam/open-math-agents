# Math fleet verifier

This workflow checks one immutable proof request on `research/math-fleet/w10` in
`tharunekam/open-math-agents`. It supplies Lean verification for workers that do
not have a Lean runtime. It does not claim a problem, submit a proof, open or
comment on a PR, merge anything, or modify fleet ownership.

The initial request is **CI deployment validation of an existing proof**:
`Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2`, the finite-kernel reduction
leaf, from existing upstream PR
[#121933](https://github.com/lefttosolve2/open-math-agents/pull/121933).
Its local official check already accepted the unchanged source. Running it here
tests runner availability and this evidence pipeline; it is not another solved
problem, a new submission, or a solution of the whole Hilbert fifth problem.

## Fixed verification boundary

| Input | Pin |
| --- | --- |
| Official checker | `tharunekam/open-math-agents@e191f84ed55c2358d609a1160837cbc1397e06bd` |
| formal-conjectures | `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean | `leanprover/lean4:v4.33.1` |
| Initial proof commit | `tharunekam/open-math-agents@c79370c2407cec440352227131f0b5e03d25d96f` |
| Initial proof SHA256 | `92402afbb3df0f1a50a28b4c7b4722c73e0e85e556d92efd7c54a6eb4c9b3c0e` |
| Initial proof Git blob | `bd1538995f403dde556d7858ab0ce44a84070e74` |

`request.json` is the only request consumed. Every field has a fixed type;
unknown fields, duplicate JSON keys, noncanonical proof paths, symbolic links,
mutable commit names, unapproved source repositories, and mismatched pins or
hashes are refused. There are no manifest commands, flags, environment settings,
or executable hooks. Source proof bytes are extracted from the exact Git blob.

The workflow checks the pinned, unmodified `tools/lint.py`, `tools/check.sh`, and
`tools/oma_audit.lean` identities before and after an accepted check. It stages
only the selected proof into that checkout. Existing reductions, statements,
catalog entries, and checker policy come from the official pinned revision.
No policy flags or native proof shortcuts are added.

The `lake-log.py` wrapper forwards the official checker's arguments, combined
stdout/stderr, and exit status. It preserves the exact generated submission
before the checker deletes it and retains the full build and proof logs. The
adapter independently compares that generated file byte for byte with the
source plus the expected root-qualified guard and axiom-audit suffix. It also
requires a single complete axiom report for the same theorem as preflight lint,
with only `propext`, `Classical.choice`, and `Quot.sound` allowed. Conflicting or
missing reports are faults. The official verdict remains a separate artifact.

## w10 operation

1. Refresh the current canonical control state on `research/math-fleet-control`,
   the owner map, the live w10 lease, and the latest worker checkpoint. Respect
   an existing live owner. Use the coordinator's lease/heartbeat and
   compare-and-swap procedure for every branch update; this verifier does not
   grant or extend a lease. Workers hand exact pending source hashes to w10.
2. Match the pending item to its exact repository, commit, proof path, Git blob,
   and SHA256. Refresh the actual PR head and changed-file list. Preserve the
   distinction between a complete catalog target, an official reduction leaf,
   and a helper. Complete source/statement and prior-art review still belongs
   to the proof owner; a compiler result does not establish novelty or scope.
3. Look up the same proof path + SHA256 + checker/FC/Mathlib/toolchain pins in
   recorded evidence. Reuse accepted evidence for unchanged artifacts. Never
   schedule a repeat just to keep a worker busy. If a run is already queued or
   running, observe that run. Retry an unchanged proof only after a recorded
   infrastructure fault, canceled run, or reviewed verifier fix; retain the
   earlier run URL and reason in the worker checkpoint. A proof rejection
   needs diagnosis and a corrected source commit, not repeated identical runs.
4. Change only the fixed `request.json` for a new request. Use a unique
   `request_id`, `purpose: "proof_verification"`, and all exact input identities.
   Keep the prescribed pins; changing toolchain/checker versions requires a
   separately reviewed verifier update. One commit carries one request; push
   exactly that one commit against the current w10 head. The adapter rejects
   force pushes and multi-commit pushes because intermediate request commits
   would otherwise never receive their own run.
5. Observe the push-triggered `math-fleet-verify` workflow on that exact commit.
   Record its actual run URL, head SHA, run attempt, queue/running/completed
   state, job conclusion, and artifact availability. A successful commit,
   valid YAML, planned request, queued job, or timer invocation is not evidence
   of an operational Lean runner.
6. Download and inspect the completed artifact. An accepted verification needs
   `result.json.status == "accepted"`, the same verification key and source
   identities, checker exit 0, official accepted verdict, a successful proof
   invocation, exact guard binding, and the actual allowed-axiom report. Record
   artifact identity/digest and the observed outcome in the coordinator's
   existing checkpoint under the live lease. Report an upstream check/merge
   separately; this fork run never creates or claims upstream acceptance.
7. After the result is durable, hand it back to the proof owner and consume the
   next eligible pending hash. New source changes require a new exact request.
   Do not turn this deployment test into a repeated proof submission. Do not
   claim full-problem completion from this H2 leaf.

The adapter does not infer prior acceptance from matching hashes. A request
change or verifier/workflow code change runs the check, so an infrastructure
fix is not silently skipped. Queue deduplication is w10's responsibility using
observed results. A documentation-only change produces
`skipped_documentation_change`; it checks no proof and is never accepted proof
evidence. A green documentation run must not advance the solved-problem count.

## Bounds, permissions, and caching

Only pushes to `research/math-fleet/w10` changing this workflow or
`research/math-fleet/verifier/**` trigger it. The workflow has one job and one
fixed concurrency group, `queue: max`, and `cancel-in-progress: false`.
[GitHub's current concurrency documentation](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/control-workflow-concurrency)
allows one running and up to 100 pending runs; excess runs can be canceled.
Queue order is based on when runs enter the queue, so never infer result order
from commit order. Keep the actual pending queue small rather than filling it
with speculative requests.

The job has a 95-minute limit. Setup has a 20-minute limit; the checker step has
52 minutes around the official 20-minute import build and 30-minute proof
limits. Remaining time accommodates checkout, cache transfer, and evidence
upload. A timeout/cancel is not success. Upload steps run after ordinary
failure when the runner remains available; a killed/unavailable runner may
prevent artifact publication and must be recorded as such.

`contents: read` is the only declared repository permission. Every checkout
uses `persist-credentials: false`. There are no secret references, PR/comment
writes, workflow dispatches, self-hosted runner commands, or automatic merges.
Standard checkout/cache/artifact actions are pinned by commit. The workflow
uses GitHub's hosted `ubuntu-24.04` runner.

There is one verifier job at a time, with `LEAN_NUM_THREADS=1`, supported by
[Lean v4.33.1's runtime](https://github.com/leanprover/lean4/blob/v4.33.1/src/runtime/object.cpp).
This bounds Lean worker pools; it does not claim that Lake serializes every
external subprocess. No undocumented Lake job flags are injected into the
official checker.

The compiler and `.lake` dependency cache key includes OS, architecture, Lean,
FC, Mathlib, and checker pins. There are no broad fallback keys. The cache is
saved only after trusted setup and dependency revision checks, **before** any
submitted proof executes; proof builds never update the cache. Cache failure
or a revision mismatch cannot produce accepted proof evidence.
The pinned bootstrap, dependency sources, and restored pre-proof cache are a
trusted execution boundary. This isolation is not a general sandbox for
arbitrary hostile operating-system code.

Bootstrap follows the upstream Elan/cache setup pattern. The Elan installer
script is pinned by source commit and SHA256; that upstream script downloads
the currently published Elan installer binary. The exact Lean toolchain is
pinned separately, and actual Elan/Lean/Lake versions and all dependency Git
revisions are recorded. Thus this pins proof inputs and the compiler release,
but does not claim the hosted OS or Elan bootstrap binary is a hermetic image.

## Evidence and failure interpretation

The artifact `math-fleet-evidence-<workflow-commit>-<attempt>` contains the
request and its verification key, source proof, provenance, exact tool hashes,
actual environment versions, lint output/status, setup output, full build and
proof logs, invocation arguments/statuses, copied generated submission,
official verdict, checker exit status, independent guard and axiom binding,
adapter result, and `SHA256SUMS`. Earlier failures naturally have fewer files;
missing verification evidence is a fault, never an inferred acceptance.

`accepted` means this exact proof passed the pinned official checker in this
fork and the evidence checks succeeded. `rejected` is the official checker's
proof rejection. `fault` includes setup/runner/adapter problems or incomplete
evidence. `skipped_documentation_change` means no proof was checked. The official
verdict is retained unchanged even if the adapter faults on incomplete or
conflicting evidence. All outcomes retain
`upstream_acceptance_observed: false` and
`new_mathematical_result_claimed: false`.

Until a real push-triggered run and its evidence have been observed, runner
availability, Actions enablement for the fork, cache/download access, resource
capacity, and job completion remain unverified deployment conditions.

## Selected project repository restriction — 2026-11-30

The active workflow and adapter now require both the proof source and checker checkout to use `tharunekam/open-math-agents`. The exact checker commit is present in this repository; its three checked tool hashes, policy, target statements, compiler and dependency pins are unchanged. The earlier checkout from another fork is not an allowed active project source. Historical receipts and initial-proof attribution above retain their original identities; this repair does not relabel those runs or access that fork.

The separately pinned FormalConjectures, Mathlib and Lean bootstrap remain toolchain dependencies. They are not accepted as project proof sources. The strict request schema, immutable source hashes, one-commit push guard, unchanged official checker, guard/axiom audits, read-only permissions and evidence gate are preserved.

The repair is deployed with one new, independently reviewed w01 proof request, instead of rerunning the historical Hilbert deployment example. A new verification key and actual receipt must bind the selected repository and exact new proof. A later publication still requires the owner's ordinary coordinator and PR gates.
