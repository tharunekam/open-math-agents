# Independent review: w09 helper verification entrypoint

## Verdict and scope

**Pass for the exact bounded relocation and initial request reviewed here. No correction is requested.** The proposed entrypoint preserves the existing helper verifier's checking logic and moves its routing to the worker-owned `research/math-fleet/w09` branch. This review authorizes no remote action by the reviewer and reports no hosted execution, Lean compilation, kernel acceptance, or catalog acceptance.

The exact candidate adapter is SHA-256 `bfdcbde380edb187e134cda2a63f6e8626b109061b0fc788e37ac21750998c08`; the exact workflow is `adea93fad10b778a3e565c1dab7947e1cfca66bb4dc03494e4c70242f09b9ced`. All five deployment files were independently rehashed and matched `CANDIDATE.json`, including their computed Git blob identities. `INDEPENDENT_CHECKS.json` records those identities and the concrete checks.

The reviewer read the complete adapter, workflow, contract tests, runtime-pin evidence, relocation diff, and builder. The builder was inspected, not executed by the reviewer. No candidate file was edited. The reviewer accessed only the supplied local work for `tharunekam/open-math-agents`; no additional repository or private data source was searched or read.

## Exact relocation

The original adapter snapshot has SHA-256 `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`. An independent top-level AST comparison confirms that only these three assignments differ:

| Assignment | Existing entrypoint | Candidate entrypoint |
| --- | --- | --- |
| `BRANCH` | `refs/heads/research/math-fleet/w10` | `refs/heads/research/math-fleet/w09` |
| `PREFIX` | `research/math-fleet/helper-verifier/` | `research/math-fleet/workers/w09/verification/` |
| `WORKFLOW_PATH` | `.github/workflows/math-fleet-helper.yml` | `.github/workflows/math-fleet-helper-w09.yml` |

All 33 function/class AST nodes are unchanged. Request schemas, proof policy, dependency pins, allowed axioms, limits, subprocess invocation, evidence assessment, and failure handling are unchanged. The test file differs only in the filesystem root-depth assignment, from `parents[3]` to `parents[5]`, matching the two additional directory levels.

The workflow equals the original snapshot after the intended branch/path substitutions and display/artifact-name changes. Its shared concurrency group remains `math-fleet-verify`, with `cancel-in-progress: false` and the existing queue setting. It introduces no separate concurrency lane and changes no w10 path or request.

The task context explicitly assigns preparation of a worker-owned entrypoint. This candidate implements that scope. The reviewer has not independently refreshed the live worker lease or current branch head; those remain the root agent's prepublication coordination checks.

## Event and commit boundaries

The workflow is push-only on `research/math-fleet/w09`; it has no `pull_request`, `pull_request_target`, or manual-dispatch trigger. Both the workflow job condition and adapter check the exact authorized repository. The adapter independently requires matching environment/event branch, commit, repository, and event type.

A permitted execution requires one nonmerge commit whose sole parent is the event's `before` SHA. Forced and deleted pushes fail. A branch-creation push, multicommit push, merge commit, or mismatched event fails this exact check.

The changed-path gate permits only the new workflow path and the w09 verification prefix. **The initial deployment commit must contain only the five reviewed deployment files** (or additional separately reviewed files within that same permitted prefix). It must not combine unrelated checkpoint files, new mathematical source files elsewhere, official checker changes, or w10 changes. Immutable source and guard commits already exist for the initial request.

The reviewer executed 11 focused synthetic event cases through the actual candidate `validate_event`: exact w09 accepted; old w10, PR, manual-dispatch, merge, multicommit, branch-creation, forced, deleted, foreign-repository, and wrong-after cases rejected. No external git operation or hosted event was used.

The reviewer also executed the actual `validate` path logic using mocked git/event metadata and local temporary files. Ten cases passed their expected outcomes: the initial five-file deployment, request-only, workflow-only, and adapter-only changes run; README-only and test-only changes skip compilation; w10 request/workflow, official-workflow, and mixed new-proof/request changes are rejected.

The inherited name `skipped_documentation_change` covers every permitted-prefix change outside workflow/adapter/request, including test-only changes. Tests still run before event validation. This pre-existing behavior was retained and is not evidence that mathematical source was compiled on such a push.

## Initial request and immutable mathematical inputs

The initial request is byte-for-byte identical to the frozen 56-pair request associated with PR17:

- Request SHA-256: `4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999`.
- Verification key: `95af2b667e252a69f2a12294c4fb9b934e823ffbc889c22ef349fe32e75d2dc3`.
- Four helpers, 56 declaration/guard pairs, and 112 distinct required actual axiom-report names.
- Eight source/guard inputs, totaling 64,294 bytes.

The reviewer independently validated the unchanged schema and key, loaded the exact previously reviewed local source/guard bytes, recomputed every SHA-256 and Git blob, and reassembled every helper and audit suffix using the candidate adapter. These checks passed. No newer structural, support-split, labelled-family, or global-count source was added to this request.

The local check used the expected regular-file mode when calling `verify_blob`; it cannot establish the future deployment tree's file modes. Hosted `fetch_blob` still checks each immutable source commit/path and requires a regular nonexecutable `100644` blob. The eight immutable inputs already have separate remote-readback evidence in the existing request packet; this relocation review does not pretend it performed a new remote readback.

The schema permits no command, environment, hooks, arbitrary flags, or unknown fields. Source/guard references must identify canonical ASCII `.lean` paths within a worker directory of the one fixed project repository, with full immutable commit/blob/SHA values. Duplicate JSON keys, mutable references, path traversal, symlinks/executable inputs, malformed names, and out-of-bounds batches remain rejected.

## Retained checking and failure gates

The unchanged limits are four helpers, 32 selected declaration pairs per helper, 64 per batch, a 32,768-byte request, a 262,144-byte source, a 65,536-byte guard, and a 1,048,576-byte combined input batch. Each Lean invocation has the existing 600-second timeout, process-group termination, fixed argument vector, and single-thread setting; the job and setup/build/check steps retain their own timeouts.

Source policy retains the lexical prohibition of placeholders, new axioms, native-decision shortcuts, custom elaborator/metaprogramming declarations, and `#` directives. Sources may import only Mathlib modules; guards may import nothing and must contain the selected root-qualified source references. The unchanged independent guard reviews remain necessary for full intended theorem-type semantics.

The adapter appends the actual `#print axioms` commands itself. After checking, it requires exact source/guard/assembled/audit bytes, the actual invocation identity and exit status, all named source and guard reports, and only `propext`, `Classical.choice`, and `Quot.sound` as transitive axioms. Missing, duplicate, extra, partial, or forbidden-axiom reports fail. Compiler rejection is distinguished from interruption/timeout faults. No absent result is interpreted as successful checking.

Finalization rebinds the request, immutable input metadata, verification key, adapter/workflow hashes, compiler identity, and dependency identities. The before/after environment records must match. Earlier adapter errors cannot be overwritten with a success verdict. The final gate accepts only actual helper `kernel_checked` results or a legitimate noncompiling permitted-prefix change; the latter is explicitly recorded as no helper compiled.

This review is not a claim that the lexical policy is a general hostile-code sandbox. It is a relocation of the existing verifier for reviewed research-helper sources. Neither the public request schema nor this candidate introduces a free-form command execution channel.

## Credentials, dependencies, and artifact boundaries

The workflow uses a hosted Ubuntu runner, `contents: read`, pinned checkout/cache/artifact actions, and `persist-credentials: false` for both checkouts. It configures no custom secret injection, write token, self-hosted runner, or personal-account data source. Standard GitHub Actions checkout and artifact-service credentials remain part of the hosted platform; the workflow does not claim that its environment contains no service credentials whatsoever.

The only project source remote is the fixed public `tharunekam/open-math-agents` URL. The workflow retains the existing fixed public mathematical runtime dependencies: the formal-conjectures host commit, its pinned Mathlib and package manifest, and the pinned Lean toolchain/compiler identity. Those public dependency fetches are part of the already used runtime, not an additional project-data search. The request cannot change their URLs or pins.

The exact cache key is restore-only; no save action or restore-key fallback was introduced. A cache miss uses the same pinned elan installer and SHA-256 check. The adapter checks actual host/dependency git identities, tracked cleanliness, toolchain text, Lean version, and full reported Lean commit before and after proof execution. These are the inherited identity checks, not an independent cryptographic audit of cached compiler binaries.

The upload path remains `helper-evidence/`: the bound public source/guard bytes, logs, request/provenance/runtime records, and artifact hashes. There is no instruction to upload another checkout, user workspace, private credential file, or arbitrary filesystem path. No proprietary input was observed among the exact reviewed request inputs. This statement is limited to those inputs and the five candidate files; it is not a repository-wide guarantee.

## Publication and runtime boundary

The root agent's actual original-suite observation is recorded in `resume2-worker-verifier/ROOT_TEST_RUN.json`, SHA-256 `ee3d745f818537bfb2256d1e9f7fde732341418f542249cf3e677fc9a058e03c`: exit zero, 28 tests, 0.058 seconds, `OK`, observed at 2026-11-30 07:05:26 UTC. The reviewer read and hash-checked that record and confirmed it binds the same five candidate files. This is an author-provided record of the actual tool result, distinct from the reviewer's independently executed 21 routing/path cases; it is not a raw compiler log or a Lean result.

The root agent should use the refreshed owned w09 head, retain the five exact reviewed candidate bytes, and create one allowed nonmerge commit. The mathematical checkpoint and review publication can precede it in a separate commit. Any material candidate change, unrelated-path addition to the deployment commit, or failed gate needs resolution before using this review for publication.

The candidate does not modify or execute the official catalog checker, change accepted proof artifacts, accept a target theorem, dispatch a workflow, or mutate another worker's branch. A future hosted run must produce its own complete evidence and verdict. Neither successful Python checks nor this source review supplies a Lean result.
