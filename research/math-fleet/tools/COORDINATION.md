# Coordination interface

`coordination.py` is an offline planner, not a network client. Schema version 1 has
ten worker records, exact-target records, optional shard overrides, deployment
readiness, a monotonically increasing revision, and a bounded event log. Worker
and target generations are independent fencing counters. A lease lasts 90 minutes;
renew at least every 10 minutes. Hourly/manual overlap for the same worker returns
`busy` without altering the state. Different workers have no long-lived shared lock.

## Snapshot and commit protocol

1. Read the control branch head, then read `CONTROL.json` **at that immutable head**.
   Save the exact UTF-8 bytes and actual blob SHA; do not reformat that snapshot.
2. `python tools/coordination.py plan --state CONTROL.json --action action.json
   --blob-sha BLOB --head-sha HEAD --output proposal.json`.
3. If `result.changed` is false, do not write. Otherwise create the proposed tree and
   commit based on HEAD. Move the branch with `expected_sha=HEAD, force=false`.
   A file update without branch-head CAS does not satisfy this contract.
4. Read back branch head and CONTROL blob. Verify the proposed blob SHA, revision,
   ownership tokens and committed bytes before claiming ownership or publishing.
   On timeout the result is UNKNOWN: read back before retrying. On conflict discard
   the proposal, read a fresh snapshot and re-plan. Never force-push over another run.

`verify-proposal` takes the same snapshot flags plus `--proposal`; it rejects changed
revision, bytes, blob, branch head or altered proposal. It does not perform a commit.

## Actions

Every action has `op`, `now` (timezone-aware ISO timestamp), `worker` and a unique
`run_id`. After acquisition include `worker_generation`. Whenever the worker holds
a target, also include its exact `target` and `target_generation`, including on
heartbeat/finish or while observing a different submission.

- `init --now ISO --output CONTROL.json`: creates deployment not ready. Root can
  use `--ready` only after deployment is complete. `activate` is a one-time revision-0
  action by w01 with the immutable `manifest_sha256`.
- `acquire`: optional `target`, atomically leases the run and target. `take`: select
  a target while the current run has none. `shard TARGET` returns SHA256(UTF-8 ID)
  modulo 10 plus 1, mapped to w01..w10, and the canonical proof branch.
- `heartbeat`: renew both leases. `release_target` or `finish`: include a `reason`;
  the former keeps the run alive. Expired/stale owners cannot release newer work.
- `reassign`: w01's live run only; `assignment_target`, `new_worker`, no active target
  lease. Other siblings are independent; exact target ownership is exclusive.
- `record`: `stage` research/kernel_checked/official_checked/submitted and `evidence`.
  Kernel evidence identifies exact proof SHA256, target, report, statement guard,
  exit code 0, no sorryAx, and an allowed axiom list. Official evidence additionally
  requires exact target filename and candidate head, an accepted unmodified official
  local-check report/revision, and independent review of those bytes. See tests for
  the complete JSON shape. Helpers cannot pass the exact-target official gate.
- `authorize_publish`: include a unique `publish_nonce` (at least 16 characters).
  This creates a 10-minute intent for exact bytes/head/target/fences and canonical
  `math-fleet/proof/<full-target-SHA256>` branch. **Commit and read it back first.**
  Immediately recheck live fences and branch head before the external write.
  Look for the existing exact PR/canonical branch; update an existing own PR.
- `record` submitted: same nonce plus `evidence.submission` containing `pr_url`,
  `head_sha`, `proof_sha256`, `path`. This preserves the prior verification evidence.
- `reconcile_publish`: required after an uncertain external action or inherited
  unresolved intent. Supply `lookup.complete=true`, canonical `branch`, fresh
  `checked_at` (within five minutes), `source_urls`, and either exact `submission`
  metadata or `matching_pr_count=0`. This records an existing PR or clears the intent
  only after a complete lookup. An expired intent alone does not prove no PR exists.
- Pending targets require `purpose=track|repair` to acquire. Replacing a submitted
  record requires explicit `repair_pr_url` and `expected_submitted_head`; prior
  submission evidence is retained, and later submission must use the same PR.
- `observe_acceptance`: any live worker can reconcile `observed_target` already
  recorded as submitted. Supply successful `official_ci` with run URL, exact proof
  hash and checked head, plus matching merged PR metadata, target filename and merge
  commit. The checked PR head is distinct from the merge commit. Intermediate targets
  retain intermediate scope; these counts do not establish their parent conjectures.

This is cooperative concurrency control. It checks evidence consistency; workers
must independently retrieve authentic GitHub/checker evidence. GitHub cannot enforce
our fence atomically on PR creation, so this is not a claim of exactly-once publication.

## Shared runtime

Use `bash tools/runtime_lock.sh exclusive /absolute/runtime -- COMMAND ...` around
all bootstrap, cache, lake builds and the **entire** official checker. Use `shared`
only for pure Lean checks on already-built imports and unique candidate/audit paths.
All participants must use the same `runtime.lock`. Exit 75 means busy: defer that
operation and continue independent useful work. It is not a failed mathematical proof.
No ten-way compiler/cache cloning. Different machines need their own runtime lock.
