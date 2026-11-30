# Exact supported recovery for the expired w07 target lease

This is a local planning route using the unchanged original coordinator.
It performs no remote write and grants no proof/publication status.

## Original semantics

The original source is
open-math-agents/research/math-fleet/tools/coordination.py,
SHA256 d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0.
The associated COORDINATION.md SHA256 is
1281054f43b919bc3f5dd2cbba10708cb24f5c841ea397cd67a4969a520ebc5c.

Every finish, release_target and heartbeat calls worker_auth, which first
requires a live worker lease. Live means expires_at is strictly later than
the action time. Therefore an expired generation-five finish is rejected
even when all old worker and target tokens are supplied correctly. The
error is: "worker lease expired or absent; acquire a new generation".

Acquire on an expired lease first calls drop_target. This clears the
target lease only when its worker, run_id and worker_generation match
the expired worker lease. It preserves the target's generation,
record/evidence, submission history, unresolved publication intent,
and all other fields. A target-free acquire then increments the worker
generation and installs a new live lease with target null.

The supported recovery is two separate committed actions:

1. Acquire a distinct, unique recovery run for w07 with target null.
2. After confirming that commit and reading a fresh snapshot, finish
   only that new recovery run/generation with a reason.

In the reviewed case these are worker generation 5 to 6, then generation
6 retained with its lease cleared. A later normal worker acquisition
increments to 7. Do not impersonate or resume the expired generation-five
run. Do not combine uncommitted intermediate proposals into one remote
write or change the portable adapter's target rejection.

## Narrow wrapper and guards

ROOT_PLAN_W07_RECOVERY.py SHA256:
c4024e8f3b3c5a8b3bb6c44f00fe59ebe8dadd7ad0b8cbc858336bffdb05a8d4.

The wrapper requires the exact original source hash, valid head/tree/blob
metadata for tharunekam/open-math-agents, exact raw snapshot Git blob,
valid coordinator state, ready deployment, and a current UTC action
time no earlier than state.updated_at. It never repairs or reformats the
input snapshot and must run without Python optimization.

Acquire additionally requires all of:

- Worker w07 is generation 5, with worker_generation 5 in its lease.
- Old run is w07-proof-continuation-20261130T0705Z.
- Old target is
  Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1.
- The old expiry is exactly the instant 2026-11-30T10:10:18Z and is
  expired at the current action time.
- The paired target lease exists, has the same worker/run/generation/
  expiration and exact target, has the target record's generation,
  and is also expired.
- The proposed recovery run differs from the old run and from run IDs
  appearing in current worker/target leases, publication intents or the
  retained event history. The caller supplies a fresh unique identifier;
  bounded history is not a proof of global uniqueness.

Any newer worker generation, changed old fence or expiration, or live
old lease fails closed. The new lease must be exactly generation 6
with target null and the original 90-minute duration.

Finish requires a fresh snapshot containing the exact supplied recovery
run, generation 6 in both worker and lease, target null, and a currently
live lease. It cannot finish a different or later run. It leaves all
targets unchanged, even if another worker has acquired the formerly
expired target between the two phases.

Both phases invoke the original CLI plan and verify-proposal. The wrapper
then checks the exact permitted state differences: all workers other than
w07, all target nonlease fields, every assignment, and all unrelated or
unknown fields remain unchanged. Acquire clears only the matched expired
target lease; finish clears only the new worker lease. Revision, timestamp
and the bounded event tail follow the original rules. Fractional evidence
values pass through the original Python canonical serializer.

## Caller sequence

Each metadata file contains head, tree and blob from a fresh immutable
snapshot, plus repository if supplied. The snapshot must be saved as its
exact fetched bytes. Use distinct empty output directories.

~~~sh
python3 -B coordinator-repair/python-fallback/ROOT_PLAN_W07_RECOVERY.py \
  --phase acquire --snapshot FRESH_CONTROL --metadata FRESH_META \
  --run-id UNIQUE_RECOVERY_RUN --output-dir EMPTY_ACQUIRE_DIR
~~~

Reassemble the JSON content chunks in chunk_index order. Commit the exact
proposed content on expected_head, use branch-head CAS with force false,
and verify the resulting head, CONTROL blob, revision, bytes and new
generation-six ownership token. A failed CAS invalidates the proposal;
an uncertain response requires readback before retrying.

Then fetch a new immutable CONTROL snapshot and its new head/tree/blob:

~~~sh
python3 -B coordinator-repair/python-fallback/ROOT_PLAN_W07_RECOVERY.py \
  --phase finish --snapshot NEW_FRESH_CONTROL --metadata NEW_FRESH_META \
  --run-id THE_SAME_RECOVERY_RUN --output-dir EMPTY_FINISH_DIR
~~~

Apply and read back this second proposal independently. Only after the
second confirmed commit is w07 free for a new normal acquisition.
No worker execution, target take, publication reconciliation, or evidence
promotion is performed by this utility.

Each transport JSON chunk is at most 30,000 bytes. The small stdout
metadata gives expected head/tree/blob/revision, confirmation hashes,
resulting fence, chunk paths/hashes, and preservation-audit hash.

## Local validation boundary

W07_RECOVERY_SELFTEST.json records successful original-CLI plan and
verify for both phases using the already saved revision-520 snapshot
and a clearly synthetic after-acquire snapshot for the finish test.
It also checks rejection of a newer generation, a different finish run,
and expired old finish. Both preservation audits and exact transport
reassembly passed. Maximum serialized chunks were 27,076 and 27,074 bytes.

The self-test did not perform a remote CAS or confirm ownership. Its
proposals are stale/synthetic and must never be applied. Production use
requires the caller's fresh two-phase sequence above.
