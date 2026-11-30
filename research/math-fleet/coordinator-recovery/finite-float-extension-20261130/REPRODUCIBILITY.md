# Reproducing the finite-float extension checks

The operational source is `research/math-fleet/tools/coordinator_worker_finite_floats.js`; its guide is `research/math-fleet/tools/COORDINATOR_WORKER_FINITE_FLOATS.md`. Both are exact copies of the frozen files in this archive. The original integer-only adapter remains separate.

## Reconstruct the tested layout

Use a fresh local working directory. Copy this archive's frozen author and independent-review files, preserving bytes, into `coordinator-repair/float-support/`. The tests intentionally retain their original relative paths. They expect these sibling directories:

- `coordinator-repair/adapter/`: the original integer-only source and its historical guide.
- `coordinator-repair/review/fixtures/`: the unchanged original Python oracle, archived cases, and original Python golden outputs.
- `coordinator-repair/review/run_js_cases.cjs`: the inherited VM runner.

`DEPENDENCY_INDEX.json` gives the exact six file paths, byte lengths, SHA256 values and Git blob IDs. Obtain each blob through the authenticated GitHub `fetch_blob` tool with `repository_full_name` exactly `tharunekam/open-math-agents` and the listed `blob_sha`. A verified checkout of this same repository can alternatively supply an already-present object with `git cat-file blob <blob-sha>`. Verify both hashes and byte length before saving it at the listed reconstruction path. No moving branch or other repository is needed. No historical commit/path lookup was performed during packaging; the immutable blob IDs are the authoritative reconstruction route.

The large original cases and golden outputs are dependencies, not duplicated deployment files. The historical integer-adapter guide is a provenance input, not the loading instructions for this new version.

## Run in the reconstructed working copy

The Python checks use only the standard library and launch the local Node executable. They make no network calls or remote writes. Run from `coordinator-repair/float-support/`:

```sh
python3 -B test_float_adapter.py
python3 -B independent_review/triage_float_differential.py --result independent_review/REPLAY_TRIAGE_DIFFERENTIAL_RESULT.json
```

Use a fresh result filename for the independent runner: it creates its output exclusively. The author runner writes `FLOAT_TEST_RESULT.json` in the working copy. Preserve the archived result separately when comparing a rerun; do not run against the frozen archival files in place.

The author runner optionally reads a previously captured sibling `python-fallback/CONTROL.snapshot.json`. That snapshot is deliberately excluded and is not needed for the synthetic, inherited or numeric cases. Without it, the one actual-snapshot case is skipped, so the focused plan count and packet digest can differ from the archived author result. Do not fetch or copy a live registry merely to reproduce that optional case. The independent suite is synthetic plus the original archived cases and does not need that snapshot.

`TRIAGE_NATIVE_V8_RESULT.json` records the separately performed native `functions.exec` checks; Node VM success alone does not recreate that observation. `TRIAGE_DECIMAL_TIE_RESULT.json` retains four exact rational tie fixtures with large grid integers encoded as decimal strings. The source and all reported results remain hash-bound by the author and independent manifests.

## Deployment boundary

Publishing this archive does not itself acquire or renew a lease. The owner must supply the actual new immutable source commit after exact readback. The guide checks the fixed connector-reported blob before evaluation and both source hashes before planning. The original branch-head CAS with `force=false`, timeout reconciliation, and exact ownership readback remains required. Only worker-only acquire, heartbeat and finish are supported. Unsupported numeric spellings and all target/publication operations require the original Python coordinator.

No CONTROL snapshot, private registry body, ZIP archive, credential, caller prompt or schedule is part of this payload. Any original-Python heartbeat receipt and root deployment review are separate owner additions.
