# Offline JavaScript worker lease planner: non-integral float extension

`coordinator_worker.js` is a small, self-contained adapter for environments that
can evaluate JavaScript but cannot execute `coordination.py`. It implements only
the Python coordinator's **`acquire`, `heartbeat`, and `finish` actions with no
target lease**. It does not contain a transport, perform a remote mutation,
activate deployment, change authorization policy, or establish ownership by
itself. `coordination.py` remains the coordinator for every target, evidence,
assignment, publication, and acceptance operation.

## Numeric extension and limits

This version extends the previously reviewed integer-only adapter only for
finite, non-integral binary64 numbers. It preserves fractional evidence already
present in CONTROL without coercing it to a string or rounding it to an integer.
It does not broaden the action set, alter the protocol, or remove any schema,
lease, fence, safe-integer, branch-head, or proposal-integrity check.

The standalone source now also requires the standard ArrayBuffer and DataView
built-ins. It still has no imports, transport, filesystem, Node dependency, or
cryptographic-global dependency. FLOAT_CANONICALIZATION.md explains the exact
formatter and the deliberate rejection of integral float tokens. Deployment
still requires the owner's immutable source pin and the external CAS/readback
protocol below. These local files do not install themselves or change workers.

## Load and plan

Evaluate the complete, reviewed source file in the JavaScript execution realm.
It installs `globalThis.MathFleetWorkerCoordinator`. It uses only ordinary
JavaScript built-ins including BigInt, ArrayBuffer, and DataView; it has no imports or Node dependencies and
does not use `crypto`, `TextEncoder`, `atob`, or `btoa`.

```javascript
const coordinator = globalThis.MathFleetWorkerCoordinator;
const proposal = coordinator.plan(
  exactControlText,
  {
    op: "acquire",
    now: "2026-11-30T12:00:00.123456Z",
    worker: "w03",
    run_id: "w03-unique-run-id",
    target: null
  },
  fetchedControlBlobSHA,
  capturedBranchHeadSHA
);
const verified = coordinator.verifyProposal(
  proposal, exactControlText, fetchedControlBlobSHA, capturedBranchHeadSHA
);
```

The caller supplies the exact decoded UTF-8 text of `CONTROL.json` fetched **at
the captured immutable branch head**, together with its real Git blob SHA and the
head SHA. Do not reconstruct or reformat that input. The adapter independently
computes the raw Git blob SHA before parsing it. A SHA only establishes byte
consistency; authentic retrieval and the relationship between file and branch
head remain the caller's responsibility.

`plan(rawControlText, action, blobSHA, headSHA)` returns the same proposal shape,
protocol string, canonical proposed bytes, state digests, and confirmation
fields as `coordination.py` on the supported domain. `action` may be a plain JSON
object or raw JSON text. A raw string is useful when duplicate-key detection is
needed before any caller-side JSON parsing.

`verifyProposal(proposal, rawControlText, blobSHA, headSHA)` binds the proposal
to the exact raw snapshot, its canonical state digest and revision, and the
captured branch head; it recomputes and compares the complete proposal. It
returns the Python verifier's result. `proposal` may also be raw JSON text.

The remaining exposed functions are deterministic utilities:

| Function | Result |
| --- | --- |
| `content(value)` | Python-compatible sorted, two-space, non-ASCII-preserving JSON plus a final newline |
| `digest(value)` | SHA256 of `content(value)` encoded as UTF-8 |
| `gitBlobSHA(text)` | SHA1 of the exact UTF-8 Git blob header and text |
| `sha1(text)`, `sha256(text)` | SHA1 or SHA256 of exact UTF-8 text |
| `parseJSON(text)` | Strict JSON parse rejecting duplicate keys and unsupported numbers |
| `validate(state)` | `true` after full state validation; otherwise throws |
| `timepoint(timestamp)` | Exact `BigInt` microseconds since `0001-01-01T00:00:00Z` |
| `iso(microseconds)` | Normalized UTC timestamp using Python's six-digit fractional format |

Errors throw `CoordinationError`, with `remote_write_performed: false`. No input
object is mutated, including when a plan or validation fails.

## Connector-only worker loading instructions

The deployment owner supplies the full, reviewed **40-character immutable
commit SHA** that contains this adapter. Fetch exactly
`research/math-fleet/tools/coordinator_worker_finite_floats.js` in
`tharunekam/open-math-agents` at that immutable commit through the authenticated
GitHub connector. Capture its exact decoded UTF-8 text and the returned Git blob
SHA. Do not substitute a moving branch name, an arbitrary download, a partial
tool response, or a locally edited copy. This document does not invent a commit
pin before the reviewed files have actually been deployed.

The frozen source for this version has these byte identities:

| Identity | Value |
| --- | --- |
| UTF-8 byte length | `34813` |
| SHA256 | `1334b773fc69be7cfd9ac8fa644df7a36a5b90f7f307c4eaf4db4ad72af76358` |
| Git blob SHA | `1a8dcde361b644acee921aaf57a7452836305a1c` |

Each `functions.exec` call has a fresh execution realm. Evaluate the complete
pinned source in the same call that uses the coordinator. The source may be
carried between calls as an exact string; the evaluated global does not persist.
The immutable commit pin and authenticated retrieval are the primary trust
boundary. Before evaluation, reject a connector-reported source blob that does
not match the frozen expected blob. Then recompute both source hashes using the
loaded API before planning. Those later self-checks do not replace authenticated
immutable retrieval; an already trusted hashing helper may additionally check
the source text before evaluation. The separate deployed filename preserves the
old integer-only adapter. The example does not fetch or evaluate a moving ref:

```javascript
// Inputs come from exact connector responses at captured immutable commits.
// adapterSourceText: source at the deployment owner's reviewed commit pin.
// fetchedSourceBlobSHA: that source file's connector-reported Git blob SHA.
// exactControlText/fetchedControlBlobSHA: CONTROL.json at capturedBranchHeadSHA.
// action: acquire, heartbeat, or finish, with no target lease.
const sourceSHA256 = "1334b773fc69be7cfd9ac8fa644df7a36a5b90f7f307c4eaf4db4ad72af76358";
const sourceBlobSHA = "1a8dcde361b644acee921aaf57a7452836305a1c";
if (fetchedSourceBlobSHA !== sourceBlobSHA) {
  throw new Error("Fetched source blob does not match the reviewed pin; do not evaluate");
}
(0, eval)(adapterSourceText);
const c = globalThis.MathFleetWorkerCoordinator;
if (c.sha256(adapterSourceText) !== sourceSHA256 ||
    c.gitBlobSHA(adapterSourceText) !== sourceBlobSHA) {
  throw new Error("Reviewed adapter bytes do not match; stop and report the mismatch");
}
if (c.gitBlobSHA(exactControlText) !== fetchedControlBlobSHA) {
  throw new Error("CONTROL snapshot bytes do not match the fetched Git blob");
}
const proposal = c.plan(
  exactControlText, action, fetchedControlBlobSHA, capturedBranchHeadSHA
);
const verified = c.verifyProposal(
  proposal, exactControlText, fetchedControlBlobSHA, capturedBranchHeadSHA
);
// Return or retain proposal unchanged; external CAS/readback follows below.
```

Do not edit the source, relax a rejection, substitute JavaScript `Date` for the
timestamp code, reconstruct a smaller state, or add target/publication handling
inside a scheduled run. A source revision requires renewed independent review,
differential tests, and a new immutable deployment pin. A worker encountering a
target-bearing lease must use the full coordinator or stop that mutation and
report the blocker. This fallback enables worker lease coordination only; the
existing scope and authorization rules for research work remain in force.

## Required external commit protocol

The existing [coordination contract](COORDINATION.md) remains mandatory:

1. Read the control branch head and fetch `CONTROL.json` at that immutable head.
2. Plan and verify the proposal against those exact bytes and SHAs.
3. If `result.changed` is false, do not write. The unchanged outcomes are
   `deployment_not_ready`, `busy`, or `already_owned`, matching Python. A
   canonical `proposed_content` in an unchanged proposal is not a reason to
   reformat the remote file.
4. Otherwise create the tree and commit on the captured head. Move the branch
   only with `expected_sha` equal to that head and `force=false`. A file update
   lacking branch-head compare-and-swap does not meet the contract.
5. Read back the branch head, exact control content/blob, revision, and ownership
   tokens before treating the lease as acquired or renewed.
6. A failed CAS invalidates the proposal. Re-read and re-plan. A timeout is
   **UNKNOWN**: read back before retrying. Never force-push over another run.

Acquiring creates a new worker generation and a 90-minute lease. Heartbeat
requires the current `run_id` and `worker_generation`, then renews it for 90
minutes. Finish requires the same current fence plus a nonempty `reason` and
clears the lease. Renew at least every ten minutes. Exact expiry is already
expired. A new acquire after expiry increases the generation, so an old run
cannot heartbeat or finish a newer run.

For heartbeat and finish, include the tokens from the confirmed current lease:

```javascript
const action = {
  op: "heartbeat", // or "finish" with reason: "checkpoint committed"
  now: "2026-11-30T12:10:00.123456Z",
  worker: "w03",
  run_id: "w03-unique-run-id",
  worker_generation: confirmedGeneration,
  target: null
};
```

## Strict supported domain

The adapter is intentionally narrower than Python's permissive JSON/runtime
edge cases. It fails closed; it never falls back to a different action or
silently drops unknown state fields.

- Only `acquire`, `heartbeat`, and `finish` are accepted. Action fields are
  limited to `op`, `now`, `worker`, `run_id`, `worker_generation`, `target`, and
  `reason`. In particular, `target_generation`, `purpose`, `evidence`,
  publication fields, and assignment fields are rejected.
- `target` must be absent or exactly `null`. The selected worker's existing
  lease must also have `target: null`, even if it is expired, belongs to a
  different run, or deployment is not ready. An expired target-bearing lease
  requires Python recovery; the adapter never drops or renews a target.
- Other workers may hold targets. Every existing worker/target backlink,
  generation, exact expiry string, result stage, and assignment is validated
  under the original invariants. Targets, publication intents, evidence,
  assignments, other workers, and unknown fields are preserved. The selected
  lease is replaced or cleared only where Python would do so. Changed plans
  update the revision/time and retain the last 100 events, exactly as Python.
- Integer tokens retain the original safe range, -9007199254740991 through
  9007199254740991. Revision and generation increments outside that range are
  rejected, and boolean or fractional fences are rejected.
- Raw decimal/exponent tokens are accepted only when their correctly rounded
  binary64 value is finite and non-integral. This includes 1800.307, 1460.627,
  negative fractions, and every nonzero subnormal value. Their canonical decimal
  spelling is computed from exact BigInt rounding intervals and follows Python's
  shortest representation, fixed/scientific threshold, and exponent padding.
  JavaScript's Number-to-string or JSON.stringify numeric spelling is not used.
- Float tokens that round to an integer are rejected even when the integer is
  safe: 1.0, 1e0, 0.0, -0.0, and 1e20 are examples. Overflow/nonfinite values,
  NaN, Infinity, and underflow-to-zero float tokens are also rejected. This is
  deliberately not general Python-float support: a plain JavaScript Number
  cannot retain Python's int-versus-float identity at an integral value.
- Primitive JavaScript numbers passed in an object keep the original rule:
  integral values are treated as Python integers and must be safe; primitive
  negative zero normalizes to integer zero without mutating the input. Finite
  non-integral values are treated as Python floats. If raw input may contain
  integral float spellings, pass its original JSON text instead of parsing it
  first. parseJSON rejects those spellings before type information is lost.
- Raw JSON duplicate keys are rejected at every depth, including keys that
  collide only after escape decoding. Object inputs must already be plain JSON
  data: no functions, accessors, symbols, cycles, sparse arrays, non-enumerable
  data fields, or custom object types. Duplicate keys already discarded by
  another parser cannot be recovered; pass raw text when that matters.
- Strings must contain valid Unicode scalar values. Lone UTF-16 surrogates are
  rejected instead of being silently replaced during UTF-8 encoding. Object
  keys sort by Unicode code point, matching Python rather than JavaScript's
  default UTF-16 sorting. All supported unknown JSON values are retained.
- State structure must contain the normal schema-1 objects and event array;
  leases are objects or `null`. Worker run IDs are nonempty strings. Empty or
  false-valued substitute records, boolean generations, and other malformed
  values sometimes tolerated by Python truthiness are rejected.
- Timestamps use calendar dates `YYYY-MM-DD` with years `0001..9999`, a
  one-character date/time separator, and an ISO clock. Extended `HH:MM:SS`
  and basic `HHMMSS` clocks, reduced hour/minute forms, and decimal `.` or `,`
  fractions are supported. A timezone is required: `Z` or signed
  `HH`, `HHMM`, `HHMMSS`, `HH:MM`, or `HH:MM:SS`, optionally with a fraction.
  Unsupported basic calendar dates, week dates, ordinal dates, leap seconds,
  missing zones, and out-of-range UTC results are rejected. A `Z` separator is
  rejected because the Python wrapper replaces every `Z` with `+00:00`.
- Timestamp fractions longer than six digits are truncated exactly as by
  `datetime.fromisoformat`, never rounded. Offset normalization and microsecond
  comparisons use `BigInt`, never `Date` or millisecond arithmetic. Python's
  interpretation of reduced-time fractions as fractional seconds, its offset
  minute/second carry, and its zero-whole-second fractional-offset behavior
  are preserved. Normalized timestamps include six fractional digits only when
  microseconds are nonzero. Overflow at year 9999 during renewal is rejected.

This adapter does not change the proof/checker rules, permit target work without
its lease, or authorize a PR, target record, or upstream publication. A runtime
that lacks the full coordinator must continue to fail closed for those actions.
