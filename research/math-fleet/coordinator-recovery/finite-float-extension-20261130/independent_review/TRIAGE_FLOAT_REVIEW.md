# Independent finite-float coordinator review

**PASS — approve the exact source and corrected guide for a narrowly scoped worker-only deployment.** The added numeric support preserves Python-compatible canonical bytes on the admitted domain. Ownership, fences, timestamp handling, target restrictions and compare-and-swap checks remain unchanged. No remote mutation or deployment was performed by this reviewer.

## Exact reviewed artifacts

| Artifact | SHA256 |
| --- | --- |
| Adapter, 34,813 bytes | `1334b773fc69be7cfd9ac8fa644df7a36a5b90f7f307c4eaf4db4ad72af76358` |
| Corrected loading/domain guide | `9aca313303482d23c59fcca0aa42c5452eae528a475290f5ad49dd8a0dd67cf6` |
| Formatter method and scope note | `c01801b7e52823836e951d76f5571194ed335a00d36bc2dda68a3526c2a4777c` |
| Final author manifest | `606f8be4747a5ab6c8855f168132ff242fd7328827f14e222dcdf9631539f1df` |

The source Git blob is `1a8dcde361b644acee921aaf57a7452836305a1c`. All seven author files and six referenced inputs match their manifest hashes and Git blobs. The unchanged Python oracle is `d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0`; the original integer adapter remains `8092f0bc5a5ed29cf083120fa4d876b712c3f1d60ac9facb5a5d7f1b43f9f622`.

## Source and algorithm assessment

Independently reversing the three numeric dispatch changes and removing the new private formatter recovers the complete original adapter byte-for-byte. The unchanged portions include both hash implementations, Unicode ordering, timestamps, state and lease validation, every generation/run fence, action whitelisting, rejection of selected target leases, transition logic, exact raw snapshot verification, complete proposal rebuilding and the external CAS/readback protocol. The public API is unchanged.

The formatter reads the exact binary64 significand and exponent with DataView. Its rational midpoint interval handles the asymmetric lower gap at normal powers of two and the shared spacing across the smallest-normal/subnormal boundary. Endpoint inclusion follows the even significand rule. Exact BigInt divisions find admissible decimal grid points; increasing precision selects a shortest representation, then nearest distance and even final decimal digit resolve ties. The 17-digit argument is sound: the nearest grid point has relative error at most 5e-17, smaller than the minimum relative binary rounding room 2^-54. The supported non-integral domain keeps the binary denominator shift positive and the decimal scale within the bound. Python's notation threshold and exponent padding are rendered explicitly.

This is ordinary algorithm review supported by differential evidence, not a machine-checked theorem over every binary64 input.

## Independent verification

| Check | Result |
| --- | --- |
| Numeric tokens against Python canonical text and exact binary64 bits | **21,111 passed**, comprising 21,072 supported and 39 rejected |
| Original archived coordinator cases | **182 passed**, with exactly one intentional expectation change: retained fractional metadata is now supported |
| Total coordinator cases including float-carrying plans and tamper tests | **215 passed** |
| Direct unsupported numbers/accessor and inherited primitive negative-zero behavior | **6 passed**, no accessor execution or input mutation |
| Actual `functions.exec` V8 numeric canonical text/SHA256/Git-blob checks | **12 passed** |
| Actual V8 full Python proposal, object/text verification and changed-head rejection | **Passed** |
| Additional exact decimal-output halfway fixtures, both signs and both even-digit directions | **4 passed** |

The numeric suite covers every non-integral binary exponent region, adjacent representable values, decimal exponent boundaries, subnormals, exact binary halfway decimal tokens, nearby tokens and a fixed seeded mantissa sample. The separate decimal-output fixtures are the exact rationals ±131071/131072 and ±131069/131072; their two nearest decimal-grid candidates tie, so the even final digit is tested directly. Large exact grid integers are stored as decimal strings in that evidence.

The coordinator cases cover floating metadata through acquire, heartbeat, finish and verification; busy/same-run behavior; expiry, microseconds and stale generations; malformed schema/configuration and fractional fences; retained other-worker targets/publication intents; unsupported operations; unsafe integer overflow; raw blob and branch-head changes; full proposal tampering; and input nonmutation. The native V8 checks require no Node, crypto or TextEncoder globals. No live CAS race or lease mutation was performed.

## Numeric rejection policy

The narrowed domain is safe and clearly documented. Raw decimal/exponent tokens are admitted only when their correctly rounded binary64 value is finite and non-integral. Nonzero subnormals are supported. Tokens yielding an integer, either signed zero, underflow to zero or a nonfinite value are rejected. This prevents losing Python's float-versus-integer distinction and producing a different state hash. For example, accepting `1.0` as the JavaScript primitive 1 would incorrectly allow canonical `1` in place of Python's `1.0`.

Primitive integral JavaScript values retain the old API meaning of safe Python integers; primitive -0 still normalizes to integer zero. That is explicitly distinguished from support for a Python negative-zero float. CONTROL always enters as exact raw text; callers should also supply raw action/proposal text when original numeric-token types or duplicate keys matter. A rejected record must remain intact and be handled by the full Python coordinator.

## Resolved documentation issue

The initial guide checked the connector-reported fixed blob only after evaluating the fetched source and still named the old source path. Root and this reviewer independently identified that issue. The final guide places the fixed blob comparison **before eval**, names `research/math-fleet/tools/coordinator_worker_finite_floats.js`, and recomputes both source hashes before any planning. It correctly identifies authenticated retrieval at an immutable commit as the primary trust boundary; self-hashing loaded code is not presented as an independent trust bootstrap. The implementation and test bytes were unchanged by this correction.

## Deployment recommendation

Publish this exact implementation under the distinct finite-float filename, preserving the original adapter, and bind callers only after exact readback at the new immutable commit. Use the corrected loading sequence. Continue the original `expected_sha`/`force=false` branch-head CAS and exact post-commit ownership readback; a locally valid proposal is not ownership. Target-bearing leases and target/evidence/assignment/publication actions remain outside this adapter, and unsupported numeric spellings must fall back to Python without deleting or coercing evidence.

No further implementation repair or numeric test expansion is needed for this reviewed scope. Actual deployment and caller-pin updates belong to the authorized owner workflow. This review changed no original adapter, oracle, prompt, CONTROL or branch.
