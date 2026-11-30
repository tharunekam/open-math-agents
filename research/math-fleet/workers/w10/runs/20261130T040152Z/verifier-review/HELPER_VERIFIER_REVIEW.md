# Independent review of the helper verifier

**Verdict: approved for the initial helper execution at the exact file hashes in HELPER_VERIFIER_REVIEW.json.** No blocking issue remains for this reviewed request. This is a deployment and evidence-contract review, not a Lean verdict.

Reviewer role: independent scope, provenance, and verification-contract reviewer. The reviewer did not implement the adapter. Reviewed at 2026-11-30T04:11:21Z.

## Exact request

The request is restricted to `tharunekam/open-math-agents`, branch `research/math-fleet/w10`, and immutable source bundle `cbbaa0db7f2dbe0348617f1d7e875815fdf554ff`.

- Request SHA-256: `4acb2aaa5be9b3636271c062bc8450219765334909076886e991ca37f6fd817c`.
- Verification key: `ed15bbd321291da481c1e7fa7f2e8a0843739c9169c4915fa0594df2c17a1297`.
- ParityPairing: six source declarations and six named guards.
- TruncatedCyclotomicPair: eight source declarations and eight named guards.

All four source/guard files were independently fetched from that repository and commit. Their Git blob IDs and SHA-256 digests match the request, and their immutable Git tree modes are 100644. The actual guards explicitly state the reviewed helper types and directly apply the corresponding root-qualified source declarations.

## Checks performed

The independent reviewer inspected the workflow, adapter, tests, documentation, request, runtime-pin evidence, and the actual source/guard inputs. All **28 contract test methods passed**, exit 0, under isolated Python. These tests include synthetic evidence fixtures and a real local Git-tree fixture; they do not run Lean.

The reviewed boundary includes fixed owner-repository acquisition, immutable commit/path/blob/hash checks, bounded inputs, fixed compiler commands, source and guard axiom reports, missing/duplicate-report rejection, timeout/signal classification, before/after dependency identity checks, read-only Actions contents permission, disabled credential persistence, and no repository-secret references.

The helper workflow shares the existing verification concurrency lane. It restores only the exact trusted pre-proof cache key, never saves a cache, and does not fetch or invoke the official checker. Compiler and mathematical dependency pins are explicit.

## Corrections verified during review

The final adapter now rechecks the exact validated request-byte digest and the complete ordered input-provenance list. Changed commit metadata, missing/duplicate entries, changed declarations, and changed assembly identities fail the focused regression tests. A string-only source-reference occurrence no longer satisfies the lexical guard-reference check.

## Evidence limits

The token scan is not a hostile-code sandbox. Independent review of exact source and guard types remains required. Compiler, dependency, trusted-cache, and hosted-runner assumptions remain explicit. This audit approves the initial execution path; it does not guarantee the first hosted run will succeed.

The actual run must compile the exact assembled bytes and return all 28 named source/guard axiom reports with only propext, Classical.choice, and Quot.sound allowed. Until that evidence exists, these helpers remain uncompiled in this review.

Official-checker status, catalogue acceptance, full A086811 correctness, and mathematical novelty are not established. This reviewer performed no GitHub mutation or lease action.

