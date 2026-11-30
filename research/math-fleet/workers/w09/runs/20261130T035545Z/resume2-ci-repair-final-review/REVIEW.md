# Independent final repair-request binding review

**Verdict:** pass for immutable input binding, unchanged type/guard preservation,
and unchanged-adapter preflight. No correction is requested. This report does
not assert successful compilation, kernel checking, or new actual axiom results.

Reviewer: `/root/counting_formalization`. Request/binding author: `/root`.
This is an independent review of the final request and its immutable bindings.
It does not replace the separately recorded source and guard reviews.

## Exact request and input commit

- Repository: `tharunekam/open-math-agents`.
- Input commit: `9838a609451b08e489162124b6778616fe02ff10`.
- Request: `resume2-ci-repair-request/request.json`.
- Request SHA256: `d936fdb9281a504bfdc00cd064db3ee97d0b38dd451cca35109ff415be6e158b`.
- Request Git blob: `8f469d17b5500779ec791426e5c7bf367b7bded4`.
- Request size: 14,717 bytes.
- Full verification key: `ff42ce93c5737fc01dceefe8f5fae452c46c218f7e46d926f5d1758c799a21ba`.

The reviewer fetched all eight source/guard files directly from GitHub at that
exact commit using the connected repository file reader. No branch name or
moving default ref was substituted. Each returned base64 payload was decoded,
checked against its local reviewed file byte for byte, and independently hashed
as both SHA256 and a Git blob. The computed blob also matches the blob reported
by GitHub. All eight checks passed. `REMOTE_READBACK.json` records every exact
path, URL, returned/computed blob, SHA256, and byte count; `remote/` preserves the
independently fetched bytes.

## Batch contents and limits

| Helper | Pairs | Source bytes | Guard bytes | Assembled bytes |
| --- | ---: | ---: | ---: | ---: |
| bounded-orbit-kernel-lift-counting | 12 | 11139 | 5268 | 18443 |
| linear-automorphism-subgroup-bound | 26 | 20763 | 7924 | 33355 |
| factorization-chain-count | 13 | 9187 | 3709 | 15006 |
| container-order-arithmetic | 6 | 2698 | 1157 | 4771 |

There are four helpers and 57 theorem/guard pairs, requiring 114 actual axiom
reports. Every report name is distinct. The eight source/guard files total
61,845 bytes. The request, each individual source and guard, the total input,
the helper count, the per-helper declaration counts, and the aggregate
pair count all satisfy the existing limits.

The previous run's result was read to identify the accepted exponent helper.
That helper and all its declaration/guard names are absent from this request.
Its five accepted pairs are not being rerun.

## Type and guard preservation

For each of the three repaired helpers, the public source theorem headers are
identical to the actual failed CI source, the guard is byte-identical to the
actual previous guard, and the complete declaration-pair array is unchanged.
Thus the request asks for the same 51 repaired theorem/guard pairs.

The six added affine-order estimates use the unchanged arithmetic source
`b24b96ed…` and guard `7284a0bb…`. I read the guard, checked all six complete
type headers against the source, checked their matching BigOperators scope,
and verified the exact guard-review hash
`e0064471054bf93ecd1f10d2c70c15482025b21002fe668258fca31af66ede37`.
All four prior repair/source/guard review references listed in the author's
preflight report match their actual local hashes.

## Unchanged-adapter preflight and independent key

The local adapter is unchanged at SHA256
`e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf`.
Only its pure `validate_request`, `assembled_bytes`, and `verification_key`
functions were run. No dependency fetch, compiler invocation, event activation,
or remote mutation was performed. The snapshot is the reviewed original
adapter; it is not represented as byte-identical to the w09 adapter that differs
in its routing constants.

I checked the adapter code for the schema, caps, lexical source/guard policy,
root-qualified source references, audit generation, and key algorithm. Its
runtime pins equal those in the actual first CI provenance. All four regenerated
assemblies and audit blocks exactly match the author's preflight hashes and
local assembled files. The requested audit names are the exact 114 expected
names, in the same order.

The key was recomputed twice: once by the unchanged adapter and once by an
independent construction of the canonical pin/helper/path/hash/declaration JSON.
Both yield the full key above. `VERIFICATION_KEY_INPUT.json` preserves the exact
canonical bytes whose SHA256 is that key.

`verify_bindings.py` reproduces these checks from saved readback bytes and the
same project tree. It performs no Lean or network invocation. The results are
in `BINDING_CHECK.json`; the source and guard inputs, request, adapter, and
existing request files were not modified during review.

## Scope of the pass

The exact request is suitable for the coordinator's separately authorized
one-file activation. This review neither activates it nor verifies a future
activation commit. The pending native rerun must still compile all four exact
assemblies and produce acceptable transitive-axiom reports for every source and
guard declaration. No target-level conclusion or catalogue acceptance is
claimed here.
