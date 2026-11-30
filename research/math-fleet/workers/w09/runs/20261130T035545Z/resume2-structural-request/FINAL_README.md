# Final structural helper request: 58 declaration pairs

## Final bound packet

The executable request candidate is `request.json`, SHA-256 `c7460606bc59377efcd0c474114095d6262da53cf8c68ebf142b1f0f65e9be2e`, 14,497 bytes. Its unchanged-adapter verification key is `20644fa65c9f3def55ad9ec1b3363be12af7f263db45ee680f229582f3761752`.

It binds four helpers and exactly 58 selected source/guard pairs, requiring 116 actual source and guard axiom reports:

| Helper | Pairs | Required reports |
| --- | ---: | ---: |
| AffineContainer | 31 | 62 |
| FactorizationChoiceBound | 12 | 24 |
| PrimitiveSolubleAffine | 5 | 10 |
| LabelledPartitionCount | 10 | 20 |
| Total | 58 | 116 |

All four guards are pinned to the actual same-repository commit `a0f0fb8a213b31c857cc00d2d20225f8f2b24dde`. The affine source is pinned to `f8b1198b4cd1be622540b0be4e17ca03096a87ad`; the other three sources use `daa7b35c14108e0dac345fe3196d0ed7b057dd4b`. The request contains each complete source/guard path, Git blob ID, SHA-256, and selected declaration pair. Total source-plus-guard input size is 92,637 bytes.

## Completed review and checks

The guard author was `/root/live_proof_review`; `/root` independently reviewed all 58 complete guard types, section binders, universes, custom definition references, and direct source bindings. That review is `resume2-structural-request-review/GUARD_REVIEW.json`, SHA-256 `d11dbd129abb2c5006cb2971885be3c558acbb82970da55d1f0a557f5ae0c3be`.

The binding author was `/root`; `/root/repository_scope_audit` independently fetched all eight source/guard contents at the exact commits and matched every byte against the reviewed local file and both hashes. It repeated the unchanged adapter's schema, content-key, source/guard-policy, size-limit, and exact assembly checks. That final review is `resume2-structural-final-review/FINAL_REQUEST_REVIEW.json`, SHA-256 `c7c2d3b594890568e091d72c64e5446928ef5e9f929ee4c1717c676f2c561f16`.

All limits pass: four helpers, at most 31 selected pairs in a helper against a cap of 32, 58 total against a cap of 64, and 14,497 request bytes against a cap of 32,768. The 58 selected source names and 116 required report names are unique. The exact assembled SHA-256 values and audit suffixes are recorded by `FINAL_PREFLIGHT.json` and the independently produced `FINAL_STATIC_CHECKS.json`.

The verifier and workflow were independently read at w10 commit `5a3cc8cda0e20156416a12fe9af58b5c9c5ecc02` and retain their original reviewed blobs. This is a historical read-time snapshot, not the base to use without refreshing before publication.

`FINAL_MANIFEST.json` binds the final request, historical preparation files, source inputs, both independent review packets, source-review records, exact deployed runtime snapshots, and this final note. It intentionally excludes its own hash to avoid a circular identity. The final binding review predates this manifest; the coordinator will independently verify every manifest entry before publishing the final checkpoint.

## Relationship to the earlier 56-pair request

The earlier request remains unchanged at SHA-256 `4ac503295b4aa3c91bc66b24b78b1046ff3cb69acd6f55a161ae50a0b6e43999`. No selected source name overlaps with this structural batch.

Complete dependency bodies can occur in multiple compiled helper sources. In particular, the 13 chain theorems remain in the full factor source but are selected by the earlier batch; this batch selects the six dependent-family and six factor-composition theorems. The primitive source retains the affine base, whose 22 interfaces are selected once through AffineContainer here. No earlier compiler or axiom success is assumed.

The canonical-affine, block-coordinate, minimal-block, iterated-family, recursive-coverage, and orbit-product candidates are outside this request. This packet does not change either their source or the earlier request.

## Historical preparation files

`README.md`, `request.template.json`, `PREPARATION_MANIFEST.json`, `PREPARATION_PREFLIGHT.json`, and `GUARD_PREFLIGHT.json` are preserved preparation snapshots. Their pending guard-binding or review statements describe the time at which they were written. The template deliberately still contains null guard commits and fails complete request validation. It is not the request to submit.

The final `request.json`, `FINAL_PREFLIGHT.json`, `GUARD_IMMUTABLE_READBACK.json`, and the final independent review supersede those pending-binding statements. No historical file was rewritten to imply that its evidence was available earlier.

## Publication and execution contract

The intended proposal changes only `research/math-fleet/helper-verifier/request.json` on `research/math-fleet/w10`, with the exact bytes from this packet's final request. Supporting sources, guards, reviews, scripts, and manifests remain at their worker-run paths. No supporting script, workflow, dependency, or policy change belongs in that request-only proposal.

Refresh the live w10 base and coordinate with its owner before merge, preserving the active request until that owner chooses to replace it. The existing validator requires one nonmerge commit whose parent is the push's `before` commit. A request-only squash commit onto the refreshed branch can satisfy that contract; a stale base or a multi-commit push is not established valid by this packet.

This preparation performs no merge or dispatch and grants no lane-owner authorization. Existing fixed public CI dependencies remain unchanged; the request adds only immutable Lean files from `tharunekam/open-math-agents`, with no private or additional project source input.

## Precise status

The exact content binding and static checks pass. The source proofs remain uncompiled by this work, and no actual axiom reports have been observed for this request. The existing CI must still verify Git-tree mode `100644`, the actual event and runtime, all complete Lean proof bodies and guards, and the 116 required actual reports under its existing axiom policy.

The independent content-fetch interface did not expose Git modes; this is recorded in the review rather than treated as an observed check. No compiler, kernel acceptance, official catalog result, or completed H2 theorem is claimed.
