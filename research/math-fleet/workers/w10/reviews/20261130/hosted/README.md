# Hosted verifier result: accepted

The fork's hosted verifier completed an actual official Lean check of the pinned Hilbert5 H2 proof. The job succeeded, and independent inspection of the downloaded artifact confirmed the proof bytes, root-qualified statement guard, complete axiom report, official checker exit codes, immutable request, deployed verifier code, compiler/dependency pins, and checksums.

This is operational evidence for the fork verification workflow. It is not an upstream acceptance or merge, a new mathematical result, or a solution of the full Hilbert fifth problem.

## Run identity

| Item | Recorded value |
| --- | --- |
| Repository | tharunekam/open-math-agents |
| Workflow commit | 2243058c75542b326cfd67bf33b2a43f4f15e32c |
| Event | push |
| Branch | research/math-fleet/w10 |
| Run | [46333145256](https://github.com/tharunekam/open-math-agents/actions/runs/46333145256) |
| Job | [141567348279 — verify](https://github.com/tharunekam/open-math-agents/actions/runs/46333145256/job/141567348279) |
| Attempt | 1 |
| Runner | GitHub Actions, ubuntu-24.04 |
| Job start | 2026-11-30T01:09:22Z |
| Official evidence finalization | 2026-11-30T01:17:05.522354+00:00 |
| Job completion | 2026-11-30T01:17:11Z |
| Job / run conclusion | success / success |

The run's head, the job's head, and the artifact's workflow provenance all match the exact workflow commit above. The request was validated as an executable verification request; this was not a documentation-only skip.

## Exact proof and official result

The target is:

`Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2`

The official lint classifies it as a known catalog step. It proves finite kernel under the specified equal-dimensional Lie-quotient hypotheses.

| Binding | Value |
| --- | --- |
| Source repository | tharunekam/open-math-agents |
| Source commit | c79370c2407cec440352227131f0b5e03d25d96f |
| Proof Git blob | bd1538995f403dde556d7858ab0ce44a84070e74 |
| Source SHA256 | 92402afbb3df0f1a50a28b4c7b4722c73e0e85e556d92efd7c54a6eb4c9b3c0e |
| Source size | 91,214 bytes |
| Actual compiled source SHA256 | 1596a9b81183cbde2ed53edc9de1d6b9852102aa80b8ee326efcd3ff38feef65 |
| Actual compiled source size | 91,337 bytes |
| Official lint exit | 0 |
| Imported-module build exit | 0 |
| Proof compiler exit | 0 |
| Official checker exit | 0 |
| Official verdict | accepted |

The actual compiled submission was independently reconstructed as the exact original source, a newline, the following guard, and the axiom-print command:

```lean
example : _root_.OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1.H2 := _root_.OMA.solution
#print axioms OMA.solution
```

This byte sequence also matches the earlier independent local check exactly. The transparent logging adapter captured the file passed to the real Lake invocation; its code is identical to the deployed logger.

The complete proof log is:

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The transitive axiom report has no `sorryAx` or other forbidden axiom. The proof log contains no warning or compiler error. The prerequisite build completed successfully and emitted 53 existing linter warnings, preserved in full in the build log.

## Pins and provenance

| Component | Pin or observed version |
| --- | --- |
| Official checker repository | lefttosolve2/open-math-agents |
| Official checker commit | e191f84ed55c2358d609a1160837cbc1397e06bd |
| Formal Conjectures commit | 9097e2f90e66d2f6244209cb1c07f7120d17ec53 |
| Mathlib commit | 0df444a360eaa60ab8c11dca51a86af692955474 |
| Lean toolchain | leanprover/lean4:v4.33.1 |
| Actual Lean commit | 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 |
| Actual Lake | Lake version 5.0.0-src+819816b, Lean 4.33.1 |
| Actual elan | elan 4.4.0, commit prefix 3cc76985a |
| Elan bootstrap commit | 3cc76985a1becb3c03cd65c1c5007e6f186ae474 |
| Lean worker threads | 1 |

All nine recorded dependency revisions match the independently retrieved manifest at the pinned Formal Conjectures commit. The manifest itself matches immutable Git blob `fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6`.

The workflow, verifier, logging adapter, and request were bound to the immutable workflow commit's Git tree. Their bytes match the provenance hashes. The official `check.sh`, `lint.py`, and `oma_audit.lean` hashes match the independently pinned official files. The catalog hash also matches the independently checked policy snapshot.

The verification key was independently recomputed from the committed pin fields, proof path, and proof hash:

```text
0b742c48147a347875e6c2587d352b8c784298ecd1f54000c19544b0d73b86e6
```

The full job log shows an initial cache miss and a trusted cache save before the submitted proof executed. No claim is made about the result of a future cache restore or future workflow run.

## Artifact integrity

| Item | Value |
| --- | --- |
| GitHub artifact ID | 15339136682 |
| Name | math-fleet-evidence-2243058c75542b326cfd67bf33b2a43f4f15e32c-1 |
| ZIP size | 62,363 bytes |
| ZIP SHA256 | 5cda7c6ca8b81004fe872c1a8b3b795197bc90130fa7dd300a828809e6d80267 |
| Files inside ZIP | 23 |
| Files independently checked against SHA256SUMS | 22 |
| Checksum-manifest coverage | Every archive file except SHA256SUMS itself |

The downloaded native ZIP matches both GitHub artifact metadata and the digest recorded by the upload step in the complete job log. Every internal checksum matches. The original ZIP is retained alongside the extracted evidence.

The artifact was downloaded only through the exact file URL returned by the GitHub artifact download tool. No Library search or unrelated file access occurred. The temporary signed URL was not retained in this report.

## Evidence files

- `RESULT.json`: machine-readable independent audit result, bindings, classifications, limitations, and file hashes.
- `math-fleet-evidence-2243058.zip`: original downloaded GitHub artifact.
- `github-job.full.log`: complete decoded hosted job log.
- `github-run.json`, `github-job.json`, `github-artifacts.json`: GitHub run, job, and artifact metadata.
- `checksum-verification.json`: independently recomputed internal file checksums.
- `pin-and-provenance-verification.json`: immutable code/request/pin and dependency-revision comparisons.
- `immutable-tree-bindings.json`: deployed Git tree entries and pinned remote manifest identity.
- `pinned-fc-lake-manifest.json`: exact remotely retrieved pinned dependency manifest.
- `pinned-official-oma_audit.lean`: exact pinned auxiliary official checker source.
- `archive-inventory.json`: native ZIP member inventory.
- `artifact/result.json`, `artifact/verdict.json`, and invocation/exit JSON files: actual hosted checker outcome and command records.
- `artifact/source.lean`, `artifact/compiled-submission.lean`, and `artifact/guard.lean`: exact submitted and compiled proof bytes.
- `artifact/proof.log`, `artifact/build.log`, and `artifact/setup.log`: full proof, prerequisite-build, and setup evidence.
- `artifact/request.json`, `artifact/provenance.json`, `artifact/environment.json`, `artifact/axioms.json`, and `artifact/SHA256SUMS`: original hosted request and evidence metadata.

## Scope and remaining unknowns

The verification result is authoritative for this exact fork request and artifact identity. It establishes that the deployed hosted workflow successfully ran the unmodified official checker and produced correctly bound acceptance evidence.

It does not establish upstream PR acceptance or merge. No fresh upstream PR status scan was performed during this artifact audit. The workflow commit and its check are separate from the proof-source commit and upstream PR121933.

The earlier closure audit established that this H2 was already discharged through merged component proofs. This deployment-validation run must therefore count as verification infrastructure validation, with zero new mathematical or catalog obligations closed.

No additional semantic review was performed during the hosted artifact inspection; the separate earlier source review remains attached to the same unchanged proof hash. No guarantee about continuous operation, future requests, or unlimited parallel capacity is inferred from this single successful run.

No remote mutation, rerun, workflow change, local compiler invocation, local runtime modification, or execution of downloaded scripts occurred during this audit.
