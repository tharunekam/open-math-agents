# PR 22 and PR 20: integration audit

Audit completed 2026-11-30 06:50:54 UTC. Read-only review; no remote mutation.
Main snapshot: `5f6ad4f06bff89441b747a758069a716ffaac40e`.

## Conclusion

Both exact proof submissions have independently downloaded, accepted checker
verdicts. Their head bytes equal the bytes actually checked at the synthetic
CI merges. The prerequisite reduction, full reductions and statements trees,
full tools tree, full data tree, and check-proof workflow are identical at both
CI merges and the main snapshot.

This supports integrating the already accepted bytes into main after the root
agent's coordination and current-head checks. The old non-main validation runs
are valid evidence for these exact mathematical/checker inputs; they are not
evidence that either PR has already been merged into main.

## Exact accepted results

| Field | PR 22 | PR 20 |
| --- | --- | --- |
| Leaf | Fan-energy H2 | Weighted-link H1 |
| Head | `ad4d9539e673da977df06a395ba7cae6e499b42b` | `708dee30bb5c5db7349e78e9986f8e38e10fa036` |
| Checked merge | `2f985681e9a02f0424ef54ea8ad547e3c4446ec5` | `ffc48f3e7b9105dc424bd1d864a37dd54fdfe62d` |
| Run | `46361912612` | `46361814208` |
| Job | `141658755134` | `141658440500` |
| Artifact | `15350358372` | `15351286033` |
| Actual verdict | accepted | accepted |
| Compiler errors | none | none |
| Style warnings | 4 | 0 |
| Axioms | propext, Classical.choice, Quot.sound | propext, Classical.choice, Quot.sound |

The exact target namespace for both is
`OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1`;
the targets are its `H2` and `H1`, respectively. The audited theorem is
`OMA.solution`. Both verdicts are type `step`, polarity `proof`, with
empty `errors` arrays. This closes those leaf statements only; it does not
establish the remaining H3 core or the parent Erdős 827 theorem.

The actual downloaded ZIP hashes are:

- PR 22: `36fd68b397fc332b463c8e3b9075d15b13e6ab0a5ff10875af4a751bce17204b`.
- PR 20: `434a7b41463c7ae50e93d09206fb1f5cea25f4408a512806a59b670b5ef370d8`.

They match the artifact API digests and the existing receipt claims. Each ZIP's
`pr.txt` matches the intended PR number. The checker logs explicitly show the
synthetic merge checkout, acceptance, and final accepted-only exit gate.

## Precise changed-file allowlists

PR 22 adds exactly:

`proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H2.lean`

- Git blob: `98eecabc9f891e34ac936ce99af7cb8ff158e98d`.
- SHA-256: `219b51c84d333244435aaa98a89aaec558e9f9bcfa41746d54d7cbd206c49ad7`.
- UTF-8 bytes: 10,491.

PR 20 adds exactly:

`proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H1.lean`

- Git blob: `41b6aa1f743ae8c4347603ae90b63b2b194f8d1a`.
- SHA-256: `262dfc6d02ede2419c826dd95d665708a1aae8b15d63d443fc26e138ddf1d1d7`.
- UTF-8 bytes: 10,940.

PR files APIs and comparisons from current main show these one-file branch
changes. Both files are absent at the main snapshot. Each branch is ahead by
two commits and behind main by seven, with merge base
`bd52a2fbaba43da1b990159816cfa1637ca36f15`.

Both PRs currently target
`proof-validation/base-bd52a2fb-erdos827-open-leaves` and remain drafts.
The comparison result is branch divergence, not a conflict diagnosis against
the proposed new base. The reported `mergeable: true` applies to the old
validation base; re-read mergeability after retargeting.

## Byte identity across both CI merges and current main

| Input | Identical Git object |
| --- | --- |
| Entire tools tree | `02a19b34ce0e6980492a2fbaef584e8882168cd8` |
| Entire reductions tree | `19b8f7e97ff198a9a3fb3da57e0e41aa74047885` |
| Entire statements tree | `6f1d69c374f59299e02a6b46a963c0cb5f929e01` |
| Entire data tree | `757ad802ff8cf5247b8f61d9b6c8f24e4da2bcd6` |
| data/catalog.json | `dfdf3b5d704e110e83e6559721093cfcd7b338d3` |
| Exact prerequisite reduction | `1248d1e17e49d400e3e317b370a8e9fcf9a16a66` |
| tools/check.sh | `0863c4994bab16c572c45e96c10ce850144e9a47` |
| tools/lint.py | `914bb07844255fbc60d56444be5cb9542ddf0823` |
| tools/prooflen.py | `989a33b2cd9cbda33b76a0ce6d33d7b39129a264` |
| .github/workflows/check-proof.yml | `4fae001ee37ca1939c5f26e07aab927b2a77c91f` |

The prerequisite is
`reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean`.
Equality of the entire reductions tree also covers its transitive local imports.
The accepted logs use upstream pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`;
the identical catalog/data tree preserves that pin.

The overall `.github` tree differs between CI and main. The check-proof file
does not. A normal merge or a proof-only commit based on current main preserves
the other current-main files. Do not replace main's tree with either detached
validation tree.

The checker performs linting, checks the pinned dependency commit, builds
imports, appends an expected target using root-qualified names, compiles the
submission, rejects compiler errors, and allows only the three listed axioms.
These are the unchanged checks that accepted the downloaded verdicts.

## Review and branch-protection evidence

Both review-thread queries returned empty arrays, as did both submitted-review
queries. No unresolved thread or submitted change-request review was observed.

The main branch API reports `protected: false`, protection disabled, and no
required status-check contexts. The rulesets listing, including parents, returns
an empty list. The detailed branch-protection endpoint returned HTTP 403,
`Resource not accessible by integration`; the reviewer cannot independently
enumerate administration-only settings from that endpoint. These results are
recorded verbatim. They should not be overstated as unrestricted administrative
authority.

Each exact head has a completed successful GitHub Actions `check` check-run,
corresponding to the job IDs above.

## Recommended integration sequence

1. Use the root agent's current coordination/ownership decision for the two
   exact leaf targets. This audit does not acquire or transfer leases.
2. Re-read the exact PR head and main snapshot. If the accepted proof blobs,
   checker workflow, tools, reductions, statements, and catalog inputs still
   match the verified objects, carry the accepted evidence forward.
3. Retarget the PRs to main, update the old validation-only description to the
   actual integration intent, and mark them ready. Re-read base, head, changed
   files, and mergeability; each must still add exactly its one allowlisted file.
4. Merge using the verified expected head SHA. Preserve current-main changes.
   Integrate the PRs separately to retain the repository's one-file rule.
5. Read back the resulting main commit and proof blob, and record the merged
   state, commit SHA, and accepted receipt.

This sequence does not add a blanket recompilation requirement. A fresh check
is required if the proof/head or relevant checker/dependency inputs change, or
if a current required status check demands it. If a fresh check is run, verify
its actual checkout and verdict; do not assume retargeting alone created such
a run or label an old detached-base run as a main-base run.

The repository's existing `tools/verdict_one.sh` independently requires
`base.ref = main`, checks the current head against the validated head, re-lints
the exact checked file against latest main, and fences its merge by that head.
It also handles accepted drafts by marking them ready. This review has not
invoked that writer or changed its behavior.

## Receipt contents

- `pr22/AUDIT.json` and `pr20/AUDIT.json`: exact result and allowlist receipts.
- Each PR directory: original verdict ZIP, extracted verdict and PR number,
  full checker-job log.
- `api/`: PR, comparison, check-run, review, protection, tree, and artifact
  metadata snapshots.
- `SOURCE_MANIFEST.json`: source-to-ref mappings and local file hashes.
- `sources/`: exact content of 10 distinct blobs covering 22 successful source
  reads. All were rehashed with Git's blob header and matched the expected IDs.

This audit only reads the requested repository and creates local review
receipts. It did not clone a repository, download a toolchain, post a comment,
retarget a PR, change a lease, or perform a merge.
