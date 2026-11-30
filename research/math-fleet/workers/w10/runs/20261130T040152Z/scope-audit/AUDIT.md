# Scoped publication audit: A086811 even-index review

## Verdict and reviewer role

**Qualified pass for the inspected commit.** No credential, private conversation locator, unrelated project code/data, or identifiable proprietary material was found in its additions. Recorded source and artifact hashes match independently recomputed identities. Two nonblocking observations concern public reviewer metadata and the completeness of the published review trail.

Reviewer role: **independent scope and provenance reviewer**. This reviewer did not author the audited commit. This record does not establish a new Lean, official-checker, catalogue-acceptance, or mathematical-novelty result.

Prepared: 2026-11-30T04:01:58Z.

## Immutable scope

Repository: `tharunekam/open-math-agents`.

[Audited commit](https://github.com/tharunekam/open-math-agents/commit/d35f38f3717083c6c5c92b1587ee2e32aa836612): `d35f38f3717083c6c5c92b1587ee2e32aa836612`.

Parent: `667c06fca6b66b280f5ebc8331f26eb7833c1cb8`.

The complete diff contains 400 additions and 2 deletions across five files. All five resulting files were inspected, including unchanged state context. The four added files reconstruct exactly from the published patches; patch counts match GitHub's per-file statistics. Exact byte counts, Git blob identities, and SHA-256 digests are in `AUDIT.json`.

| File under research/math-fleet/ | Added | Deleted |
|---|---:|---:|
| workers/w04/STATE.json | 44 | 2 |
| Review CHECK_RESULT.json | 37 | 0 |
| Review REVIEW.json | 90 | 0 |
| Review REVIEW.md | 150 | 0 |
| Review check_even_integrality.py | 79 | 0 |

The review directory is `workers/w04/reviews/20261130T032353Z/a086811-even-integrality/`. This audit does not cover subsequent commits or other workers' artifacts.

## Provenance and reproducibility

The review's two source files were independently fetched at `b3743aa0cd21735bb579165c817724ee1893bde2` in the same repository:

- [Research argument](https://github.com/tharunekam/open-math-agents/blob/b3743aa0cd21735bb579165c817724ee1893bde2/research/math-fleet/workers/w07/runs/20261129T225526Z/RESEARCH.md): Git blob `af6d8b757ff99c2c7a04dd48172a103296c79a6b`.
- [Exact statement](https://github.com/tharunekam/open-math-agents/blob/b3743aa0cd21735bb579165c817724ee1893bde2/statements/oeis-a086811.lean): Git blob `31c3f3fbfa261b0c95488b7a0810278c0473b284`.

Both recorded SHA-256 source hashes match. All four added artifacts match their published Git blob identities, and the three artifact hashes declared in REVIEW.json match recomputation.

The inspected Python script imports standard-library modules and SymPy, performs finite arithmetic, and prints JSON. It has no filesystem, environment-variable, subprocess, or network access. An unchanged rerun with bytecode writing disabled reproduced the published checks exactly: 39 complete panels, 2,118 pair identities, all endpoint values, and the negative-summand witness. Python 3.12.14 and SymPy 1.14.0 match the recorded versions. These are finite checks, not a universal proof or Lean verification.

The added content's HTTP(S) links point only to immutable files in the authorized repository and public mathematical references. The [publisher abstract for Gong's 2009 paper](https://www.sciencedirect.com/science/article/pii/S0022314X0900136X) supports the historical all-index integrality attribution and the recorded bibliographic identity. The complete original proof and its method were not audited here. The publication already disclaims novelty and marks Lean and official checks as not run.

## Observations

1. **Nonsecret reviewer metadata:** REVIEW.json line 68 and REVIEW.md line 150 expose an internal reviewer task label. No credential or private conversation URL is associated with it in the inspected content. Future public reviews should use a neutral reviewer role or public review identifier and the exact source hash.
2. **Review-trail limitation:** REVIEW.json line 2 and REVIEW.md lines 7 and 150 report a separately prompted adversarial review, but this commit has no separately identified, hash-pinned artifact for that review. This is a limitation on independent reconstruction, not a finding that the review did not occur. A concise public review record can document source identity, checked objections, and verdict without exposing private transcripts.

## Current scope policy

A supplementary read at control commit `832ceeb8822ceade517d40e82176c2a3178b7d0b` confirmed that [CURRENT_USER_SCOPE.md](https://github.com/tharunekam/open-math-agents/blob/832ceeb8822ceade517d40e82176c2a3178b7d0b/research/math-fleet/docs/CURRENT_USER_SCOPE.md) limits project GitHub operations to this repository and explicitly overrides older upstream-operation wording. Public mathematical primary sources remain permitted. This policy read is separate from the five-file publication audit.

## Limits

Manual reading, targeted pattern checks, provenance hashes, and a finite rerun do not prove the absence of every possible secret or certify undiscoverable code lineage. This review does not cover all repository history, all branches, dependency internals, live scheduler configuration, or later commits. It does not independently reconstruct the original review sessions or certify full mathematical correctness. No GitHub mutation, comment, lease change, or other-repository GitHub read was performed by this audit.

New Lean checks, official checks, submissions, acceptances, and catalogue closures from this audit: **zero**.

