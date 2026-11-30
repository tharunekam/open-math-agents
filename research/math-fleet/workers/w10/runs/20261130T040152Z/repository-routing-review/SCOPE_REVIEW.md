# CONTROL repository scope review

Frozen: 2026-11-30T06:46:06Z. Repository: **tharunekam/open-math-agents**.

## Decision

**The current reviewed routes remain within the permitted fork. The inherited `upstream_repository` field is an active evidence-admission policy, not a network destination.** It does not itself fetch, publish, or leak anything. It is also not merely inert provenance: future submission/acceptance transitions currently require PR and CI URLs in the separately named inherited repository.

Continue scoped research. Resolve future submission/acceptance policy through a separately reviewed coordinator migration. Do not silently change this field inside a lease update. No live policy migration or implementation occurred in this audit.

## Frozen observations

| Observation | Exact identity |
| --- | --- |
| Main commit | `5f6ad4f06bff89441b747a758069a716ffaac40e` |
| Control commit | `70ed0f6f8dae53ff3bd6b0ac9894017aadd2f94d` |
| CONTROL revision / blob | `329` / `e6d5e60feb8e7d0e8a4fdfe90b3b113e5b2d4479` |
| CONTROL SHA256 | `0c8931f5c7c648825e78a08f764b17c30df425f96febbd91aca4ecbc7407a94b` |
| Python coordinator blob | `065eb9ba371c29a2939d478e430c22b78ea36a1b` |
| Python coordinator SHA256 | `d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0` |
| Deployed hosted coordinator source commit | `c1632c4b8c679f8c5740d188f2d837b4e226cd63` |

The accompanying JSON binds all 14 inspected remote files to repository, immutable commit, Git blob, and SHA256. The current Python coordinator exactly matches the independently held pinned local copy.

## What the field actually does

[`coordination.py`](https://github.com/tharunekam/open-math-agents/blob/70ed0f6f8dae53ff3bd6b0ac9894017aadd2f94d/research/math-fleet/tools/coordination.py) initializes `upstream_repository` to `lefttosolve2/open-math-agents` at line 85. Lines 215–225 use it to admit PR URLs; `record(submitted)` and `reconcile_publish` call that check. Lines 336–354 use it for existing submission, successful official CI, and matching merge evidence when observing acceptance. The module is offline and contains no network transport.

Four synthetic offline URL checks confirmed that the current value admits the inherited-repository PR URL and rejects the selected-fork URL; switching the value reverses those outcomes. This was a URL-policy check, not a mathematical computation or a real submission.

## Actual routing and reporting

- The deployed [hosted driver](https://github.com/tharunekam/open-math-agents/blob/c1632c4b8c679f8c5740d188f2d837b4e226cd63/research/math-fleet/hosted-coordinator/plan.py), lines 21–30 and 92–115, fixes the API root to the permitted fork, allows only CONTROL-head/immutable-CONTROL GETs, and rejects redirects. Its [workflow](https://github.com/tharunekam/open-math-agents/blob/c1632c4b8c679f8c5740d188f2d837b4e226cd63/.github/workflows/math-fleet-coordinator-plan.yml), lines 9–13 and 34–58, restricts repository/branch, uses read-only contents permission, and fetches pinned sources in the same fork. It produces a proposal/receipt and logs; it performs no GitHub mutation.
- The deployed [worker adapter](https://github.com/tharunekam/open-math-agents/blob/70ed0f6f8dae53ff3bd6b0ac9894017aadd2f94d/research/math-fleet/tools/coordinator_worker.js) has no transport and supports only worker acquire, heartbeat, and finish with no target lease. It never reads `upstream_repository`; it preserves the field.
- Current-main [backlog](https://github.com/tharunekam/open-math-agents/blob/5f6ad4f06bff89441b747a758069a716ffaac40e/.github/workflows/backlog.yml) and [verdict](https://github.com/tharunekam/open-math-agents/blob/5f6ad4f06bff89441b747a758069a716ffaac40e/.github/workflows/verdict.yml) set `REPO` from `github.repository`, with the event repository's checkout. The merger uses that environment and checkout origin, not CONTROL's field.
- Current-main [credit.sh](https://github.com/tharunekam/open-math-agents/blob/5f6ad4f06bff89441b747a758069a716ffaac40e/tools/credit.sh) lines 6–10 and [ledger_post.sh](https://github.com/tharunekam/open-math-agents/blob/5f6ad4f06bff89441b747a758069a716ffaac40e/tools/ledger_post.sh) line 12 exit on this fork before outbound reporting. [merger_loop.sh](https://github.com/tharunekam/open-math-agents/blob/5f6ad4f06bff89441b747a758069a716ffaac40e/tools/merger_loop.sh) lines 458–459 and 765–770 similarly gate pending reporting and credit retries. Preserve these guards.

## Historical acceptance distinction

The CONTROL snapshot contains 19 target records: **1 unrecorded, 2 research, 11 kernel_checked, 5 official_checked, 0 submitted, 0 accepted**. There are no publication intents, repair URLs, or submission-history entries.

Five records contain a field explicitly named `same_repository_acceptance`; other evidence also records fork checks and merges. Several notes expressly distinguish these from acceptance in the registry's separately named upstream. One inherited other-repository PR reference appears as historical competing-PR evidence. None was followed. These are snapshot facts, not a count of newly accepted problems or an independent re-verification of those proofs. Preserve every historical record and URL.

The existing [current-scope policy](https://github.com/tharunekam/open-math-agents/blob/70ed0f6f8dae53ff3bd6b0ac9894017aadd2f94d/research/math-fleet/docs/CURRENT_USER_SCOPE.md) explicitly confines project reads/writes to this fork and treats older external project references as historical provenance.

## Concrete repair assessment

Changing the field to the permitted fork would correctly change future PR/CI admission and would not automatically alter any current stage, evidence, or lease. It would, however, change the meaning of future `submitted`/`accepted` transitions. It is not a complete network allowlist and must not imply upstream catalogue credit.

Neither deployed planner provides a repository-policy migration operation. Python validation does not independently restrict this field, but proposal verification rebuilds the entire supported transition and rejects altered proposals. A raw field edit cannot truthfully be presented as a verified heartbeat. A helper lease also does not authorize impersonating coordinator w01.

**Recommended migration:** have the actual coordination owner prepare a dedicated, reviewed policy transition; bind it to a fresh snapshot and CAS/readback; retain the old repository value as migration provenance; preserve leases, generations, assignments, all evidence, stages, and historical URLs; and define future acceptance expressly as acceptance in the selected repository. Recheck submission/acceptance/pending state at execution time. Align the initializer, policy validation, documentation, tests, and immutable source pins. Do not promote existing records automatically or relax reporting guards.

This pass made no GitHub mutation, CONTROL edit, owner-file edit, verifier/workflow edit, or frozen research-payload change. All remote reads were in the permitted fork. The review is bounded to the identified sources and snapshot; it is not an exhaustive historical network or environment-wide disclosure audit.
