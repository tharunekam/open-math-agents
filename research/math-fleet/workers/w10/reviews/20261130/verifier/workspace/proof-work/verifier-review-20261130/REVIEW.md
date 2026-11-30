# Independent review of the math fleet verifier

**Verdict: approved for the initial hosted deployment-validation run. No blocking code findings remain in the exact bundle reviewed below.** This is an offline implementation review; it does not establish that a GitHub Actions runner is operational or that this new workflow has run Lean.

The reviewer made no implementation, runtime, cache or remote changes. Findings were sent to the author, who implemented the fixes. The review artifacts and offline fixture/log outputs are the only files written by the reviewer.

## Findings resolved before deployment

| ID | Original issue | Verified correction |
|---|---|---|
| V001 | The first draft skipped a request whenever its proof/pins matched the immediately preceding request, regardless of the preceding outcome or verifier changes. A verifier fix or retry could therefore skip compilation. | Semantic-hash auto-skipping removed. Request, adapter, wrapper and workflow changes run verification. Only documentation-only changes produce skipped_documentation_change. Deduplication now requires observed accepted evidence in the owner queue. |
| V002 | The first parser accepted an empty-axiom report even when the same log later reported sorryAx for the same theorem. | The adapter now requires exactly one matching theorem report occupying a complete output line; missing, embedded, multiple, conflicting or forbidden reports fail closed. Verdict fields must also match preflight lint. |
| V003 | A75-minute cap left only3 minutes beyond setup20 plus checker52 for checkout/cache transfer and evidence upload. | Job cap raised to95 minutes; setup/checker limits retained. Documentation explicitly treats hard timeout/unavailable runner as missing evidence, not success. |
| V004 | The initial pre/post hash set covered check.sh and lint.py but omitted oma_audit.lean, used for value-answer targets. | Exact oma_audit.lean SHA256 added to pre/post checks and offline pinned-source test. |

The conflicting-log case was demonstrated directly against the old Python parser. It was not a compiled Lean exploit. The corrected parser rejects conflicting or embedded reports and still accepts the actual axiom log from the independently checked Hilbert H2 proof.

## What passed

The request adapter constrains field names/types, repositories, paths, exact source commit and proof hashes. Git source mode must be a regular nonexecutable file; bytes are extracted from the exact Git object rather than trusted from a mutable source checkout. Canonical paths reject traversal and newline injection.

Checker and formal-conjectures revisions, the catalog pointer, Lean release, Mathlib source, dependency revisions and actual compiler version are checked. The official checker, lint and value-answer audit files are hash checked before and after accepted verification. The workflow does not introduce checker-policy flags.

The Lake wrapper preserves exact arguments, combined binary output and exit status, and captures the generated submission before deletion. The adapter compares this file to the exact proof and required root-qualified guard/audit suffix. Acceptance additionally requires completed invocation evidence and one consistent allowed-axiom report for the theorem identified by preflight lint. Missing or contradictory evidence faults.

The workflow declares only contents read permission and persists no checkout credentials. It contains no secret references or repository/PR/comment/merge mutations. Expected cache and artifact service writes remain part of the workflow.

The fixed concurrency group serializes runs. Current [GitHub concurrency documentation](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/control-workflow-concurrency) supports queue:max with cancel-in-progress:false: one running run and up to100 pending; overflow may be canceled and commit order is not a promised completion order. The [pinned cache action](https://github.com/actions/cache/blob/0057852bfaa89a56745cba8c7296529d2fc39830/restore/action.yml) supplies the outputs used by this workflow, and the [pinned checkout action](https://github.com/actions/checkout/blob/11d5960a326750d5838078e36cf38b85af677262/action.yml) supports its explicit credential and checkout settings.

Caching uses an exact version key without broad fallback. It is saved only after trusted setup and dependency checks, before the submitted proof executes. The README accurately explains that trusted bootstrap/dependencies remain part of the trust boundary and that this is not a hermetic compiler image or a general sandbox for adversarial code.

## Independent offline validation

All **12 test functions passed** against the frozen deployment manifest. The reviewer independently reran them at 2026-11-30T01:05:32.731393+00:00; deployment-file hashes matched before and after. Test code SHA256 is `bc11224cc5363eea10c5f0c9da4ada497a2d1fd342952a3c027c2daa70c9f84f`. The complete independent log is `offline-tests.log`, with invocation details in `offline-test-run.json`.

The tests exercise invalid request fields/pins/paths, altered bytes, symlink Git mode, actual accepted H2 guard binding, forbidden and conflicting axiom logs, incomplete success evidence, missing verdicts, retries after implementation changes, explicit documentation skips, multi-commit rejection, and binary log/exit forwarding. They run no Lean process, download no cache and modify no shared runtime.

## Exact reviewed deployment files

Deployment manifest SHA256: `97ba25f246a36c226591d2430c0bba876f388eea00a4827aab961cbc2df17c9a`.

| File | SHA256 |
|---|---|
| .github/workflows/math-fleet-verify.yml | `4c907dc10c6c7e483b0b95a7ddee02aa364d735c8e47ce41f3bff90956dfec67` |
| research/math-fleet/verifier/verify.py | `dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c` |
| research/math-fleet/verifier/lake-log.py | `5f57b54f98fddf9fa4134c471725fe25e171b8826d1c49c30646940f96d0b8ac` |
| research/math-fleet/verifier/request.json | `aa32538dad6a588e30163c6304098ba5f70b1638ad124f74af9285aa1ad07acc` |
| research/math-fleet/verifier/README.md | `9d2aab73404ced953128dc471d09bd2487e84d38853e169e537104d77fd3aed3` |

The initial request verifies existing Hilbert H2 PR121933 bytes for deployment validation only. It makes no new mathematical-result or upstream-acceptance claim.

## Required live follow-through

Deploy only these five files through the live w10 lease and branch-head compare-and-swap, in a single new commit. Observe the push-triggered run for that exact commit. Actions enablement, network/cache access, hosted disk/memory capacity and successful execution are deployment facts still to be established.

Consume a proof result only when `result.json.status == "accepted"` and the actual artifact matches the expected request, source/proof identities, checker/runtime pins and verification key. Preserve successful checker/proof exits, exact guard binding and the allowed-axiom report. A valid YAML file, queued job, successful commit or green documentation-only run is not proof evidence. A hard-killed runner may produce no artifact; record that as an infrastructure failure.

Return accepted fork-verification evidence to the canonical owner. Source novelty, statement intent, ownership and eventual upstream acceptance remain separate responsibilities.
