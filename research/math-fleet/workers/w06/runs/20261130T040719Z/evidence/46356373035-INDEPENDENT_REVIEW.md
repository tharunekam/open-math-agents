# W06 first hosted run: independent evidence review

**Verdict: the artifact supports nine named helper declarations and eighteen paired source/guard axiom reports. The four-module batch remains `rejected`, and GitHub correctly reports `failure`.**

## Exact evidence binding

- Repository: `tharunekam/open-math-agents`; branch: `research/math-fleet/w06`.
- Run: [46356373035](https://github.com/tharunekam/open-math-agents/actions/runs/46356373035), attempt 1, push event.
- Workflow commit: `bdff32f1a3323f7d281cef6e44baa1f057303564`.
- ZIP SHA-256: `c152d75b0b4ddbb64f0d6ebb66c4a4bf8ad417d0bf182d2bc3fecc9b4b223dc1`.
- Request SHA-256: `a5e9ab64610315208e7bac91f102bab134d177d6183bb78db24c925ae01665cd`.
- Verification key: `42b18467d7afa17b01a2c23da19546a262335825ab06f41f08d25a7ec718f1d0`.

Independently checked all 35 SHA256SUMS entries, the exact 36-file set, ZIP/member equality, path canonicality, uniqueness, and absence of symlink entries. All eight source/guard SHA-256 and Git-blob bindings match the pinned owner-repository request. For every module, the assembled compiler input equals the exact source, exact original-statement guard, and generated audit suffix in the declared order. The verified inputs retain the previously reviewed regular-file and immutable-commit bindings.

## Observed compiler outcomes

| Helper | Compiler exit | Accepted source declarations | Accepted paired axiom reports | Status |
|---|---:|---:|---:|---|
| `uniform-payable-residue` | 0 | 4 | 8 | `kernel_checked` |
| `finite-crt` | 0 | 5 | 10 | `kernel_checked` |
| `potential-schedule` | 1 | 0 | 0 | `rejected` |
| `incidence-second-moment` | 1 | 0 | 0 | `rejected` |

The successful source and guard reports are complete, unique, and matched by exact qualified name. Every accepted report has only `propext`, `Classical.choice`, and `Quot.sound`; neither successful compiler log contains `sorryAx` or an error. The observed invocations are the fixed `lake env lean` command with the recorded 600-second timeout, and neither timed out.

The potential and incidence modules each returned exit code 1 with three compiler diagnostics. Their emitted transitive `sorryAx` reports are retained as failure evidence; neither module receives an accepted axiom file or any partial proof credit. Their repaired versions require separate exact-byte verification. The nine successful declarations count the four uniform-payment theorems and five new CRT theorems; the repeated uniform prefix in the CRT source is not counted twice.

## Runtime and provenance

The before/after environment records are byte-identical. They bind Lean 4.33.1 to compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`, and the public build environment to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All nine package revisions and the manifest hash match. This audit read only the owner-repository artifact; it did not retrieve another repository.

The adapter hash `84d9656a8efb25a34647e77b24eb9132ae7826640c70201dff588b430febb83f` and workflow hash `1a50d92202e7d7307e99109721599cd185a38ea8efdb74d8b9666eac07cf6ac3` match the independently reviewed deployment. The recorded trigger fence contains exactly the ten authorized workflow/adapter files. The request, provenance, result, and observed Actions metadata agree on the workflow commit, run, attempt, and verification identity.

A bounded scan of the exact 36 artifact files found no strong credential-token or private-key patterns. This finding does not claim anything about unexamined files or sources.

## Scope of acceptance

This review accepts the **named helper statements at the recorded source hashes**. It preserves `official_checked = false`, `catalog_acceptance = false`, and the rejected aggregate result. It does not claim completion of the original Erdős 396 or H2 targets, official checker acceptance, or end-to-end novelty. The evidence has the normal trust boundary of the reviewed hosted adapter and pinned public compiler/library artifacts.

The accompanying JSON records every declaration/guard name, exact input binding, compiler-log hash, transitive failure report, environment revision, and all 35 verified manifest entries. No new compiler run, repository mutation, or unrelated/private source access was performed during this audit.
