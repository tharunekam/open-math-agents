# Independent review: owned-repository helper verifier

**Verdict: pass for exact, independently reviewed helper inputs. This is a verifier source review, not a Lean result.**

Reviewed commit: `23d1ce8a6dbfe829ad749cb226b05e92c54b0160` in `tharunekam/open-math-agents`. The complete workflow, adapter, and contract tests were read. Their exact Git blob identities and SHA256 hashes were recomputed locally.

| Path | Git blob | SHA256 |
|---|---|---|
| `research/math-fleet/helper-verifier/verify.py` | `d53a17bf75a46212c8b9df658bfbea31e96bc28f` | `e56a51a15f49fe7b4b234144450a0b0733100d151a8c20820f0b756f2af2afcf` |
| `research/math-fleet/helper-verifier/test_verify.py` | `f247d9fd9ccc6ecf05a005f74cd517e6b69cc3de` | `f77823957c22b7d8c1f57eec22d1c5969c78e18ab57c89c55c632eb2af4b640f` |
| `.github/workflows/math-fleet-helper.yml` | `4bc9b37dcad76f7f7b7222e01c9d847cc67b28a2` | `1119fcb0d5ad50b13c6bba44db934475b13ef75126750b830930223e2584072f` |

## Execution boundary

The request schema admits only a fixed purpose, the exact owner repository, immutable commits, canonical worker Lean paths, hashes, bounded helper identifiers, and declaration/guard name pairs. It cannot supply shell commands, URLs, environment variables, flags, hooks, or mutable refs. Git source acquisition uses a fixed owner-repository URL and fixed argument vectors. Input materialization checks regular nonexecutable mode `100644`, exact tree path, commit, Git blob identity, SHA256, UTF-8 encoding, and size limits. Symlink inputs are rejected.

The workflow is bound to a one-commit nonmerge push on `research/math-fleet/w10`; environment, event, and checkout identities must agree. Its token permission is `contents: read`, both checkouts disable credential persistence, and there are no secret-context inputs or repository-write calls. It uses a hosted runner and shares the existing `math-fleet-verify` concurrency lane.

The proof-source allowlist is distinct from the fixed public compiler/dependency bootstrap. The dependency host and Mathlib commits are constants; actual Lean version `4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and dependency manifest revisions are verified. The prior owner-repository runtime record was independently fetched at commit `c5d8bcb83f815fd6bb5e8e19ae830681c58f075d`, path `research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry/VERIFICATION.json`, blob `dd115311908ae53834ed07d260dceafd0e47ca2b`; its recorded pins agree.

## Proof and evidence boundary

The adapter invokes `lake env lean` with a fixed argument vector and pinned dependency working directory. It preserves combined compiler output and actual exit status, distinguishes rejection from timeout/signal faults, and bounds each invocation at ten minutes with process-group termination.

Each source has a separate explicitly typed guard input. Root-qualified source references are required. The adapter generates `#print axioms` commands for both every source declaration and every named guard. A passing result requires exactly one complete actual report for each expected name, no duplicate or extra reports, and only the allowed transitive axioms `propext`, `Classical.choice`, and `Quot.sound`.

Finalization checks the exact validated request bytes, ordered source provenance, assembled input bytes, audit suffix, compiler invocation, implementation hashes, and before/after runtime identities. Missing or inconsistent evidence cannot become `kernel_checked`. All outcomes keep `official_checked`, `catalog_acceptance`, and `new_mathematical_result_claimed` false.

## Concrete route for the new helpers

1. Publish reviewed source and separate guard as regular files under the owning worker directory, with no `#` commands and only the initial Mathlib import. Preserve the original reviewed artifacts and record any assembly transformation.
2. Prepare a request with exact source/guard commits, blobs, SHA256 hashes, and declaration/guard pairs. Hand it to the current w10 owner through the coordinated owner-repository handoff.
3. The w10 owner may update the existing request using the documented single-commit route. Observe that run instead of duplicating or cancelling it.
4. Accept a helper result only after checking the artifact's input identities, assembled bytes, runtime evidence, compiler exit, and every actual source/guard axiom report.

The uniform-residue input is already concrete at commit `b8df61e89d697685a3bcd8e0ffdc637039433280`, under `research/math-fleet/workers/w06/runs/20261130T040719Z/uniform-payable-residue/verifier-input/`. The source SHA256 is `ffe0e60bbe0d773432fdbeda8eeac827fbb9932ec149eca68c33f400c9e2614f`; guard SHA256 is `a635b85ef1f7c3ea0d88e0d3466432ca12e17a60e6dd193699e9b43dca8392bc`. Exact remote-byte comparison and the pure adapter assembly check passed; the companion intake review binds the expected eight axiom reports.

## Limits of approval

The lexical source filter is not a hostile-code sandbox, and the presence of a root-qualified reference is not an automatic proof that a guard states the intended mathematics. Independent source and explicit-type review remains necessary. This approval applies to such reviewed inputs.

The existing pre-proof cache is trusted and restored under an exact key; this workflow never saves it. The Elan installer script is pinned and hash checked, but its bootstrap binary is obtained from the currently published distribution, so setup is not a hermetic OS image. Those runtime trust assumptions are stated by the implementation.

This reviewer made only read-only owner-repository fetches and local review operations. No hosted run was triggered or rerun, no lease or request was changed, and no local Lean invocation occurred. The recorded adapter test suite was read without repeating it; the only executed adapter function was pure input-policy/assembly validation for the exact new uniform-residue inputs.
