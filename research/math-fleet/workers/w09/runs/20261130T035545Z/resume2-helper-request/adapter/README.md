# Kernel helper verification

This is a separate, bounded compilation route for reviewed research helpers in
`tharunekam/open-math-agents`. It never invokes or changes the official catalog
checker, checks out another proof project, claims a target, publishes a proof,
comments on a PR, or merges anything. `kernel_checked` applies only to the named
source declarations and their independently reviewed statement guards.

The initial request checks two A086811 modules from immutable source bundle
`cbbaa0db7f2dbe0348617f1d7e875815fdf554ff`: the unchanged six-declaration w07
`ParityPairing.lean` and the eight-declaration `TruncatedCyclotomicPair.lean`.
Each module has a separate, explicitly typed guard file. Neither helper is a
proof of the full A086811 integrality/nonnegativity conjunction.

## Owner operation

1. Read the live CONTROL and acquire the existing w10 worker lease with the
   normal planner/CAS/readback procedure. Respect a live owner. A helper run
   neither grants exact-target ownership nor renews a lease.
2. Independently review the exact source and the explicit expected types in a
   separate guard file. Every named guard must use a root-qualified reference
   to its source declaration. Both files must be regular, nonexecutable Git
   files under `research/math-fleet/workers/w01/` through `w10/` in the owner
   repository. Commit them before constructing the request. Their revisions
   may differ. Commit a mathematical review separately when needed.
3. Deduplicate by source bytes, guard bytes, declarations and runtime pins.
   Reuse existing evidence. Observe an in-progress run. A recorded runner fault
   or reviewed verifier correction can justify a retry; a compiler rejection
   needs diagnosis and usually changed source. Labels alone create no new work.
4. Fill `request.json` with the exact immutable identities, using the schema
   already exercised by the initial two-helper request. Push exactly one
   nonmerge commit to `research/math-fleet/w10`. That commit may change only
   `.github/workflows/math-fleet-helper.yml` and
   `research/math-fleet/helper-verifier/**`. Never include a source/guard commit
   and the request commit in one push.
5. Observe the actual workflow commit, run ID, attempt and outcome. Download its
   artifact; verify `SHA256SUMS`, input identities, assembled bytes, compiler
   exit codes, actual axiom reports and runtime evidence. Then record the exact
   result in the owner checkpoint. Do not infer a Lean verdict from static tests
   or a successful request commit.

The helper and official verifier share concurrency group `math-fleet-verify`:
one running verification lane, `queue: max`, no cancellation of an active run.
Keep the pending queue small. There is no scheduler, dispatcher or second owner.
Documentation-only changes explicitly produce `skipped_documentation_change`
and no helper verdict. This workflow does not change any external claim, PR,
publication-intent or catalog-acceptance record.

## Request and input boundary

The root object has exactly `schema_version`, `request_id`, `purpose`,
`source_repository`, and `helpers`. `purpose` must be `kernel_helper` and the
repository must be exactly `tharunekam/open-math-agents`. Each helper contains:

```json
{
  "id": "short-ascii-identifier",
  "source": {"commit": "40-lowercase-hex", "path": "research/math-fleet/workers/w07/Source.lean", "git_blob": "40-lowercase-hex", "sha256": "64-lowercase-hex"},
  "guard": {"commit": "40-lowercase-hex", "path": "research/math-fleet/workers/w10/Guard.lean", "git_blob": "40-lowercase-hex", "sha256": "64-lowercase-hex"},
  "declarations": [{"name": "Source.namespace.theorem", "guard_name": "Review.namespace.statement_guard"}]
}
```

The placeholder hashes above explain field types; the committed `request.json`
contains real values. Mutable refs, Unicode paths, absolute paths, `.`/`..`,
duplicate JSON keys, unknown fields, commands, flags, environment variables and
hooks are refused. Limits are 1–4 helpers, 32 declarations per helper and 64
per batch, 256 KiB per source, 64 KiB per guard, and 1 MiB for all input bytes.

The adapter uses fixed Git argv and a fixed owner-repository URL. It fetches
immutable commit/tree metadata into a bare partial repository and materializes
only the requested blobs. Every tree mode/path, Git blob ID, SHA256 and UTF-8
encoding is checked before compilation. Source modules may import `Mathlib` or
its submodules; guard fragments must not import modules.

Guards are reviewed input, not automatically inferred type specifications.
The adapter requires a root-qualified reference to each requested source name,
then appends `#print axioms _root_.<name>` for both the source and named guard
declarations. It requires exactly one complete report for every expected name,
with no duplicate or extra reports. Allowed transitive axioms are only
`propext`, `Classical.choice`, and `Quot.sound`. The conservative input scan also
refuses obvious shortcuts and executable commands, including `sorry`, `axiom`,
`native_decide`, `unsafe`, `run_tac`, `run_cmd`, custom elaborators/macros,
initializers and `#` commands. Comments are ignored for this scan.

This lexical scan is not a general hostile-code sandbox. The intended inputs
are exact, independently reviewed Lean helpers and guards. The compiler,
dependency source, trusted pre-proof cache and reviewed adapter form the
execution boundary. Do not admit arbitrary unreviewed Lean code by treating
the token scan as a security proof.

## Fixed runtime and cache

| Component | Pin |
| --- | --- |
| formal-conjectures dependency host | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean toolchain | `leanprover/lean4:v4.33.1` |
| Actual Lean compiler commit | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |

The compiler commit is recorded in the existing independently checked
[boundary-carry verification](https://github.com/tharunekam/open-math-agents/blob/c5d8bcb83f815fd6bb5e8e19ae830681c58f075d/research/math-fleet/workers/w10/reviews/20261130T0226/w06-boundary-carry/VERIFICATION.json)
and is also enforced by the repository's existing
[pinned runtime bootstrap](https://github.com/tharunekam/open-math-agents/blob/e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8/research/hourly-lean/runtime/bootstrap_lean.sh).
`runtime-pin-evidence.json` preserves the source identity for that recorded pin.
The adapter records actual `elan`, `lean`, and `lake` versions, compares the
compiler version and full commit, checks every dependency checkout against
the pinned manifest, and rejects tracked changes before and after compilation.

The workflow uses hosted Ubuntu 24.04 with `contents: read` only,
`persist-credentials: false`, no secret references and no self-hosted commands.
Checkout/cache/upload action commits are copied from the existing reviewed
`math-fleet-verify.yml` at `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`.
It restores the exact existing trusted pre-proof cache key with no broad
fallbacks. Its checker-pin suffix identifies that existing cache; the checker
repository is not fetched. **This workflow never saves a cache.** On a cache
miss it uses the existing pinned-and-hashed Elan installer script and pinned
Mathlib cache process, then verifies actual identities. The script downloads
the currently published Elan bootstrap binary; this is not a hermetic OS image.

Each helper gets a fixed ten-minute compilation budget and one Lean thread.
The compiler runs as a process group; timeout sends TERM and then KILL if
needed. Full combined compiler output and actual return status are preserved.
The workflow has an 80-minute job limit for preparation, at most four helper
invocations, and evidence upload.

## Evidence and status

`math-fleet-helper-evidence-<workflow-commit>-<attempt>` includes the request,
source and separate guard bytes, exact assembled Lean file, generated audit
suffix, input/provenance hashes, full compiler logs, invocation argv/cwd/exit,
before/after runtime identities, every actual axiom report, per-helper results,
aggregate `result.json` and `SHA256SUMS`. Missing or inconsistent evidence
cannot produce `kernel_checked`.

| Status | Meaning |
| --- | --- |
| `kernel_checked` | All named source and guard declarations compiled with complete allowed-axiom reports and matching inputs/runtime. |
| `rejected` | Source policy violation, compiler exit 1, or forbidden transitive axiom. The log diagnoses the exact failure. |
| `fault` | Setup, pin/hash/guard binding, incomplete or duplicate evidence, timeout, signal exit, or adapter failure. No positive verdict. |
| `skipped_documentation_change` | No helper compiled. |

All results retain `official_checked: false`, `catalog_acceptance: false`, and
`new_mathematical_result_claimed: false`. A helper kernel check does not settle
the parent theorem or establish novelty. A source change needs a fresh request
and fresh review of affected proof/guard bytes.

Run adapter tests with:

```bash
python -m unittest discover -s research/math-fleet/helper-verifier -p test_verify.py -v
```

These are contract and evidence-parser tests, including real local Git-tree
fixtures. They do not run Lean or constitute a helper proof verdict.
