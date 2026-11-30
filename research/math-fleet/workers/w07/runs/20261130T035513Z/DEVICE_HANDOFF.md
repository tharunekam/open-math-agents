# Device reproduction of the verified all-index integrality bundle

## Current outcome

Hosted native verification has succeeded for all 28 modules and 198 named
declarations. No physical-device execution has been observed. The available
existing-task metadata has inherited environment selection with unavailable
environment details; it does not establish a connected device executor.

The request remains ready for a documented connected executor with an existing
pinned runtime. No device connection or runtime installation is claimed here.

## Exact inputs

- Project repository: `tharunekam/open-math-agents` only.
- Source commit: `154cc07acfd97da6c42f3e215ccd9e7ce88f49b7`.
- Bundle directory: `research/math-fleet/workers/w07/verification`.
- Manifest SHA256:
  `861098bcd0aae5490fafa42b93953b57bebb37c2cd7205c2ff280773c38b7635`.
- Runner SHA256:
  `19f913197b34dd3396fbb679f20dd421d32e9afcd51ab07bdafcbd4ea9ff9ae5`.
- Existing native Lean: version 4.33.1, commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Existing Mathlib: commit
  `0df444a360eaa60ab8c11dca51a86af692955474`, with the pinned prebuilt public
  dependency graph and the existing shared `runtime.lock`.
- Successful hosted reference:
  [run 46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687).

Use a dedicated checkout or worktree of that exact commit after verifying its
origin is the selected repository. Preserve unrelated worktrees and all worker
ownership. Do not use an old complete-target checker that imports another
project; this research bundle has its own reviewed direct verifier.

## Commands with an already prepared runtime

From the exact bundle directory, first validate the source identities:

```bash
python3 verify_lean.py --validate-only
```

Then substitute the documented absolute paths of the existing runtime:

```bash
python3 verify_lean.py \
  --check-environment \
  --project /absolute/runtime/project \
  --runtime /absolute/runtime \
  --lean /absolute/native-toolchain/bin/lean
```

Only after that environment check passes, execute the native proof audit:

```bash
python3 verify_lean.py \
  --project /absolute/runtime/project \
  --runtime /absolute/runtime \
  --lean /absolute/native-toolchain/bin/lean \
  --output /absolute/new-w07-integrality-evidence
```

These paths are placeholders, not claims about directories on the user's
device. The output directory must be new and outside both the runtime and the
bundle. The verifier uses the existing shared nonblocking runtime lock, invokes
native Lean directly, and makes no downloads, package installs, Lake calls,
Git changes or uploads. It verifies the compiler and public import graph before
compilation; an environment mismatch is a blocked check, not a proof failure.

## Required device receipt

A device success requires an observed executor run, `kernel_checked_helpers`,
29 zero exit codes, all 28 exact source hashes, and 198 complete axiom reports
using only `propext`, `Classical.choice`, and `Quot.sound`. Preserve the generated
redacted verification JSON and scoped compiler/audit logs. Report device and
hosted evidence separately.

If no documented device executor or permitted pinned runtime is available,
record that boundary and retain this handoff. Do not infer device execution
from inherited scheduler metadata, an accepted task update, a historical path,
or an inline execution response. The successful hosted proof remains valid.

Only the selected repository's proof inputs and generated redacted evidence
belong in this workflow. Private task/account metadata, credentials, raw
environments, unrelated source files and runtime caches are not deliverables.
The theorem establishes integrality; general nonnegativity and official
complete-catalogue acceptance remain separate.
