# Independent review: isolated w06 helper verification

**Verdict: approved for execution of the exact frozen w06 implementation and four-helper request below. No blocking finding remains. This is a deployment/input-boundary review, not a Lean result.**

Repository: `tharunekam/open-math-agents`. Deployment branch: `research/math-fleet/w06`. The coordinator reports parent `7fbf319ddb1f736f3714b6f46a7b13578f4f40f3`; the actual push/event/checkout binding remains enforced at run time.

## Exact frozen files

| Path | SHA256 |
|---|---|
| `.github/workflows/math-fleet-w06-helper.yml` | `1a50d92202e7d7307e99109721599cd185a38ea8efdb74d8b9666eac07cf6ac3` |
| `research/math-fleet/workers/w06/helper-verifier/verify.py` | `84d9656a8efb25a34647e77b24eb9132ae7826640c70201dff588b430febb83f` |
| `research/math-fleet/workers/w06/helper-verifier/test_verify.py` | `d3b0e971f35c1cde6336dcc216e14d63dc3d5caec4e630476e3e88fdb4b25634` |
| `research/math-fleet/workers/w06/helper-verifier/runtime-pin-evidence.json` | `02e0420a160f024dd628e494b0e32b1f06ad26bed03041befd4f9ef5a73a311c` |
| `research/math-fleet/workers/w06/helper-verifier/request.json` | `a5e9ab64610315208e7bac91f102bab134d177d6183bb78db24c925ae01665cd` |

The baseline is the independently reviewed owner-repository verifier at `23d1ce8a6dbfe829ad749cb226b05e92c54b0160`, whose workflow/adapter/test bytes were also confirmed unchanged at `a868b1b36b8a454cede7e0b803dce14e944a251a`.

The entire adapter difference consists of the w06 branch, worker-scoped request prefix, and workflow path constants. The workflow changes only its display names, trigger branch, and corresponding paths. Compiler invocation, permission settings, cache behavior, dependency pins, evidence finalization, axiom rules, and the shared `math-fleet-verify` concurrency group remain byte-preserved. The test change is solely the repository-root depth required by the longer worker path.

## Findings corrected before approval

The initial copy retained `MODULE.resolve().parents[3]`, which no longer selected the repository root under `workers/w06/helper-verifier`. It is now `parents[5]`. The required sibling runtime-pin evidence file was initially missing; the exact baseline file was installed, with Git blob `f5b2cec2f3a04393ff785e43eaa08f724849ee2a` and SHA256 shown above.

After these fixes, this reviewer independently ran all **28 contract-test methods**, with **28 passes, zero failures, exit 0**, under isolated Python. The suite includes event/branch fencing, request schema rejection, real temporary Git-tree/symlink tests, exact source assembly, altered-evidence rejection, and axiom-report completeness. It invokes no Lean compiler or network subprocess. The complete independent log is `W06_RUNNER_INDEPENDENT_TESTS.log`.

## Exact mathematical inputs

| Helper | Immutable source/guard commit | New declarations | Required source/guard reports | Assembled SHA256 |
|---|---|---:|---:|---|
| `uniform-payable-residue` | `b8df61e89d697685a3bcd8e0ffdc637039433280` | 4 | 8 | `14be7b36224e5ea25632a6be96ceb3fb03b5cd86f7afb1cd041738dd8641db53` |
| `finite-crt` | `977acec1dcbb84b1b9bd4efa2582611349e83232` | 5 | 10 | `ffc07ad5fb6e7c8eedda716f15eaab243593b40438efb138aff2e76c1641e06c` |
| `potential-schedule` | `977acec1dcbb84b1b9bd4efa2582611349e83232` | 6 | 12 | `cf1481e90401996a29dfac9e19cb61a6ab569636b4e1bcc035937a8214f1f644` |
| `incidence-second-moment` | `977acec1dcbb84b1b9bd4efa2582611349e83232` | 4 | 8 | `694923adf40a49d647462261a1453ab3b708abe8540aa39ca84ee6b98c25afcc` |

All eight input files were independently fetched from these exact commits and compared with their published local counterparts. Git tree reads confirmed regular nonexecutable mode `100644`; content bytes, Git blob identities and SHA256 hashes match the request. All four exact source/guard assemblies passed the adapter's pure input-policy and root-reference checks. The request binds **19 source declarations, 19 named original-type guards, and 38 required actual axiom reports**. Its verification key is `42b18467d7afa17b01a2c23da19546a262335825ab06f41f08d25a7ec718f1d0`.

The uniform, finite CRT, and potential helper statements have separately bound independent source/mathematical reviews. The incidence source and original guards were independently reviewed by a separate reviewer; this review also confirms that its verifier guard only removes the original audit-print commands. Source review is not substituted for the actual compiler checks still to run.

## Preserved execution and isolation boundary

Only the owner repository can supply mathematical source/guards. Requests cannot supply shell commands, URLs, environment variables, flags or hooks. Commit/path/blob/hash and regular-file checks remain mandatory. The adapter invokes real `lake env lean` with fixed arguments, preserves full diagnostics and actual exits, and applies bounded process-group timeouts. Finalization requires the exact request, provenance, compiled bytes, unchanged runtime identities, and complete permitted-axiom reports for every source and guard.

The workflow has `contents: read`, disables persisted credentials for both checkouts, references no repository secrets, restores only the exact trusted pre-proof cache, and never saves a cache. It shares the existing serial verification lane. No w10 request or workflow is changed, and no official catalog checker or acceptance operation is added.

The current owned-repository scope was independently read on `research/math-fleet-control` at commit `c30ce9ec477b84eedc262b58be48d0cc4097c724`: `CURRENT_USER_SCOPE.md` blob `36eb6f4b2fd37c4338bcb342da639b9cbe18ba67` allows pinned public compiler/library build inputs while restricting all project operations to this repository; `CONTINUATION_20261130.md` blob `f608e4dbf1ef2cb9c733cc10e890d55f5aa2531d` records the isolated w03 verification precedent. Live ownership remains the coordinator's responsibility.

## Limits and next evidence

This approves the exact reviewed execution request under the existing worker coordination. The lexical source filter remains a reviewed-input check, not a hostile-code sandbox; the trusted runner, public compiler/dependencies and existing cache remain explicit execution assumptions.

After the real run, inspect its exact source/guard bytes, compiler exit, runtime identities and all 38 actual axiom reports before claiming any helper checked. Contract tests and a successful request commit cannot supply that verdict. The separate large-cut candidate is outside this request. No full target theorem, catalog closure, novelty or acceptance is asserted.

This reviewer performed no GitHub mutation, lease action, workflow dispatch/rerun or Lean invocation. The published review contains no local absolute scratch paths or private account/task identifiers.
