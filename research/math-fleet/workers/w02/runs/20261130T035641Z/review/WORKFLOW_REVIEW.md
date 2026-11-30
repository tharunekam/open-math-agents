# Independent w02 verification workflow review

Source review passed for the reviewed workflow and driver. I independently ran the original official lint on the exact candidate. It exited 0 with an empty error list and identified the expected step, target, theorem and R2 import. This review has no observed hosted kernel run or compiled axiom report.

| Bound input | SHA-256 |
|---|---|
| Workflow | `2afbec42a4bc59b446affd2050a0c0806cd0e7d02d4302d194b57b938ed2f727` |
| Target-specific driver | `08df8e2d01cdb37262c486a4efece60a46d8a216f029c8ab9a1d3a7db49e3c45` |
| Candidate | `c0262de13ca69107971524225a685e22ae26ee4e72c307e6767b8fb458acb5a3` |
| Expected guarded compilation input | `005400e73a191854eed2aa1ec1fa68d27310bd2c40b8291b3ba0100539686499` |

## Repository boundaries

Only pushes on the owner's w02 branch that change the canonical proof, this driver or the workflow trigger the job. Its repository condition and driver checks bind the owner, branch and event. The three project checkouts read the pushed proof and driver, the frozen verifier, and the official checker from the owner repository. Each checkout disables credential persistence. The job requests only contents-read access and references no configured repository or organization secret.

The public formal-conjectures input is fetched into a separate directory over anonymous HTTPS at the exact commit. That command clears token and askpass variables, excludes inherited and system Git configuration, disables interactive prompting, and resets credential helpers and extra headers. Public Lean, Mathlib, locked packages, actions and caches remain build dependencies. The workflow contacts public build services during setup. Formal-conjectures and its package revisions, the Lean toolchain and the actual compiler version are checked. The bootstrap script is hash-checked. The runtime trust boundary includes the hosted runner, compiler distribution and cached build products.

The workflow contains no branch pushes, external submissions, or operations on w10. Writes are confined to the ephemeral runner, an Actions cache saved before the proof executes, and the owner's Actions evidence artifact.

## Evidence and outcomes

I compared the local frozen verifier and Lake logger to the owner repository at commit `e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8`, and official check.sh, lint.py, oma_audit.lean and the reduction to owner commit `e191f84ed55c2358d609a1160837cbc1397e06bd`. All six matches were byte-for-byte. The accompanying JSON lists all blob IDs and digests.

The workflow stages a regular Git blob from the qualified proof path at the pushed commit, verifies its SHA-256 and Git blob ID, checks the R2 parent reduction blob and executes the pinned checker. A changed proof will have a new recorded hash. The logger observes the actual build and proof invocations, copies the guarded bytes passed to Lean, records real process exits and retains full logs. The finalizer accepts only after the checker reports acceptance with exit 0, the actual guard/source bytes match, required invocations succeed, and the full proof log supplies exactly one complete allowed-axiom report. Rejections and faults fail the gate. Finalization, uploads and diagnostics are scheduled even after a normal failure. A cancellation or runner failure can still interrupt evidence upload.

For the reviewed proof the expected guard is `example : _root_.OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H1 := _root_.OMA.solution`. Its complete compiled-input hash above was computed locally from the official lint result and exact source. Kernel acceptance requires an actual successful run on the same bytes.
