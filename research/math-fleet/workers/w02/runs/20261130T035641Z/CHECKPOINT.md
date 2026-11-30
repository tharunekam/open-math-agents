# Active Erdős 1013 proof attempt

Exact target: `Erdos1013.erdos_1013.parts.ii.R2.H1`.

The complete candidate combines three existing graph proofs in this repository with a new epsilon argument. The existing proofs establish `k <= h3 k <= h3(k+1)` for positive k. The leaf hypothesis then bounds the ratio between 1 and 1+1/m eventually for every positive m, proving convergence to 1. The companion R2.H2 and unconditional parent remain unresolved.

The exact source has passed independent mathematical review and the unmodified official linter. A dedicated w02 workflow will run the unmodified checker against the exact pushed proof, append the root-qualified target guard, and record real compiler exits and transitive axioms. Kernel acceptance is pending in this checkpoint.

The workflow, driver and intended compiled-source hash have been independently reviewed. Project checkouts are confined to the owner repository; pinned public build dependencies fetch anonymously. The workflow uses a read-only owner token, no configured secrets, and owner Actions artifacts/cache only. It does not write any sibling branch, external repository, or external submission.

The previous publication was independently compared against GitHub file by file. No recognizable unrelated proprietary code or credentials were found in its 14-file delta. Unnecessary internal role labels and historical local paths are replaced in this commit, with the old manifest re-bound. Mathematical source snapshots remain unchanged. This is a bounded audit, not an ownership or credential guarantee for every historical repository byte.

The worker and exact-target lease remain active during verification. Continue the real check, repair any concrete error and re-review changed proof bytes. Do not treat this candidate, lint pass, or Git commit as kernel acceptance.
