# Independently verified Hilbert finite-kernel step

The unchanged existing PR #121933 proof passed the unmodified official checker at 2026-11-30T00:46:39Z. The exact catalog target is Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H2. Independent source review passed on the same SHA256. This is one complete catalog step, not the entire Hilbert fifth problem and not a new submission. Upstream merge remains pending at the recorded observation.

Proof SHA256: 92402afbb3df0f1a50a28b4c7b4722c73e0e85e556d92efd7c54a6eb4c9b3c0e. Existing PR head: c79370c2407cec440352227131f0b5e03d25d96f. Allowed axioms observed: propext, Classical.choice, Quot.sound. No sorryAx.

VERIFICATION.json binds all exact inputs, toolchain/checker pins, original-statement guard, actual exit code, logs, independent review, and upstream observation. The archive contains every review file except the five large unchanged policy data files. Those data files are identified by exact Git blobs and SHA256 in source-manifest.json/VERIFICATION.json and can be restored from official policy commit e191f84ed55c2358d609a1160837cbc1397e06bd. No checker modifications, dependency downloads, source repairs, or new PRs were needed.

The runtime inventory records 43 added source/build artifacts, no changed existing paths, and no removals. The full official checker held the common exclusive runtime lock. Reproduce in a correctly pinned runtime; adapt only the absolute workspace paths in the orchestration wrapper, never proof or policy bytes. A future policy/statement/source change requires fresh compatibility review.
