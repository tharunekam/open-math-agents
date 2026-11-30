# Color-cover formalization: candidate checkpoint

This run continues the existing w02 Erdős 1013 research with a standalone graph helper. It makes no new exact catalog claim and holds a worker-only lease.

## Candidate

The original graph G has vertex type V; I assigns an original neighborhood to each clone index J. The extension has vertices V ⊕ Option J, with a distinct apex. Eight theorems establish the arbitrary-palette coloring and covering equivalences, their finite-color specializations, the k+1 coloring bound and chromatic-number criterion for k>0, and preservation plus necessity of triangle-freeness.

The source contains complete proposed proofs. Independently written guards repeat all eight full expected statements, with root-qualified theorem references. Actual compilation and source review are pending at this checkpoint.

Source SHA256: 27da6da6dfc5ea8ae5967832626b73498fabf722253f791fdbccf4df1705063a
Guard SHA256: 995ad48b0e4e6376398c2711b21cfd91f5f92eaff87ecf125a541e104c656be2

## Mathematical scope

The arbitrary-palette equivalences preserve empty palettes, empty original and clone types, and infinite index types. Neither finiteness nor independence is assumed for coloring equivalence. The upper coloring bound retains k>0. Triangle-freeness is equivalent to a triangle-free base and independent clone neighborhoods.

This formalizes the extension criterion developed in [the preceding color-cover notes](https://github.com/tharunekam/open-math-agents/blob/48a32912d1c9855cf1d666746cbb87e939eee8be/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/COLOR_COVER.md). It does not prove the minimum-cover recurrence, the uniform bound R2.H2, or the parent Erdős problem. No novelty claim is made.

## Verification plan

Use the already reviewed helper-verifier policy at owner commit 07f9d72997d451b8e1d0f7c9b3d721968a642eca. Copy its routing to the w02 research branch and share the existing math-fleet-w02-verify concurrency group. Preserve compiler and dependency pins, permissions, cache policy, source policy, and complete axiom audits. Each of the eight named source theorems and eight named guards must produce an actual allowed-axiom report.

Local execution is unavailable after the repository checkout exhausted workspace disk capacity. The environment rejected the attempted cleanup command. Source work and coordination continue through exact GitHub file reads and writes; compiler evidence must come from the bounded hosted run.

## Ownership and continuation

Worker w02, generation 7; acquisition commit 90e6572da74f8fe0cd827f785c4a753494a28e3e. Run label w02-color-cover-20261130T051825Z. The authoritative CONTROL registry determines live ownership; this note does not acquire a target or authorize work under another worker.

The ten existing hourly timers were observed enabled during this run. No timer, model setting, other worker, or w10 request was changed.
