# Green14 complementary CBV diagnostic: final recommendation

**Keep the existing optimized kernel evaluator as the performance preference.**
The three-site CBV setup variant is a valid alternative diagnostic, but the
measurements do not establish a speed or useful memory improvement. Preserve
the successful source and the rejected experiments as evidence. A fourth run
that merely enlarges another evaluator budget is not warranted by these results.

## What actually passed

[Run 46363030362](https://github.com/tharunekam/open-math-agents/actions/runs/46363030362),
job `141662283513`, checked the exact `prefix-three` source at commit
`b654605ad38f06a208a0e4e3b0e407e07d52e025`.

- Source: `Green14CbvPrefixThree.lean`, 396,779 bytes.
- SHA-256: `cbfad987eba9e50f4cd7c2e22aa969f193f3fb9cb7fa4fd3ee02d72b92bf938a`.
- Compiler exit: **0**.
- All four complete, distinct axiom reports contain only `propext`,
  `Classical.choice`, and `Quot.sound`.
- Measured elapsed time: **33.54 seconds**; maximum RSS: **9,949,528 KiB**.

The reports cover the conditional endpoint, the exact private subtree-82 proof,
the root-qualified conditional target guard, and the exact subtree guard.
The final review independently rechecked the artifact's source bytes and
recomputed the axiom audit from the complete compiler log.

This variant changes only the proof evaluator at `base_hit` and the two finite
`forceClosed` guards for states 91 and 300. It leaves both the `blankMask` finite
guard and the actual subtree-82 certificate on the original `decide +kernel`.

The mathematical scope remains narrow: it proves `Closed cutState82`, and it
checks the registered endpoint **conditional on `CutEvidence` with 215 required
proof fields**. It does not construct that evidence object or discharge the
remaining obligations. The complete registered target
`OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1` is not established by this result.
This is not an official-checker verdict or a recommendation to mark PR 3 ready.

## Performance comparison

The immutable optimized baseline is
[run 46358126333](https://github.com/tharunekam/open-math-agents/actions/runs/46358126333),
job `141646898537`, at commit
`a6c662a4ab4827faf6bb90d9157ebcaf84792472`. Its exact
`Green15TimedSubtree.lean` source has SHA-256
`229b66c3166b56e5b767acf7245fe1a695badfc949843c4f01652243bf029402`.
That optimized kernel probe exited zero and printed clean conditional and
finite-subtree axiom reports.

| Completed probe | Elapsed | Maximum RSS |
| --- | ---: | ---: |
| Original optimized kernel baseline | 25.44 s | 9,957,644 KiB |
| Three setup sites using CBV, kernel cut retained | 33.54 s | 9,949,528 KiB |

The new sample took 8.10 seconds longer and used 8,116 KiB less peak RSS
(about 7.93 MiB, or 0.0815%). These are single-run measurements, and the new
diagnostic includes two additional guard theorems and axiom reports. The data
does not establish a repeatable performance change. It provides no reason to
replace the baseline as the preferred evaluator configuration.

## Negative results are retained as failures

[Run 46361398450](https://github.com/tharunekam/open-math-agents/actions/runs/46361398450)
tested direct CBV on the real cut, after the import-build infrastructure fix.

| Variant | Actual failure | Exit | Elapsed | Maximum RSS |
| --- | --- | ---: | ---: | ---: |
| Cut-only CBV | Cut 82 exceeded CBV's step budget | 1 | 18.08 s | 7,798,484 KiB |
| All five evaluator sites using CBV | The `blankMask` check exceeded recursion depth; cut 82 exceeded CBV's step budget | 1 | 22.17 s | 7,799,440 KiB |

The cut-only file retained clean conditional reports, but its finite subtree and
subtree guard contained `sorryAx`. The all-five file's conditional reports also
contained `sorryAx`. Neither file passed. Their lower observed RSS is not a
completed-proof memory benchmark.

Run 46363030362 also tested `prefix-four-depth`: CBV at four setup sites, with
the explicitly permitted scoped `maxRecDepth 30000` only around the `blankMask`
check, while retaining the kernel cut. It exited **1** after **45.74 seconds**,
with maximum RSS **9,959,720 KiB**. The `blankMask`/`force112` proof hit the default
**200,000-heartbeat** budget. The subsequent unknown `force112` error followed
the failed declaration; it is not evidence that the identifier needs renaming.
The endpoint and its guard contained `sorryAx`, even though the independent
kernel subtree and its guard were clean. The whole variant was correctly
rejected.

## Execution failure was isolated and repaired

[Run 46360447769](https://github.com/tharunekam/open-math-agents/actions/runs/46360447769)
never reached either proof probe. The import build aborted with signal 6 and
`failed to create thread`, after 68.38 seconds at 994,776 KiB RSS.

The diagnostic had added a 14 GiB virtual-address-space limit. That is distinct
from resident memory. The pinned
[Lean thread implementation](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/runtime/thread.cpp)
sets an explicit thread-stack size and throws the observed message when
`pthread_create` fails. The limit was therefore an execution hazard, with the
low observed RSS consistent with reservation/startup failure.

Commit `83f5284ff67c0e4498fea566aced76d58cc029e2` removed only those newly added
address-space caps. The unchanged pinned import build then passed in both
subsequent runs. The fix preserved the 900-second import timeout, 300-second
per-probe timeout with a 10-second kill grace, and
`lean -j1 -DElab.async=false -M10000`. It changed no proof source, statement,
checker option, source pin, guard, or axiom policy.

## Handoff

Keep the original optimized kernel approach as the current performance
preference and retain the verified three-site variant for reference. Return
these exact results to the active Green14 proof effort; this complementary
experiment does not justify taking over its branch or asserting completion of
the 215-cut construction.

The original checker and linter remain unchanged. `cbv.maxSteps` was never
increased, and no axiom, `sorry`, native-computation escape, weakened statement,
or missing axiom report was accepted. The JSON companion records the run IDs,
source and evidence hashes, runtime pins, and the recomputed final audits.
