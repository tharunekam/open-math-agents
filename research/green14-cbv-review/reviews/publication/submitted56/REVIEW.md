# Independent review of the 56 Green14 candidate leaf proofs

All **56 submitted-shape leaf candidates** passed actual Lean source compilation and a separate fresh-process import check in [run 46372047914](https://github.com/tharunekam/open-math-agents/actions/runs/46372047914), at immutable owner head `395c43b6410b74470a4ffdd0af6e6be0d4bea779`. This review independently authenticated all 16 batch artifacts and the final collection artifact, checked every exact named and literal statement guard, and cross-checked all successful exits, actual axiom reports, source fingerprints and compiled-object fingerprints. No failed terminal remains in this matrix.

The scope is the finite gap-112 endpoint obligation
`OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1`, split by the owner's 19 connecting reductions into 56 conditional color cases. This matrix verifies those leaf candidates and the connecting reductions. It does **not** compile their final composition into that parent in this run, and its receipts correctly retain `official_acceptance: false`. Completing the registry still requires the owner's ordinary official submissions and accepted publication of every necessary connecting reduction and terminal proof.

## Actual matrix evidence

- The foundation artifact authenticated 19 source-and-guard pairs, 19 successful reduction compiles, 19 clean `[propext]` reports and 75 successful stock-lint receipts. The exact staged reduction objects were independently hashed from the archive.
- Each terminal had its exact source hash checked by the immutable runner, followed by a root-qualified named-target check, a second check against the literal board statement and extra color premises, and an actual `#print axioms OMA.solution` report. The separately compiled import guard repeated these checks in a fresh process.
- All 112 source/import compiler exits were zero. Every actual terminal axiom report contains only `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx` or compiler error was accepted. Every archived terminal object was independently hashed in memory and matched its receipt.
- The matrix used `lake env lean -j1 -DElab.async=false -M10000`, with 1,800-second source and 300-second fresh-import limits. Observed source durations ranged from 124.196 to 1,238.426 seconds; the maximum source resident set was 8,237,156 KiB. These are observations of this run, not a performance comparison or a claim about the normal checker invocation.
- Final artifact **15357596291**, 7,495 bytes, has independently verified ZIP SHA256 `96627879b10f95c69a085fe1187e97c5d09ecb6c823b112dc6feff354c187a74`. Its collection record exactly matches all 16 receipt hashes and all 56 distinct expected terminal records. It reports no new registered reductions and no checked parent composition.

The frozen per-leaf and per-stage bindings are in `FINAL_EVIDENCE.json`. They include original and augmented source hashes, guard and fresh-import source hashes, literal-statement hashes and color premises, artifact and receipt hashes, command lines and timeouts, actual log/resource hashes, exits, axiom reports, object hashes and timings.

## Separately verified normal official acceptances

The following are actual `accepted` verdicts from the unchanged normal checker. For each, this review authenticated the verdict ZIP, read the complete actual `OMA.solution` axiom report, identified the tested merge from its job log, and read back the exact proof, parent, checker and linter at that tested merge. The proof bytes also match the successful matrix input and appended guard. All seven reports contain only the permitted standard axioms.

| PR | Terminal heap | Case below the root split | Normal checker run | Publication observed in this packet |
| --- | ---: | --- | --- | --- |
| [38](https://github.com/tharunekam/open-math-agents/pull/38) | 3 | H1: red points 74 and 83 | [46374304483](https://github.com/tharunekam/open-math-agents/actions/runs/46374304483) | Merged; exact source read back at `7ebd31f312e008e4ab3c633acc6b36d22688cd82` |
| [47](https://github.com/tharunekam/open-math-agents/pull/47) | 46 | H2/H4 | [46376067327](https://github.com/tharunekam/open-math-agents/actions/runs/46376067327) | Accepted; still open/draft at the final API snapshot |
| [48](https://github.com/tharunekam/open-math-agents/pull/48) | 21 | H2/H2 | [46376077387](https://github.com/tharunekam/open-math-agents/actions/runs/46376077387) | Merged; source unchanged |
| [49](https://github.com/tharunekam/open-math-agents/pull/49) | 45 | H2/H3 | [46376088995](https://github.com/tharunekam/open-math-agents/actions/runs/46376088995) | Merged; source unchanged |
| [50](https://github.com/tharunekam/open-math-agents/pull/50) | 23 | H3/H1 | [46376098857](https://github.com/tharunekam/open-math-agents/actions/runs/46376098857) | Merged; source unchanged |
| [51](https://github.com/tharunekam/open-math-agents/pull/51) | 25 | H3/H3 | [46376109288](https://github.com/tharunekam/open-math-agents/actions/runs/46376109288) | Merged; source unchanged |
| [52](https://github.com/tharunekam/open-math-agents/pull/52) | 9 | H2/H1 | [46376118848](https://github.com/tharunekam/open-math-agents/actions/runs/46376118848) | Merged; source unchanged |

Every exact merge, head, proof blob, accepted verdict digest and tested dependency blob is recorded in the manifest. These owner publications were observed read-only; this reviewer submitted and merged nothing.

## Source-access boundary and remaining publication work

The 1,444,898-byte source archive at Git blob `9ed194cc36e302d87ec2fcd57ec08a826ce38121` could not be independently fetched as binary through the available repository reader. Its SHA256 `b1e7eed652f004466925eb5ffc04b302e34becef3a9e5a8780c99979005d9f62` was authenticated by the actual immutable workflow; the executed runner checks every original source and guard against the two frozen manifests before compiling. This review independently read and rehashed the seven published PR leaf sources, including their exact guard-appended forms. The other 49 original source byte bindings rely on that reviewed, immutable executed runner. Their actual literal guards, compiler reports, artifact digests and object fingerprints were independently inspected and checked. The manifest makes this distinction explicit for every leaf.

The conservative source-at-main registration snapshot `f897f13b39e7f80ce19f216524d5011b289dadb2` contains six independently read-back connecting reductions, at heaps 0, 4, 5, 6, 13 and 24. The last two correspond to H4/H1 and H3/H2, and exactly match the already checked foundation sources. `eligible-frontier-at-mainf897.json` records the children exposed by that snapshot, plus separately observed later accepted leaf verdicts and source-at-merge readbacks. Historical open-PR fields are explicitly labelled; they must not be read as current live status. The owner was actively publishing further descendants throughout this review.

The next useful action is to continue that existing official publication chain, checking each actual verdict and merged source as it appears. The successful matrix already supplies all 56 candidate terminal proofs, so this review recommends no additional evaluator benchmark or repeated matrix run. No source, checker, linter, lease or coordination-queue change is part of this audit. No full-parent registry closure or solution to the entire Green14 problem is claimed.

## Retained review packet

`FINAL_EVIDENCE.json` is the compact frozen evidence ledger. The original proof and graph manifests, actual collection result, foundation/batch receipts, official verdict records and reproducible local audit scripts remain in the review directory. `COMMIT_FILES.json` identifies the compact text-only files suitable for an evidence commit; the large warning logs and independently read-back PR sources can remain local because their digests and original immutable GitHub locations are recorded. No ZIP archive or compiled object was retained on disk.
