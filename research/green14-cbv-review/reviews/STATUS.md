# Verified proof progress and Green14 diagnostic outcome

## Accepted finite proofs on main

The following existing finite obligations have passed the unchanged official checker and are merged in `tharunekam/open-math-agents`. Independent review recomputed all 1,401 numerical witness cases and checked the original domains and arithmetic semantics.

| Exact target | Verified range | Main commit | Official PR check |
| --- | --- | --- | --- |
| `oeis-a343384.R1.H1` | `0 ≤ n ≤ 1000` | [`bd52a2f`](https://github.com/tharunekam/open-math-agents/commit/bd52a2fbaba43da1b990159816cfa1637ca36f15) | [46357675714](https://github.com/tharunekam/open-math-agents/actions/runs/46357675714) |
| `oeis-a350012.R1.H1` | `1 ≤ n ≤ 200` | [`580addd`](https://github.com/tharunekam/open-math-agents/commit/580adddf5fb8cea937b85b3b4bbec1b20b29b218) | [46361120807](https://github.com/tharunekam/open-math-agents/actions/runs/46361120807) |
| `oeis-a338686.R1.H1` | `1 ≤ n ≤ 200` | [`04ed0fa`](https://github.com/tharunekam/open-math-agents/commit/04ed0fa875d29820eba49c1a95f8ff835764b2af) | [46363522763](https://github.com/tharunekam/open-math-agents/actions/runs/46363522763) |

- A343384 supplies positive `a,b,c,d` with `a^3 / 3 + b^3 / 4 + c^3 / 5 + d^6 / 6 = n`, using natural-number floor division.
- A350012 supplies nonnegative `x,y,z,w` with `8*x^4 + 2*y^2 + z^2 + 4^w = 2*n`. This exactly preserves the original rational denominator; the review also verified every equation using exact rational arithmetic.
- A338686 supplies natural `x,y,z`, with `y ≥ 1` and `z ≥ 2`, satisfying `x^5 + y^2 + floor(z^2 / 7) = n`. Of its 200 witnesses, 170 require a nonzero remainder and genuine rounding down.

The actual verdict artifacts accept the exact registered targets with no errors. A350012's actual axiom report is `[propext]`; the other two use only `[propext, Classical.choice, Quot.sound]`. The merged A350012 and A338686 trees equal their respective officially checked merge trees, and all three merged proof blobs match the accepted source bytes.

These results close the finite H1 steps only. Their H2 steps above the stated bounds and the unrestricted parent conjectures remain open. No new numerical verification record or upstream registry acceptance is claimed.

Evidence: [A343384 acceptance](pr15_acceptance.json), [A343384 independent arithmetic](pr15/report.json), [A350012 review and merged-tree receipt](pr21/), and [A338686 review and official verdict](pr24/).

## Completed complementary Green14 diagnostics

The diagnostic source was checked at commit [`b654605`](https://github.com/tharunekam/open-math-agents/commit/b654605ad38f06a208a0e4e3b0e407e07d52e025). It preserves the pinned Lean, Mathlib, formal-conjectures inputs, exact source hashes, root-qualified guards, bounded execution, and the three-axiom allowlist.

1. [Run 46360447769](https://github.com/tharunekam/open-math-agents/actions/runs/46360447769) failed before proof execution during import thread creation. Removing the added virtual-address-space caps allowed the same unchanged import chain to build in both subsequent runs.
2. [Run 46361398450](https://github.com/tharunekam/open-math-agents/actions/runs/46361398450) reached Lean and rejected both direct-CBV cut variants. The cut exceeded CBV's step limit; the all-five variant also exceeded the setup recursion limit. No failed result was treated as a proof.
3. [Run 46363030362](https://github.com/tharunekam/open-math-agents/actions/runs/46363030362) checked two targeted setup alternatives. `prefix-three` exited zero with four complete, allowed-axiom reports. `prefix-four-depth` exceeded the ordinary heartbeat budget and was correctly rejected because its conditional theorem and guard contained `sorryAx`.

| Successfully completed probe | Elapsed time | Peak resident memory |
| --- | --- | --- |
| Prior optimized kernel baseline | 25.44 seconds | 9,957,644 KiB |
| Three CBV setup sites, retaining the kernel cut proof | 33.54 seconds | 9,949,528 KiB |

These are separate hosted runs with one observation each, and the newer probe includes additional guard reporting. The new sample does not establish a speed or meaningful memory improvement. The existing optimized kernel evaluator remains the performance preference. No fourth evaluator run is recommended merely to enlarge resource budgets.

The successful complementary candidate proves one finite subtree and validates the endpoint theorem under an explicit `CutEvidence` parameter containing 215 proof fields. It does not prove the complete registered Green14 target. Its success is distinct from an official one-file proof verdict. PR3 remains a validation-only PR.

See [final recommendation](FINAL_RECOMMENDATION.md), [actual run 3 audit](run-46363030362/independent_audit.json), and the complete per-variant logs, source identities, resources, and result records beside that audit.

## Full Green14 certificate: separate owned work

The exact target is `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1`. Worker w04 retains its lease and is running [46362408453](https://github.com/tharunekam/open-math-agents/actions/runs/46362408453) at immutable head `8afe98ba8bb11677423b6ebf3de8a5b2ab9ded1f`. Its foundation passed, and its 16 batches are intended to check all 215 terminal proofs before a final exact-target guard and transitive axiom audit.

The earlier modular pilot actually checked only Cut082, leaving 214 explicit hypotheses. Independent reconstruction matched the logged hashes of Common, Pilot, and the intended Main assembly, and confirmed that Main references exactly 215 unconditional cut proofs. This validates source scope and the intended coverage; it is not evidence that all 215 terminal checks have finished.

The [independent full-certificate source and coordination review](full-kernel-review/REVIEW.json) records source identities, actual pilot reports, and publication constraints. A [separate execution snapshot](full-kernel-review/execution_snapshot_20261130T061014Z.json) records eight active batches, eight queued batches, no completed batch, and no final result artifact at that observation. Full assembly development and execution remain with w04; this review did not acquire its lease, change its branch, or launch a duplicate full proof run.

Even a successful modular full-target certificate needs a separate conforming publication route. The unchanged ordinary checker accepts one proof file with its canonical reduction import and Mathlib imports, while this modular Main imports 215 generated cut modules. Ordinary reductions also limit hypothesis counts and helper declarations. The checker and target must remain unchanged; a portable proof or a genuine conforming semantic reduction requires its own official verification.
