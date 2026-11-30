# Accepted proof steps and completed Green14 kernel certificate

Five registered mathematical steps are merged on main with authenticated official verdicts. The separate modular certificate for `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1` has now also passed complete kernel verification: all 215 terminal proofs, final Main compilation, and a separate fresh-import exact-target guard. All 18 jobs in the owner run succeeded. The Green14 certificate has `kernel_verified_H1 = true` and `official_acceptance = false`; ordinary one-file publication remains separate.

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

## Two further accepted mathematical steps

The fleet also merged two other registered H1 proofs. This independent review authenticated their actual official verdict ZIPs, read the mathematical source arguments, and confirmed that the reviewed, checked, and merged proof bytes agree. Each entire merged tree equals its official checked tree. These reviews did not repeat the owners' complete prepublication audits or invoke Lean again.

| Target | Exact contribution | Main commit | Official PR check |
| --- | --- | --- | --- |
| `oeis-a108069.R1.H1` | Attainment: `a(720) = 4`, hence four is in the range of the ordered positive-index factorial-product counting sequence | [`18cc144`](https://github.com/tharunekam/open-math-agents/commit/18cc144b439b34ec6e759c08865f7287f3f1b913) | [46362630251](https://github.com/tharunekam/open-math-agents/actions/runs/46362630251) |
| `Erdos324.erdos_324.R1.H1` | Conditional polynomial construction and removal of a pair-order restriction, given coefficient data satisfying the required injectivity hypothesis | [`5f6ad4f`](https://github.com/tharunekam/open-math-agents/commit/5f6ad4f06bff89441b747a758069a716ffaac40e) | [46364700764](https://github.com/tharunekam/open-math-agents/actions/runs/46364700764) |

A108069's four ordered pairs are `(1,6)`, `(3,5)`, `(5,3)`, and `(6,1)`. Its proof excludes every factorial index at least seven, then checks the remaining finite filter. The universal upper bound remains H2. Erdős 324's proof constructs the polynomial from the antecedent's coefficients and uses symmetry between the two pairs; existence of suitable coefficient data remains H2. Neither merged step proves its unrestricted parent conjecture.

Evidence: [A108069 finalization and scope](pr23/INDEPENDENT_FINALIZATION.json) and [Erdős 324 finalization and scope](pr25/INDEPENDENT_FINALIZATION.json).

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

## Completed full Green14 H1 modular certificate

The exact target is `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1`. Worker w04's [run 46362408453](https://github.com/tharunekam/open-math-agents/actions/runs/46362408453) succeeded at immutable head `8afe98ba8bb11677423b6ebf3de8a5b2ab9ded1f`. Its foundation, all 16 terminal batches, and final assembly passed. The [final public execution snapshot](full-kernel-review/execution_snapshot_final.json) records all 18 successful jobs.

The earlier modular pilot checked only Cut082, leaving 214 explicit hypotheses. Independent reconstruction matched the logged hashes of Common, Pilot, and Main and confirmed that Main references exactly 215 unconditional cut proofs. The subsequent full run completed those proofs and the exact-target assembly. The final theorem has no remaining `CutEvidence` or `RemainingCuts` parameter.

The [independent full-certificate source and coordination review](full-kernel-review/REVIEW.json) records source identities, actual pilot reports, and publication constraints. A [separate execution snapshot](full-kernel-review/execution_snapshot_20261130T061014Z.json) records eight active batches, eight queued batches, no completed batch, and no final result artifact at that observation. Full assembly development and execution remain with w04; this review did not acquire its lease, change its branch, or launch a duplicate full proof run.

### First-wave artifact verification

The subsequent [first-wave audit](full-kernel-review/first_wave_audit.json) independently verifies all eight completed batch archives, covering 109 distinct terminal proofs. Every exact type guard, compiler exit, actual transitive axiom report, source and guarded-source fingerprint, object hash, and compiler-log hash agrees with its receipt. The [foundation audit](full-kernel-review/foundation/independent_audit.json) authenticates all 218 generated Lean sources, totaling 75,726,798 bytes, and the Common object shared by the batch jobs. Its Common build and fresh-import check both exited zero with the expected types and allowed axioms.

All 109 first-wave cuts are cross-bound to that authenticated foundation and the exact planned batch assignments. The [complete terminal audit](full-kernel-review/all_cuts_audit.json) then authenticates the second wave as well: all 215 distinct cuts, exactly once, across all 16 receipt packets. Every actual compiler exit is zero; every exact terminal type and named axiom report is correct; every original and guarded source, object, and log fingerprint agrees.

### Final exact-target verification

The [primary assembly audit](full-kernel-review/assembly/independent_audit.json) and [second independent review](full-kernel-review/assembly/second_independent_audit.json) verify all 16 ordered receipt hashes, exact 215-cut coverage, Main and Common identities, both actual compiler exits, both complete axiom reports, and the separate fresh-import guard. The actual fresh import prints:

```lean
OMA.solution :
  OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1
```

Main compiled with exit zero in 6.928 seconds; the fresh-import guard exited zero in 4.523 seconds. Both actual transitive axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. These are the final composition checks, following the individual terminal proof jobs. The runner did not emit a full-run peak RSS measurement.

Final artifact `15352724379` is 111,648 bytes, SHA-256 `0dae6884bdf8e0f90b8f49fc92b186838367099ac75760add9408dfb2c5c3e2f`. The final source identity is 41,128 bytes, SHA-256 `95ac2f58f70a52fc53d75413489bc6a47bf3464b6b3cb2c03467b2d251af1b61`.

Readable [Main.lean](full-kernel-review/assembly/source/Main.lean) and [Common.lean](full-kernel-review/assembly/source/Common.lean) snapshots were independently reconstructed and matched exactly to the authenticated compiled inputs. Their [source provenance](full-kernel-review/assembly/source/provenance.json) records that reconstruction explicitly. The actual [Main log](full-kernel-review/assembly/logs/Main.log), [fresh-import log](full-kernel-review/assembly/logs/ImportGuard.log), and [guard source](full-kernel-review/assembly/Green15VerifiedGuard.lean) are preserved alongside the actual result and both audit reports.

This proves the exact registered finite H1 leaf at the kernel level. The larger Green14/W(3,15) parent includes other obligations and is not established by this leaf alone.

### Ordinary publication is still separate

The completed modular certificate needs a conforming publication route. The unchanged ordinary checker accepts one proof file with its canonical reduction import and Mathlib imports, while this modular Main imports 215 generated cut modules. Ordinary reductions also limit hypothesis counts and helper declarations. The checker and target must remain unchanged; a portable proof or a genuine conforming semantic reduction requires its own official verification. The final owner result and both independent audits therefore retain `official_acceptance = false`, and validation-only PR3 remains unmerged.
