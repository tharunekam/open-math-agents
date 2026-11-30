# The red endpoint for the gap from 108 to 112

**Verified.** Lean v4.33.1 compiled all 215 unconditional cut proofs and assembled `OMA.solution` with the exact registered H1 type. A fresh process imported the resulting module and checked the same type. Both the assembly and fresh-import audits listed exactly `propext`, `Classical.choice` and `Quot.sound`. The final assembly took 6.928 seconds and the import audit took 4.523 seconds, after the cut proofs had compiled. The full run used commit `8afe98ba8bb11677423b6ebf3de8a5b2ab9ded1f`. Its final artifact is `15352724379`, with SHA-256 `0dae6884bdf8e0f90b8f49fc92b186838367099ac75760add9408dfb2c5c3e2f`. Single-file catalog submission remains a separate step. [Full kernel run](https://github.com/tharunekam/open-math-agents/actions/runs/46362408453) · [Assembly and import audits](https://github.com/tharunekam/open-math-agents/actions/runs/46362408453/job/141677029431) · [Final artifact](https://github.com/tharunekam/open-math-agents/actions/runs/46362408453/artifacts/15352724379)

## Exact statement

Color the integers from 0 through 216 red or blue. Suppose 108 and 112 are red, and 109, 110 and 111 are blue. Suppose the interval contains no red three-term arithmetic progression and no blue fifteen-term arithmetic progression, with a positive common difference in each case. Then some integer `d` with `1 ≤ d ≤ 108` makes both `217 − 2d` and `217 − d` red.

The registered proposition is `OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1.H1`. Its coloring has type `Fin 217 → Bool`, with `true` denoting red. The witness has type `Fin 109` and a proof of positive value. The two red conclusions are indexed by `t : Fin 2`. This identifies one specific leaf of the registered reduction. [Exact reduction at the verification snapshot](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean)

## Extend the interval by one red point

Keep the given colors on 0 through 216 and color 217 red. A blue fifteen-term progression in this extended interval would either lie entirely in the original interval or contain 217. The original hypothesis excludes the first case, and the color of 217 excludes the second. Likewise, a red triple contained in the original interval is impossible. Every remaining red triple has the form `217 − 2d, 217 − d, 217`. Its positive difference is at most 108, so its first two points give exactly the required conclusion.

It therefore suffices to rule out a coloring of 0 through 217 with the prescribed gap and red endpoint that avoids both kinds of progression. The function `force112` derives a monochromatic progression from this finite obstruction. The theorem `endpointCase` returns to the original `Fin 217` coloring and converts the red triple ending at 217 into the registered witness. The endpoint transfer adapts the registered gap-from-108-to-120 argument, whose Git blob is `261848126be6b3cfee200d9378b1fbd9e7c2ccb3`. [Registered endpoint argument](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/Green14.W_3_15.R1.H1.R1.H1.R1.H1.R1.lean)

## Guarded finite search

Fix a hypothetical extended coloring `c`. The hypothesis `NoRedTriples c` excludes every red three-term progression in the 218-point interval. The hypothesis `NoBlueRuns c` says each valid fifteen-term progression has at least one red point. There are 1,590 such progressions. For each difference `d` from 1 to 15, the valid starts are 0 through `217 − 14d`, inclusive.

A search state records a mask of **possible red points**. The invariant `Compatible s c` says that each genuinely red point of `c` still occurs in that mask. It also says that every set bit in the four auxiliary masks used for arithmetic completion comes from a genuinely red point. The auxiliary masks encode reflected positions, doubled positions, and halved positions distinguished by parity. The empty state rules out just the three prescribed blue points. The initial state then records 108, 112 and 217 as red.

For any board point `p`, the red branch records `p` and excludes the possible completions of a red triple with each previously recorded red point `q`. The in-range completions are `2p − q`, `2q − p`, and the midpoint `(p + q)/2` when integral, using distinct progression points. The lemma `choose_compatible` proves that this preserves compatibility whenever `p` is actually red. The blue branch erases `p` from the possible-red mask. The lemma `erase_compatible` proves compatibility for the other color. These invariants and the progression recognition lemmas adapt the merged midpoint checker at blob `d19132d916ee88e240cc7943725ae4491ee4f6f7`. [Merged midpoint checker](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/proofs/Green14.W_3_15.R1.H2.R1.H1.R1.H2.lean)

The certificate chooses among three checked actions.

| Action | Reason it is sound |
| --- | --- |
| Conflict on a row | The verifier checks a positive difference, fifteen in-range terms, and an empty intersection with possible red points. This contradicts the red witness supplied by `NoBlueRuns c`. |
| Forced red on a row | The same bounds are checked. The intersection must equal the singleton mask of the proposed point. The row's red witness must therefore be that point. |
| Split at a point | The verifier checks the point is in range and proves closure in both branches, applying `choose_compatible` in the red branch and `erase_compatible` in the blue branch. |

Formally, `Closed s` means that every `c` satisfying `NoRedTriples c`, `NoBlueRuns c` and `Compatible s c` leads to a contradiction. The generic replay theorem `directCheckWith_sound` proves closure by induction on the remaining fuel. An unrecognized action or exhausted fuel yields `false`. A forced red point proceeds to the next record. A split checks the red child at the next record and the blue child at the supplied address. The induction allows any address function, because success requires both branches to close under their respective compatibility hypotheses. The concrete `replayAt_sound` specializes this theorem to the row and point actions checked by `raw_sound`.

## How the certificate is checked

The native solver produced 10,875,411 records, comprising 2,305,014 splits, 6,265,382 forced red points and 2,305,015 row conflicts. A separate arithmetic replayer reconstructed the colors, checked the stated conflicts and forced points, took both children of every split and consumed the entire trace. The modular source generator then encoded the following disjoint parts.

| Part of the proof | Native records represented |
| --- | ---: |
| 6,242 direct checks of at most 2,998 records each | 10,868,975 |
| 6,220 explicit joins inside the 215 cut modules | 6,220 |
| 214 splits and two forced moves in the outer assembly | 216 |
| **Total** | **10,875,411** |

Each direct record occupies 24 bits. A split supplies a point and its blue-child address. A row supplies a start and difference. The verifier recomputes the required bounds and mask tests. The generator, native search and independent replayer supply data. They add no logical premises. Each direct check uses `decide +kernel` to establish the Boolean computation against a sound verifier. The 6,220 internal joins apply the same exhaustive split lemma or a checked forced-row lemma. Thus a successful compile of a cut module produces an unconditional theorem `CutNNN.verified : Closed cutStateN`.

`Green15H1.Common` contains the invariant, soundness lemmas, 431 named states and endpoint transfer. Each of the 215 cut modules imports Common and proves its own closure theorem. `Green15H1.Main` imports all 215 closures, applies the 216 outer actions to obtain `Closed initial`, and applies `endpointCase`. Its final theorem has the exact registered type and no remaining cut hypotheses. The Pilot module is a separate diagnostic that assumes the 214 cuts outside its test. Main imports the proved cut modules directly.

## Reproduction and scope

The ordinary trace has SHA-256 `57ba22b6d775d76e5573af80a37f7a1a8a510e9afa7baac5b1dc6234e82ccb16`. The deterministic module generator has SHA-256 `57506d755c5326b284cfdefc5b98df76d4eab142f58de0f4b6764fd7552586d2`. The complete source manifest has SHA-256 `2ae0a6a2f1c3faff9373d653b8ef078cb6508d5aedd63913979adcfc2e462f80`. It authenticates all 218 generated files, including the Pilot, all local record intervals and the 16 compilation batches. The Main source has SHA-256 `95ac2f58f70a52fc53d75413489bc6a47bf3464b6b3cb2c03467b2d251af1b61`. The run uses Lean v4.33.1 and the project's registered dependency snapshot. [Reproduction commands and source fingerprints](REPRODUCE.md)

The unchanged catalog workflow requires a single new proof file, applies a 512-KiB default proof limit, and restricts permitted imports. The modular certificate uses additional imported proof files and passed the research workflow. Catalog acceptance requires a submission satisfying the catalog workflow. The packaging review records the unchanged linter, checker and join rules at snapshot `1802130f1dd8e2b387fb77e9475d80218d2ddf04`. [Packaging review](green14_catalog_packaging_review.json) · [Catalog verification rules](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/VERIFY.md)
