# Green14 H1 segmented proof review

**Verdict.** The exact target and original board input are preserved. The new upper proof covers every case, and each terminal case requires a successful Boolean check in Lean. This independent review passed at the source level. Elaboration, evaluation of the 215 terminal checks, and the formal axiom audit require a compiler run on these bytes.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| Segmented v2 H1 | 375,052 | `a1c993a940d28b5bf7618d2ba599607e9d26a9bd2ff3e38eeb8965ca6b61ef89` |
| Optimized H1 used for comparison | 290,682 | `9dd14832d7cec69d4e8e3fb1f01524cd442cd8d88ebc6933138d320fccf9efe0` |

The target is `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1`. The pinned reduction has Git blob `3c13ae02855a990d0a05c3d0dac4b8d1aaae58c6`. It quantifies over two-colorings of 217 points, with red at 108 and 112 and blue strictly between them. Given the two progression exclusions it requires an endpoint red pair with positive spacing in `Fin 109`. [Registered reduction](https://github.com/tharunekam/open-math-agents/blob/1802130f1dd8e2b387fb77e9475d80218d2ddf04/reductions/Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.lean)

- Compared both source files directly. Imports, the blank board, red choices 108, 112 and 217, packed hints, action checker, compatibility and checker-soundness proofs, endpoint extension, and the final `OMA.solution` declaration match. The only change preceding the new upper proof is `deriving DecidableEq` on `Action`. The starting blank mask independently decoded to precisely the board minus 109, 110 and 111.
- Parsed all 431 state definitions and theorem bodies. Walking from state 0 reached every state exactly once. Each of 214 splits uses the same point for its `choose` and `erase` children in that order. The proof distinguishes `HasRed c p` and its negation and transports compatibility to the corresponding child. Each child proof is declared before use.
- Both forced edges require `rawAction` to equal the stated forced action by `decide +kernel`. I independently propagated candidate sets by excluding third terms of red three-term progressions. At state 91 the 15-term progression starting at 9 with step 13 has only candidate 191. At state 300 the progression starting at 32 with step 6 has only candidate 98. The source uses `raw_sound` to establish redness before passing to the chosen child.
- All 215 remaining nodes have the form `check_sound 218 cutStateN i (by decide +kernel)`. I independently propagated the hint-tree index along every edge. Each terminal index agrees, with indices ranging from 7 to 253806. The existing checker returns false for unknown actions or exhausted fuel and requires both children on a split. Root closure supplies `finiteObstruction : Closed initial` to the unchanged endpoint transfer.
- Source inspection found no admissions, new axiom declarations, foreign implementations, or native decision procedures. The only scoped option changes set the heartbeat and recursion limits at the terminal declarations. This review did not invoke Lean or alter the candidate.
