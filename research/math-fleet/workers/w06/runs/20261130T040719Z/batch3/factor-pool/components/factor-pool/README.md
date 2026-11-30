# From finite degree and cut estimates to a matching pool

**Status: uncompiled four-declaration intake.** The three degree-to-cut statements retain their independently reviewed source and guards exactly. One additional statement composes that cut result with the existing checked factor-to-pool proof. This packet does not claim the original H2 theorem.

## Additional statement

`FleetFactorCuts.exists_matching_pool_of_min_degree_and_large_cut` assumes finite balanced sides, nonempty `X`, a relation `R`, a positive natural `k`, minimum row and column degrees at least `k + h`, and the expanded large-rectangle bound

\[
k|S||T|\le |X|\cdot e_R(S,T)\quad\text{when }|S|>h,\ |T|>h.
\]

It obtains a finite pool `P` of exactly `k` bijections from `X` to `Y`. The pool is nonempty; each bijection uses only `R`-edges; each endpoint pair occurs in at most one pool member; and its uniform edge marginal is at most `1/k`.

The proof uses the edge type `{pair : X × Y // R pair.1 pair.2}`. `Subtype.ext` and `Prod.ext` establish injective endpoint pairs. The frozen subtype-edge cut theorem supplies the literal cut premise of the unchanged `FleetFactorBridge.exists_matching_pool_of_cut`. The returned endpoint witness has property `R e.val.1 e.val.2`; rewriting its endpoint equalities yields the asserted relation legality. All positivity, balance, nonemptiness, and capacity-one premises are retained.

## Exact composition and provenance

The bundled source starts with the byte-exact frozen three-cut source SHA-256 `fc5800bde1049fe69c4706398cfdc824d85d9231acdd82160a44492631bfb7dc`. Its three guards form the byte-exact prefix of the combined print-free guard (prefix SHA-256 `cab52349d4441f2f7252bc6acf51fb4dba9a3384ac4c80b3285bf0940b8745e6`). Those original frozen files are unchanged.

The checked factor dependency is the exact owned file at commit `5819fbacc7926a631dbf771c80e0a55a69333c45`, path `research/math-fleet/workers/w02/runs/20261130T002805Z/verification/FactorRelationBridgeCheck.lean`, Git blob `8e0bb295a8eaffa2b6330f5c8b555d0427422a0b`, SHA-256 `f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf`. Its exact original is preserved separately. The normalized copy removes only its eight header imports, which are redundant under the existing `import Mathlib`, and eight old axiom-print commands. Seven original imports name Mathlib submodules; the eighth imports `Lean.Elab.Tactic.Omega`, whose tactic is already available under the full Mathlib import. Every proof, statement, and non-import command is retained unchanged. No new dependency URL or source lookup is introduced.

The source order is frozen cuts, normalized checked factor proof, then the new composition append. The combined guard contains all four literal expanded statements and root-qualified source applications. The verifier generates exactly eight paired source/guard axiom-print commands. The old checked declarations, the reused scalar lemma, and copied prefixes are dependencies, not additional newly counted declarations.

`SOURCE_FREEZE.json` records exact hashes, component order, every removed import and print line, and the expected assembled hash. The reviewed adapter's pure source-policy and assembly functions accepted this intake; no compiler was invoked during packet preparation. The additional append and guard require their own independent source review, and all four requested declarations require exact hosted compiler evidence before a kernel verdict is assigned.
