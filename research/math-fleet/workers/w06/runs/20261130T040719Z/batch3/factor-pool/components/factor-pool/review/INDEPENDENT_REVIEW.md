# Independent review: relation-to-matching-pool composition

**Source review PASS; kernel verdict pending.** This review covers the one new composition theorem, its literal guard, and the assembly boundaries. It preserves the earlier independent PASS for the three cut theorems. No author source was edited and no compiler or numerical test was run.

The reviewed directory is `fleet_control/continuation/factor_pool` in the current workspace.

| Component | SHA256 |
|---|---|
| `RelationMatchingPool.append.lean` | `1087310a56770633a3d9b7dafb18144fae8e19ff8d49a82b30e4011119abae9e` |
| `RelationMatchingPool.guard.lean` | `4ac5ee4027b06940b1079ae6ab8436ca9a39f52b2ed6990d98624c457106158b` |
| `FiniteRelationMatchingPool.lean` | `25d3d5694b1c022666dc8a9442cb4af1da0fbb3289acc7334f6d982ea619eded` |
| `FiniteRelationMatchingPool.guard.lean` | `cab423902fff8c5446e5ac2f4fb1fba4592fc4e18f26c4567bc4ff5e49487f8b` |
| `verifier-input/guard.lean` | `9564b8494d72732e6d92cc91e0b1abdfdc03554829fb0aa3cf7707ce96dde970` |
| `declarations.json` | `a69f51dabd094eefecf0d721bf20df59e91d1eb67b7809749a3b19d7a84aff32` |
| `SOURCE_FREEZE.json` | `53345e5c932a0ee166015109b2effb7782e39f8215e52f012008922725c37c19` |

## New statement and proof

`FleetFactorCuts.exists_matching_pool_of_min_degree_and_large_cut` assumes a finite balanced relation, a nonempty left side, a positive natural k, minimum row and column degrees at least k+h, and the explicit large-rectangle bound from the cut bridge. It concludes a finite pool P of exactly k bijections, nonemptiness of P, legality in the original relation R, endpoint multiplicity at most one, and the literal frequency bound card(P filtered by f(x)=y)/card(P)<=1/k.

The proof applies the checked factor helper to the edge type `{pair : X times Y // R pair.1 pair.2}`. Its endpoint map is injective: equality of the endpoint pairs gives both coordinate equalities, then `Prod.ext` and `Subtype.ext` give equality of edges. The already reviewed subtype-edge cut theorem provides precisely the helper's all-cut premise. The local type abbreviation E and endpoint functions reduce definitionally to the displayed subtype and projections.

The helper's legality conclusion gives an edge e with left(e)=x and right(e)=f(x). The subtype property gives R(left(e),right(e)); rewriting those two equalities produces R(x,f(x)). Cardinality, nonemptiness, endpoint sparsity, and the frequency inequality are passed through unchanged. Thus no legality, distinctness, or denominator property is lost in the composition. The positivity hypothesis k>0 and `Nonempty X` remain explicit.

The guard repeats the entire expanded theorem statement. A byte comparison of the statement heads after the theorem names returned equality. In particular, it does not replace the degree/rectangle hypotheses by an assumed all-cut property or weaken the pool conclusion. No new axiom, admission, unsafe construction, or mutable proposition definition occurs in the append. No definite source/API defect was found by inspection.

## Assembly and dependency provenance

The source begins with the exact reviewed cut source SHA256 `fc5800bde1049fe69c4706398cfdc824d85d9231acdd82160a44492631bfb7dc`. The verifier guard begins with the exact reviewed print-free three-guard prefix SHA256 `cab52349d4441f2f7252bc6acf51fb4dba9a3384ac4c80b3285bf0940b8745e6`. Those source and guard prefixes are unchanged.

The archived factor dependency is byte-identical to local `fleet_w01_w05/FactorRelationBridgeCheck.lean`, SHA256 `f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf`, selected repository commit `5819fbacc7926a631dbf771c80e0a55a69333c45`, path `research/math-fleet/workers/w02/runs/20261130T002805Z/verification/FactorRelationBridgeCheck.lean`, Git blob `8e0bb295a8eaffa2b6330f5c8b555d0427422a0b`. Its normalized form removes exactly eight old import lines and eight old axiom-print lines. Every other dependency byte is preserved. The single leading `import Mathlib` supplies the umbrella environment; the next compiler run must confirm the assembled environment.

The bundle is exactly the reviewed cut source, two separator newlines, the normalized factor dependency, two separator newlines, and the new append. The verifier source equals that bundle byte for byte. The verifier guard preserves all theorem statements and bodies, with audit-print deletion and trailing separator normalization only. The declaration list contains the previous three source/guard pairs plus the new pair; the resulting batch requests four declarations and eight paired axiom reports. Existing dependency declarations are not counted as new results.

This composition supplies an actual matching pool conditional on the stated finite degree and rectangle bounds. It still does not derive those bounds from all nine H2 hypotheses or construct the global legal schedule. The complete H2 target remains open in this packet. Compiler acceptance, unchanged guard elaboration, and eight axiom reports excluding `sorryAx` remain required.
