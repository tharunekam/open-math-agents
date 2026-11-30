# Independent source review: finite factor cuts, revision 2

**Verdict: source review PASS; kernel verdict pending.** This review binds the repaired source below. It does not claim compilation, matching-pool construction from the H2 data, or completion of the H2 target. No author source was edited and no compiler or numerical test was run by this reviewer.

## Exact reviewed packet

The author directory is `fleet_control/continuation/factor_cuts` in the current workspace.

| File | SHA256 |
|---|---|
| `FiniteFactorCuts.lean` | `fc5800bde1049fe69c4706398cfdc824d85d9231acdd82160a44492631bfb7dc` |
| `FiniteFactorCuts.guard.lean` | `cae45fc74268ce5b541c7f75627b2d9c9d7437d284b8d36d3e756b6f071438c4` |
| `declarations.json` | `43b6498b60ac0564835a19e1b6a879a281f6e711e388d4df5c036ae4be7a458c` |
| `verifier-input/guard.lean` | `cab52349d4441f2f7252bc6acf51fb4dba9a3384ac4c80b3285bf0940b8745e6` |
| `SOURCE_FREEZE.json` | `98d4d62eba04b7937d98fe2ae5494837f78a2293407261ea172dc3b51a27049d` |

The three new public theorems are `FleetFactorCuts.matrix_cut_bound`, `FleetFactorCuts.relation_all_cut_of_min_degree_and_large_cut`, and `FleetFactorCuts.subtype_edge_all_cut_of_min_degree_and_large_cut`. Every guard statement head is a literal byte-equal copy of its source statement after the theorem name. No assumption, domain, strict threshold, cardinality, or conclusion is omitted. The normalized guard removes six axiom-print lines and one trailing separator blank line; all theorem statements and proof bodies are preserved. The revised author metadata accurately records this normalization.

## Mathematical review

For a finite matrix with entries at most one, the mass outside a column set T is at most the number of columns outside T. Thus minimum row mass r+h gives restricted row mass at least r+h-(n-|T|). Summing over S gives the row hypothesis of the scalar cut lemma; exchanging the roles of rows and columns gives its column hypothesis. Matrix nonnegativity supplies nonnegative rectangle mass. Balance identifies the two side sizes, and `Nonempty X` makes the common real size positive. No positivity of h is needed by this argument or silently assumed.

The scalar case split is valid. If |S|+|T|<=n, the desired left side is nonpositive. Otherwise, if |S|<=h, the complement of T is smaller than |S| and the row estimate suffices; the column estimate handles |T|<=h. In the remaining case the displayed large-rectangle hypothesis applies. The inequality n*(|S|+|T|-n)<=|S|*|T| follows from (n-|S|)*(n-|T|)>=0. Multiplication by nonnegative r and division by positive n give the claimed cut bound.

The relation theorem substitutes the literal zero-one indicator of R. Its row, column, and rectangle sums are the corresponding filtered cardinalities. It chooses T to be the complement of V, uses |T|+|V|=n, and rearranges the real inequality into k*|S|<=k*|V|+edge_count before casting back to natural numbers. Consequently no truncated natural subtraction is introduced. Empty S or V and k=0 are permitted. The large-cut premise is needed only when both displayed strict thresholds hold.

The last theorem uses E={pair : X times Y // R pair.1 pair.2}. Mapping an edge to its underlying pair is a bijection between the filtered edge subtype and the filtered product S times (univ minus V). Its inverse retains the original proof of R. This establishes the exact natural cut count; no parallel-edge multiplicity is discarded.

## Reused scalar dependency and narrow repair

The scalar theorem is existing owned-repository work, not one of the three new theorems. Its original file is `research/hourly-lean/erdos743/FactorCutArithmetic.lean`, commit `d4fd7122694a8b744bcf2c543981357bc8efb2c6`, Git blob `8d1fd8aa44e173cd67bf18adeb277f98c94abdbe`, SHA256 `2ccbbaa8d9d5ec0ecff74262f02982f47bc01338d57ff40aa72bb6c0e88d1482`. The archived original was compared with the current workspace's original copy and is byte-identical.

The author identified two inherited proof-composition mismatches: the first bound ends at r*s, whereas the next begins at s*r, and the column case has the analogous r*t/t*r mismatch. Revision 2 inserts exactly `simpa only [mul_comm s r]` and `simpa only [mul_comm t r]` around the respective composed bounds. The reviewer verified that the derived prefix differs by exactly these two substitutions and that their orientations match the goals. No theorem statement changed. The original repository file was not edited. The repaired prefix SHA256 is `d186ea20e11dbcd81d21de171a300882ca35bc7054c976b2bf4aa25baf4871ab`; its diff SHA256 is `6caace1ee704a41aa0d9d72348a66876358eba91ce7d5d7f738d5c1442e4a264`.

The standalone source is exactly the repaired prefix, one separator newline, and the author append file. This review supersedes the preliminary inspection of source `ffe273163b3a5a5135f1ce332a58acc41f5fd63e08c9ad404257313ebb7832b2`.

## Checked-helper interface and remaining integration

The final conclusion was compared directly with `FleetFactorBridge.exists_matching_pool_of_cut` in the local exact copy of `research/math-fleet/workers/w02/runs/20261130T002805Z/verification/FactorRelationBridgeCheck.lean`, commit `5819fbacc7926a631dbf771c80e0a55a69333c45`, blob `8e0bb295a8eaffa2b6330f5c8b555d0427422a0b`, SHA256 `f5a5241901ed106146ae4593b237428bb80ed0c15ea683effc9e7a0b4172b7bf`. Under E as above and the coordinate endpoint maps, the all-cut conclusion is exactly the helper's cut premise. Endpoint-pair injectivity follows by `Subtype.ext`. The existing helper additionally needs positive k; this source does not claim to discharge that premise.

The H2 application must still derive the displayed minimum-degree and large-rectangle premises for the actual residual token relation, identify the balanced side cardinalities, and supply k>0. These are explicit remaining interfaces, not hidden assumptions that this packet claims to prove.

## Source/API assessment

No authored `sorry`, `admit`, axiom, constant declaration, or unsafe construction was found. The indicator helper takes `[DecidablePred predicate]`, avoiding the concrete decision-instance mismatch found in the earlier incidence compiler run. The product sum explicitly rewrites `Finset.product_eq_sprod` before `Finset.sum_product`. The remaining proof structure uses standard finite sums, complement-cardinality identities, natural/real casts, and `Finset.card_bij`. The author API evidence is bound by SHA256 `df78f13b755ad50a1add4d3d635169474d18ce1102af5d40ac8569574483f5d7` and cites only the selected repository.

No further definite mathematical or source defect was found after the scalar repairs. Actual elaboration, all three literal guards, and six paired axiom reports remain to be checked by the compiler. A successful source review alone does not establish those results.
