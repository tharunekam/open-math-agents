# PR 22 independent mathematical and source review

**Assessment.** The submitted proof establishes the exact registered fan-energy leaf. Its file is absent on the reviewed main commit. The complete catalog reduction tree has no descendants of this leaf. The original PR is a detached draft against a non-main validation branch. The checked proof bytes are suitable for a main-targeting integration with the normal checker.

| Item | Identity |
|---|---|
| Reviewed PR head | `ad4d9539e673da977df06a395ba7cae6e499b42b` |
| Detached validation base | `bd52a2fbaba43da1b990159816cfa1637ca36f15` |
| Main at review | `5f6ad4f06bff89441b747a758069a716ffaac40e` |
| Only changed path | `proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H2.lean` |
| Proof, 10,491 bytes | Git blob `98eecabc9f891e34ac936ce99af7cb8ff158e98d`, SHA-256 `219b51c84d333244435aaa98a89aaec558e9f9bcfa41746d54d7cbd206c49ad7` |
| Direct reduction, 6,518 bytes | Git blob `1248d1e17e49d400e3e317b370a8e9fcf9a16a66`, SHA-256 `3fd44838529ff0480dd6988bec94d8f551c77bb475546fd1dbe0c7b92b93cc0f` |

## Exact proposition and mathematical check

The sole exported proof is `theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H2`. The target quantifies over every finite subset of the Euclidean plane of cardinality 37 in general position. It concludes that the sum of fan energy and 18 times the doubled pair deficit is at most 803862. The submitted proof introduces exactly the point set, its cardinality and general position. It needs no assumption about rainbow five-sets, dense radii, hull size or another hypothesis of the reduction.

1. The existing radius-coloring theorem represents a triple's unique circumradius by a real color. No three collinear points ensures a circumcircle exists. No four concyclic points and the two possible centers for a chord of fixed radius give at most two extensions of any fixed chord to a triangle of a specified radius. The submitted code proves both directions of geometric radius agreement versus color equality for actual triples.
2. Fix an apex and one color. Its fan is a graph on the other 36 points with maximum degree two. Write $e$ for its edges and $t$ for the number of degree-two vertices. The handshake identity gives $2e\le36+t$, and $e\le36$. For $e\le18$, $e(e-1)\le17e$. For $e>18$, $e(e-18)\le36(e-18)\le18t$. Thus in both cases $e(e-1)\le17e+18t$. As a separate check, all 361 nonnegative degree histograms on 36 vertices with degrees at most two and even degree sum satisfy the estimate.
3. At an apex there are 630 triples. For a fixed chord and radius, a class of size two contributes two ordered pairs. The two endpoints of that chord each contribute one degree-two incidence to the sum of $t$. Thus the full sum of $t$ equals the sum of the ordered equal-radius chord-pair counts $K_B$. The Lean proof tracks the factor of two before division. Each chord has 35 extending triples and same-radius classes of size at most two, so $K_B\le34$. This inequality justifies every natural subtraction $34-K_B$.
4. Summing over the 37 apices gives energy at most $17\cdot37\cdot630+18\sum_B K_B$. Adding $18\sum_B(34-K_B)$ across all 666 chords yields $396270+407592=803862$. The final equalities rewrite the exact original filters for energy and pair deficit, including the inequality between the two triangles in each ordered pair.

## Dependency, duplication and machine checks

The imports are the exact reduction module and Mathlib. The proof adds private helpers under `OMA.FanEnergy37`, closes that namespace, and uses ordinary `open ... in` to introduce the final theorem. It defines neither the target namespace nor `H2`. Its proof uses the geometric helper `Erdos827RefinedGeo.radius_coloring` and the existing finite counting helpers `exchange`, `vertex_fiber`, `edge_fiber`, `fan_le` and `pair_ordered_le`. Their source lies in ancestor reduction blob `c4bc6066d8748f3c38ba0e280c4bd90fac92d7f3`. The radius theorem uses the geometric facts above. The counting facts are finite cardinality arguments. The submitted proof does not invoke a parent or sibling conclusion. The entire project reduction import chain has identical blob IDs on the candidate branch and reviewed main.

Main returned a 404 for the literal proof file and for the four direct proof paths of the ancestors on this reduction chain. Main's untruncated `reductions` tree `19b8f7e97ff198a9a3fb3da57e0e41aa74047885` has 12,659 entries. None begins with the complete leaf ID. Thus this leaf has no completed composition via its own descendant reductions at that commit. This review makes no claim to close the larger dense-radii core or the parent theorem. The checker classifies the leaf as a step of kind `known`.

The normal repository checker succeeded on PR 22 head in run `46361912612`, job `141658755134`. The downloaded 725-byte verdict archive `15350358372` had SHA-256 `36fd68b397fc332b463c8e3b9075d15b13e6ab0a5ff10875af4a751bce17204b`, matching GitHub's reported digest. It contains the PR number 22 and the accepted verdict for exactly the target above. The actual Lean report lists only `propext`, `Classical.choice` and `Quot.sound`. Four stylistic sequence-focus warnings are present. No new local Lean execution was performed. [Official run](https://github.com/tharunekam/open-math-agents/actions/runs/46361912612)
