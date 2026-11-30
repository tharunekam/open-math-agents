# Catalog packaging for the gap-112 endpoint theorem

A concrete partition of the compact checker uses 28 ordinary reductions and 77 terminal proofs. Each terminal has at most 449,625 measured search actions. The public propositions describe original-board colorings and their endpoint witnesses. Generating and checking the individual submissions remains necessary before any catalog closure claim.

## Public case statements

Take the exact registered `H1` over `r : Fin 217 → Bool`. At a node, retain its red seeds, blue gap, two progression exclusions and endpoint conclusion. Immediately after the binder for `r`, insert the color conditions for the points on that path. For example, the first split asks whether `r 74 = true` or `r 74 = false`. On the red branch the next split uses point 83. A parent proof case-splits on these Booleans and applies the corresponding child hypothesis to the same coloring. Expanding up to three successive split nodes into a single local decision tree permits two, three or four child propositions in a reduction.

The measured frontier uses 76 binary splits. Every selected point belongs to `0…216`. The measured size of each selected parent exceeds the sum of its two children by exactly one action, its split. Thus there are no additional forced assignments to hide in the path conditions. The deepest terminal adds 15 color hypotheses. The registered statement body has 504 Unicode characters. Even spelling each inserted premise as `r (Fin.ofNat 217 216) = false → `, repeating a whole three-digit binder on every premise, gives at most 984 characters before optional line breaks. The documented limit is 2,000. All leaf instances still quantify over all original colorings satisfying their hypotheses.

## Terminal proof files

Each file imports its immediate registered reduction and permitted Mathlib modules. It can define the verified state representation and checker locally. The extension at 217 and the original red/blue avoidance arguments apply on every branch. Initial compatibility propagates through the previously decided colors by `choose_compatible` and `erase_compatible`. The extra branch hypotheses supply the required colors for those points. The terminal file may establish `Closed` for its resulting concrete state via serialized applications of `check_sound` and `decide +kernel`. Inside a file, smaller local state closures can be joined by the previously checked `splitClosed` and `forceClosed` lemmas. These intermediate declarations are ordinary source-level definitions or lemmas.

The compact source is 394,978 bytes. Its complete prefix before `cutState0`, including all hint blocks and soundness lemmas, occupies 308,418 UTF-8 bytes. A 512 KiB file therefore has 215,870 bytes after this reusable prefix for the local states, closure declarations, endpoint argument and final theorem. The case-specific implementation should generate one large terminal first, partition its internal computations into small bounded closures, then measure its actual source bytes, resident memory and wall time under the stock checker. Shorthand for original-board conditions needs no lookup tables in a public reduction.

## Measured work and projected runtime

The C++ model ran the same four-bit row choice and split guidance as the compact source. It reproduced 18,243,298 actions, including 3,923,739 splits, 10,395,819 forces and 3,923,740 conflicts. Instrumentation recorded subtree size and split point for 53,961 entries at the top of the decision tree. At each of the 76 selected splits, the two branches and the split add to the exact parent count. A bottom-up finite enumeration groups these into 28 reductions with two through four children. The 77 terminals range from 14,619 to 449,625 actions.

In hosted run `46358126333`, the 7,470-action compact cut took 25.44 seconds. The matched conditional control took 11.42 seconds. Linear extrapolation of the 14.02-second difference gives 844 incremental seconds for the largest proposed terminal and 9.51 hours for the whole checker. These are estimates from one cut. Node costs vary, and partitioning introduces fixed costs for each internal closure. Both source size and the default 1,800-second wall limit require an actual submitted-shape test. The same source policy limits import builds to 1,200 seconds. Registering the tree would require each ancestor reduction to merge before proofs or reductions at its children.

The existing explicit-trace module graph gives a separate check on scale. Of the 215 complete cut modules, 42 already exceed 512 KiB before any shared logic is inlined. On the exact emitted tree, reserving 124,288 bytes per file for shared logic and the branch adapter yields 349 terminal bodies of at most 399,653 bytes and 129 case reductions. This accounting explains the much larger public tree required for direct byte-for-byte trace replay.

## Reproduction and source scope

The repository packaging constraints were checked at `1802130f1dd8e2b387fb77e9475d80218d2ddf04`. The quantitative analysis used the repaired compact candidate with SHA-256 `0583f8a128976e31e04cd0ec87d10dd3a0501f055168cb190b0ed7afc75afee2`. The matrix run `46362408453` exercises the separate 215-module proof of the same endpoint theorem. This packaging assessment introduces no catalog submission.

- The native instrumentation and its measured frontier are in [guided_frontier_size.cpp](../guided_frontier_size.cpp) and [guided-frontiers.tsv](../guided-frontiers.tsv). The recorded TSV SHA-256 is `8eff6d50250ef14969aa59c87d6336f65e93b8f576eaa941aec4628a15b49fbe`.
- The compact partition accounting is in [assess_guided_frontier.py](assess_guided_frontier.py) and [guided-packaging-frontiers.json](guided-packaging-frontiers.json). The explicit byte accounting is in [assess_packaging.py](assess_packaging.py) and [explicit-packaging-frontiers.json](explicit-packaging-frontiers.json).
- The reusable module proof and its independent policy review are described in [PROOF.md](PROOF.md) and [green14_catalog_packaging_review.json](green14_catalog_packaging_review.json).
