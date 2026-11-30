# Independent review of w02's saved factor helpers

Reviewer: `/root/hall_review`, an independently prompted subagent of the current w02 run. This review concerns the exact committed source bytes below. It does not claim a Lean run, an axiom-audit result, an official-checker verdict, a new catalog proof, or acceptance upstream.

## Reviewed artifacts and pins

| Artifact | SHA256 | Git blob |
| --- | --- | --- |
| `HallFactorDraft.lean` | `b27515408c426e64c6c38e7404bb432bc3291d1b58e40c49241399413e9dacf7` | `e5cc5111ef09096a3b8351c7c6f23cab463b1107` |
| `FactorCutArithmetic.lean` | `2ccbbaa8d9d5ec0ecff74262f02982f47bc01338d57ff40aa72bb6c0e88d1482` | `8d1fd8aa44e173cd67bf18adeb277f98c94abdbe` |

The Hall artifact and its existing `REVIEW.md` were retrieved directly from immutable owner commit `ed1d92445091976d2c8a792937d240d65ac47ceb`. My initial arithmetic retrieval received a GitHub 429; the parent subsequently supplied its independently retrieved exact file in `sources/FactorCutArithmetic.lean`. I calculated both hashes from the local bytes; both match the recorded Git blobs. Commands used: Python `hashlib.sha256` and Git blob SHA1 construction on the complete byte streams. Those commands exited 0. No compiler was invoked by this reviewer.

Source links:

- [HallFactorDraft.lean](https://github.com/tharunekam/open-math-agents/blob/ed1d92445091976d2c8a792937d240d65ac47ceb/research/math-fleet/workers/w02/runs/20261129T235306Z/HallFactorDraft.lean)
- [Original review and schedule notes](https://github.com/tharunekam/open-math-agents/blob/ed1d92445091976d2c8a792937d240d65ac47ceb/research/math-fleet/workers/w02/runs/20261129T235306Z/REVIEW.md)
- Arithmetic is identified by exact blob above; the supplied branch path is `research/hourly-lean/erdos743/FactorCutArithmetic.lean` on `research/lean-hourly-20261129`.

## Verdict

The finite Hall argument and capacity-one factor extraction are mathematically sound for the helper's stated hypotheses. The proof covers arbitrary auxiliary subsets, including mixtures of slots and private edge nodes. The helper proves a factor of a finite bipartite multigraph indexed by `E`; a simple-graph application must instantiate `E` as the subtype of allowed endpoint pairs, or separately prove injectivity of the endpoint-pair map.

The arithmetic argument is mathematically sound, but its saved Lean source contains two concrete multiplication-order mismatches in the small-cut branches. These require repair before a compiler can accept the displayed terms. This is a source-level diagnosis, not a reported compiler failure. The Hall file has no confirmed API mismatch from the checked library declarations; it remains uncompiled and cannot be promoted to `kernel_checked` on this review.

## Full Hall-condition audit

Let `L = (X × Fin k) ⊕ E` and `R = (Y × Fin k) ⊕ E`. A left slot `(x,i)` sees exactly private right nodes indexed by edges with left endpoint `x`. A private left node `e` sees its private right counterpart and all `k` right slots of `right e`.

For an arbitrary `U : Finset L`, the draft defines `S` as the first coordinates of `U.toLeft`, `P = U.toRight`, `V = P.image right`, and `Z` as all edge indices with left endpoint in `S` and right endpoint outside `V`. These definitions handle all auxiliary subsets rather than only subsets formed from complete groups of cloned slots.

1. Every slot in `U.toLeft` lies in `S × Fin k`, so `|U.toLeft| ≤ k|S|`. No assumption that all slots of an active original vertex belong to `U` is made or needed.
2. Each `y ∈ V` has a private node `e ∈ P` with `right e = y`. That node sees every slot `(y,i)`. Thus the left component of the neighbor set contains `V × Fin k`, of size `k|V|`.
3. Every `e ∈ P` contributes its private right node to the neighbor set.
4. Every `e ∈ Z` has `left e ∈ S`, hence at least one slot `(left e,i) ∈ U`; that slot sees the private right node `e`. This uses an actual membership witness in `S`, and does not assume an index exists when `k = 0`.
5. The private sets `P` and `Z` are disjoint: membership in `P` forces `right e ∈ V`, while membership in `Z` forces the opposite.

Consequently, `|N(U)| ≥ k|V| + |P| + |Z|`. The assumed cut condition gives `k|S| ≤ k|V| + |Z|`, and `|U| = |U.toLeft| + |P| ≤ k|S| + |P|`. Combining these proves Hall for every `U`.

The final `omega` step only combines these natural-number inequalities; it does not need to reason about products because the cardinality products already occur as established terms in the hypotheses. Equal original side cardinalities imply equal auxiliary side cardinalities. Hall's injection then is a bijection by finiteness.

## Capacity and factor extraction audit

Define an edge index `e` to be selected precisely when its private right node is the image of a left slot. Injectivity then prevents the private left node `e` from mapping to its private right counterpart. Its only remaining legal images are right slots at its right endpoint. Conversely, if the private left node `e` maps to a right slot, surjectivity supplies a preimage of the private right node `e`. The only legal private preimage would be `e` itself, which has already mapped to a slot; therefore the preimage is a left slot. This proves the draft's `selected_iff`.

For each `x`, the `k` left slots yield exactly the selected edges with left endpoint `x`. They yield distinct edge indices by injectivity of the auxiliary bijection. For each `y`, the `k` right slots have distinct private left preimages, and these are exactly the selected edges with right endpoint `y`. The two image equalities in the draft therefore establish both exact degree equations. No matching edge can use one private right node twice, and an edge index is represented once in the extracted `Finset E`.

This addresses the cloning pitfall. For example, with a single original edge and requested degree 2, naive left/right vertex cloning produces a `K₂,₂` auxiliary graph and a two-edge matching that reuses that original edge. The present gadget fails Hall for the two left slots, since they see only one private right node. Its assumed cut condition also fails for `S = {x}, V = ∅`, as required.

With a noninjective endpoint map, two distinct indices of `E` can still represent parallel edges with equal endpoints. That is permitted by the helper statement and is not automatically a simple factor. The simple-graph application must preserve edge identity explicitly.

## Boundary cases and hypotheses

- `k = 0`: both slot types are empty. The identity on private nodes gives an auxiliary bijection, and the selected factor is empty. The proof's membership arguments do not manufacture elements of `Fin 0`.
- Empty balanced sides: an endpoint map `E → X` with `X` empty forces `E` empty; the conclusion is vacuous and valid.
- No positivity of `k`, nonemptiness of the sides, simplicity, or injectivity of endpoint maps is used in the generic sufficient criterion. Positivity and nonempty side size will be required later for reciprocal marginal bounds and distinct matching permutations.
- The cut quantifiers range over every `S : Finset X` and `V : Finset Y`. Neither a density bound restricted to large cuts nor a minimum-degree estimate alone supplies this premise; their connection must be formalized separately.

## Pinned Lean API comparison

I retrieved the following primary Mathlib sources at commit `0df444a360eaa60ab8c11dca51a86af692955474`:

- [`Mathlib/Combinatorics/Hall/Finite.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Hall/Finite.lean), blob `6b8db6870fd34b073d43c8a34a15bf23e43aa708`: `Finset.all_card_le_biUnion_card_iff_existsInjective'` has exactly the implication used, with an explicit family argument and a finite index type.
- [`Mathlib/Data/Finset/Sum.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Sum.lean), blob `047def625ffb406abc3e97b75fc617d168a9ce9d`: `mem_toLeft`, `mem_toRight`, the `disjSum` membership simp lemmas, and `card_toLeft_add_card_toRight` agree with their uses.
- [`Mathlib/Data/Fintype/EquivFin.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Fintype/EquivFin.lean), blob `da18f6fa261c2e24e13d49375d83e60de6a25705`: `Fintype.bijective_iff_injective_and_card (f)` has right-hand side `Injective f ∧ card α = card β`, matching the draft.
- [`Mathlib/Data/Fintype/Card.lean`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Fintype/Card.lean), blob `882bcfa5829eca220faf26d0bee76bf2f055558f`: the cardinality definitions and basic facts checked here agree with the finite-type argument.

Source inspection cannot determine every elaboration, coercion, simplification, or tactic result. The next verification must compile the unchanged Hall bytes first and preserve that log before any repair.

## Arithmetic defect and scope

In the branch `s ≤ h`, `h₂ := mul_le_mul_of_nonneg_left h₁ hs` has type `s * r ≤ s * (r + h - (n - t))`. Therefore `h₂.trans row` has type `s * r ≤ e`. But `h₃` ends at `r * s`, so `h₃.trans (h₂.trans row)` requires definitional equality of `r * s` and `s * r`, which does not hold for abstract reals. The `t ≤ h` branch has the same issue with `r * t` and `t * r`.

A repair can explicitly commute the intermediate product, for example `exact h₃.trans (by simpa [mul_comm] using h₂.trans row)` and the analogous `col` line. This suggestion is not compiled. The mathematical inequalities themselves remain valid, including when `r = 0`, `s = 0`, or `t = 0`; `h` need not be assumed nonnegative in the stated arithmetic lemma.

The arithmetic helper assumes the row, column, and large-cut edge bounds. The Hall helper assumes the resulting full cut inequality. Neither source discharges those graph-counting hypotheses, decomposes the factor into matchings, or integrates a matching subpool into the full guest-injective, cross-guest pair-unique schedule. They therefore do not close `Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2` or the parent tree-packing conjecture.

## Required next steps

Compile the two exact saved files under the pinned runtime lock, repair elaboration errors without changing statements, and obtain fresh independent review tied to repaired hashes. Run root-qualified statement guards and allowed-axiom audits on those exact bytes. Keep the artifacts classified as helpers while the exact seed has a competing pending proof. A complete catalog submission requires the separately assigned exact statement and all current eligibility, checker, and durable-publication gates.
