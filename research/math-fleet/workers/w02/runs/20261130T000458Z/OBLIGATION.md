# W02 exact obligation and checked helper scope

## Exact catalog target

`Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.H2`

The exact declaration is `OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R1.H2`, defined by the unchanged source in `SeedReduction.lean` (Git blob `66668b714da69477fcc672afcba8906d04f32be6`). Source: [upstream reduction at 6964e14170378518bcaf9897d5b380033ae1a749](https://github.com/lefttosolve2/open-math-agents/blob/6964e14170378518bcaf9897d5b380033ae1a749/reductions/Erdos743.erdos_743.variants.almost_linear_degree.R2.H1.R1.lean).

For every real `0 < μ ≤ 1`, the obligation chooses `q > 0`, then for every `0 < p < q` chooses `d > 0`, and works for all sufficiently large natural `n`. For arbitrary guest cores `C`, parent-host maps `host`, outgoing host sets `D`, and guest destination sets `A`, it assumes the nine displayed balance, degree, weight, codegree, overlap and total-load estimates in the exact source. Its conclusion is a family of embeddings `g k` from each guest's omitted vertices into `Fin n`, with `g k x ∈ D (host k x) ∩ A k`, and with `host k x = host l y` and `g k x = g l y` implying `k = l`. The embedding type enforces injectivity separately within every guest; the final condition prevents reuse of a host/destination pair across guests.

This target depends on the imported parent reduction `OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2`. Completing it requires a proof of this exact proposition under the original quantifier order and all nine original estimates, a root-qualified source guard, allowed-axiom audit, exact-byte independent review, current unmodified official checker, and a fresh complete eligibility audit. A local regular factor is insufficient.

## Ownership and availability

Full SHA256 sharding maps the exact case-sensitive ID to w02. This run acquired worker generation 2 and target generation 1 using the unmodified coordinator and branch-head CAS/readback. Target purpose was `track`: verification of the existing helper and tracking of pending PR112729, not a competing exact-proof attempt. No external claim was requested or held.

[PR112729](https://github.com/lefttosolve2/open-math-agents/pull/112729) remains open and unmerged at `f61f3dec97c2307f0ec233eb6776d079c390b475` and changes the exact proof file. The status-list and PR-workflow queries return no entries; these are not compilation or rejection verdicts. Do not duplicate the submission or edit another author's branch. The bounded alternative audits record solved, occupied, trivial, or genuinely hard/open exclusions; failed site reads remain inconclusive about active claims.

## Checked helper statements

`HourlyFactorResearch.cut_arithmetic` assumes nonnegative cut sizes, positive ambient size, nonnegative proposed degree and edge count, upper bounds on both cut sizes, two small-cut counting inequalities, and a large-cut product inequality. It proves the real cut bound `r * (s + t - n) ≤ e`. The row/column counting inequalities remain hypotheses; the helper does not prove them from a graph.

`FleetFactor.exists_factor` works for finite types `X`, `Y`, and edge indices `E`, endpoint maps `left : E → X` and `right : E → Y`, and natural `k`. Assuming equal side cardinalities and, for all finite `S ⊆ X` and `V ⊆ Y`,

`k * |S| ≤ k * |V| + |{e : left e ∈ S and right e ∉ V}|`,

it constructs a finite set of edge indices with exactly `k` selected indices at every left and every right vertex. Its full arbitrary-subset Hall condition is proved before applying Hall and extracting the factor. The private node for each edge index enforces capacity one. For a simple graph, instantiate `E` as the subtype of allowed endpoint pairs; arbitrary endpoint maps otherwise permit parallel indexed edges.

Boundary cases `k = 0`, empty balanced sides, and partial groups of slots are included. All original helper theorem signatures and the neighbor definition remain unchanged; only imports, proof elaboration and explanatory comments were repaired.

## Research relation and remaining mathematics

Primary source: Allen, Böttcher, Clemens and Taraz, [Perfectly packing graphs with bounded degeneracy and many leaves, arXiv:1906.11558v1](https://arxiv.org/html/1906.11558v1), Lemma 20, Algorithm 3, Claims 22–24 and the final algorithmic discussion. Lemma 20 states a marginal bound for the uniform distribution over all perfect matchings; a regular-factor decomposition instead supplies a suitable distribution supported on a subpool. The paper's final algorithmic discussion explicitly notes that a suitable distribution suffices. This is known mathematics, not a new tree-packing result.

Still required for the factor route: discharge the cut-counting hypotheses from the local graph estimates; retain simple-edge identity; decompose a positive regular factor into edge-disjoint perfect matchings; prove the reciprocal marginal bound with its positivity hypotheses; and integrate a legal subpool into the global schedule, proving all guest injection and cross-round collision bounds. No one of these intermediate steps establishes H2 by itself.

## Blocker and restart condition

The exact seed is occupied by a pending proof. Keep the checked helpers as research artifacts while it remains pending; if its proof merges, record closure and do not submit a duplicate. If it is rejected or withdrawn and the target remains open, first refresh the exact-file, reduction-closure, active-claim and AGY audits before taking development ownership. A separately eligible substantive w02 leaf may be selected only after its exact statement and fresh availability are established. Current alternative evidence does not certify such a leaf.

The restored runtime supports the recorded narrow imports and all recorded checks. The complete `Mathlib` aggregate and formal-conjectures checkout are not installed. Original `import Mathlib` runs failed because the aggregate object was absent, not because the kernel had checked the original proof bodies. Native static-link libraries and editor `.ilean` files were removed from the newly downloaded toolchain for disk capacity after building the cache executable; the compiler binary, shared libraries, all `.olean` companions and `.ir` files remain unchanged. Preserve the successful narrowed-source hashes and do not describe this as a full official-checker runtime.
