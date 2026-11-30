# Exact cover minimum for the bridge at vertices 22 and 23

## Result and scope

Let `G22` be the exact repository graph bound below. Add four vertices in
order, with these neighborhoods among previously existing vertices:

| New vertex | Neighborhood |
|---|---|
| 22 | {16,17} |
| 23 | {10,11} |
| 24 | {6,8} |
| 25 | {22,23} |

Call the resulting graph `B`. The portable certificate proves

\[
|V(B)|=26,\qquad |E(B)|=78,\qquad \chi(B)=5,
\qquad B\text{ is triangle-free},\qquad \tau(B,5)=16.
\]

Here an independent family `I_1,...,I_m` covers `B` at palette five if,
for every proper coloring `c : V(B) -> {0,1,2,3,4}` and every apex color
`a`, at least one member contains a vertex of every color other than `a`.
Every independent subset of `B` is permitted; this is not a restriction to
neighborhoods or to the family that generated the starting seed.

Consequently, a six-chromatic clone-and-apex extension of this **fixed** base requires at
least `26+16+1=43` vertices. The certificate supplies such an extension on
43 vertices and 227 edges, with chromatic number exactly six. Adding this
bridge to the earlier 25-vertex base does not improve its extension order
42. No assertion about other 26-vertex bases, the unrestricted minimum
order of six-chromatic triangle-free graphs, or the asymptotic `R2.H2`
statement follows from this fixed-base result.

This is an ordinary exact finite proof. It is not a Lean proof of the
finite instance and does not change the catalog acceptance status of H2.

## Frozen input and portable files

The retained `G22` is the owner repository's existing witness:

- Repository: `tharunekam/open-math-agents`.
- Commit: `d8effeb0081765561a56872267dbde2c8e870aee`.
- Path:
  `research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/witness_22.json`.
- Git blob: `fd32c37c435b28f8ea52cbf240649e74e5f2f4bc`.
- SHA256: `2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b`.

The complete proof needs these files, together with those frozen input
bytes in `repository_witness_22.json`:

| File | Contents | SHA256 |
|---|---|---|
| `witness26_22_23_optimum_certificate.json` | Exact graph, all 188 maximal independent sets, 451 actual coloring requirements, literal integer weights, and the 16-member upper family | `a1614568a44aa642af30686e8b9eafba31a9717d3bef67e2e90a7047cda0ffef` |
| `witness26_22_23_branch_proof.json` | Complete 2,405-node rejection tree for covers of size at most 15 | `a33f9771a0ea9515b587b1c78be2c17dd229b540a8810651b80b45054a119b60` |
| `verify_integer_cover_optimum.py` | Standard-library-only exact checker | `2000b63e8e1b3a4efb2fbe01d1e1ae1894674c3131fdd81e22ba5a0c89e96c91` |

Run:

```sh
python verify_integer_cover_optimum.py \
  witness26_22_23_optimum_certificate.json \
  witness26_22_23_optimum_verified.json
```

The 153,600-row discovery history, numerical optimization, floating point
weights, source-row subsumption, and C++ search program are not inputs to
this checker. The certificate retains only requirements actually used by
the proof, plus all 93 positively weighted requirements. Each retained
requirement has its full 26-entry proper coloring and its apex color.

## Reduction to a finite hitting-set problem

The checker enumerates all independent subsets by complete binary
include/exclude choices. It recomputes, rather than assumes, the complete
list of 188 maximal independent sets.

Every independent set in a finite graph extends to a maximal one.
Replacing a family member by a larger independent set cannot destroy a
covered coloring requirement. Therefore a cover with at most 15 arbitrary
independent members would yield a cover with at most 15 members from this
complete maximal-set universe. Duplicate members may be removed.

For each retained proper-coloring/apex row `r`, the checker recomputes its
support `A_r`: precisely those maximal independent sets that contain all
four colors other than that row's apex color. A genuine cover must hit
every one of these supports. Completeness of the 451-row list as a list of
all colorings is neither asserted nor required. These are actual necessary
requirements; proving that no small family meets this finite subset is
already a valid lower bound for the full cover problem.

## Exact integer branch proof

A node records a selected family `C`, an available item set `P`, and a
remaining budget `s`. All weights are nonnegative literal integers. For
the weighted rows not yet hit by `C`, define

\[
W=\sum_{r:C\cap A_r=\varnothing}w_r,
\qquad
d_i=\sum_{r:C\cap A_r=\varnothing,\ i\in A_r}w_r,
\qquad D=\max_{i\in P}d_i.
\]

A completion of at most `s` items can meet total unmet weight at most
`sD`, since summing the selected items' charges may overcount a row but
cannot undercount a row that they meet. Hence `W>sD` rejects a node.

More strongly, a completion containing a particular item `i` can meet
total unmet weight at most

\[
d_i+(s-1)D.
\]

Thus any item for which this quantity is less than `W` may be removed
from `P`. Removing several such items using the same pre-removal value of
`D` is safe: that value still bounds every remaining item and merely
weakens later bounds. The checker uses Python integers, so no fixed-width
overflow or floating comparison enters this argument.

After these certified removals, the proof uses only three node kinds:

1. **Empty requirement.** A literal unmet support has no available item.
   No completion can hit it.
2. **Disjoint-support packing.** More than `s` literal unmet supports have
   pairwise disjoint nonempty intersections with `P`. They require more
   than `s` distinct chosen items.
3. **Exhaustive branching.** Choose a literal unmet support `A_r` and list
   every item in `A_r intersect P`, in a fixed order. Every completion
   must contain one of these items. Branch on its first selected item;
   earlier items are excluded in later branches. This partitions all
   possible completions and decrements the remaining budget by one.

The checker also supports the elementary zero-budget and weighted-bound
leaves, although this particular trace does not need them. It verifies
that every listed branch has all required children, every node is visited
exactly once, and no unreachable proof material is ignored.

The full trace has 986 branch nodes, 1,116 empty-requirement leaves, and
303 disjoint-support leaves. Its exact weighted exclusions remove 89,651
items across the different search states. All 2,405 nodes are checked.
The root rejects budget 15, proving `tau(B,5) >= 16`.

The 93 positive weights sum to 14,341,929; the maximum initial charge is
999,999. The single root weighted inequality by itself gives only the
lower bound 15. The complete integer branch tree supplies the stronger
lower bound 16; the stronger conclusion is not being inferred by rounding
the root fractional value.

## Matching upper bound and exact chromatic numbers

The certificate gives 16 explicit independent sets. The checker builds
the actual extension: retain `B`, add one clone adjacent exactly to each
listed set, then add an apex adjacent to all clones. It reconstructs all
227 edges and checks triangle-freeness directly.

The supplied proper five-coloring of `B` extends to a proper six-coloring
by assigning all clones the new sixth color and assigning the apex an
old color. Separately, a complete dynamic search rejects every proper
five-coloring of the 43-vertex extension. There is no time or node cutoff.
The search fixes the apex color to zero, which loses no coloring because
palette names are interchangeable. At each step it tries every available
already-used color and one representative of the unused colors; unused
names remain interchangeable under the partial assignment.

If a proper five-coloring of `B` and an apex color were missed by all 16
sets, each clone could be assigned a missing non-apex color. Together
with that base coloring and the chosen apex color, this would properly
five-color the extension. The complete rejection therefore proves that
the 16 sets cover every proper coloring requirement, establishing the
matching upper bound.

Finally, `B` retains the frozen `G22` as an induced subgraph. The checker
independently rejects four-colorings of that source graph and checks the
explicit five-coloring of `B`. Thus the base has exact chromatic number
five, while the actual extension has exact chromatic number six.
