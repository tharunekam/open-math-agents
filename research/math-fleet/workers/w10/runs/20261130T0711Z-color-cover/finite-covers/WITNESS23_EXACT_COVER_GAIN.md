# One added original saves two clones: an exact finite cover gain

## Result

Let G be the frozen 22-vertex repository graph whose unrestricted cover
minimum is tau(G,5)=22. Add one vertex z=22 adjacent exactly to the old
vertices 16 and 17, obtaining F. Then

    |F|=23,       chi(F)=5,       tau(F,5)=20.

Thus the least independent-clone-and-apex extension over G has order
22+22+1=45, while the least such extension over F has order
23+20+1=44. One extra original vertex reduces the necessary clone
count by exactly two and the total construction cost by exactly one.

Both cover minima allow arbitrary independent sets. The lower bound
does not restrict the possible clone neighborhoods to the particular
family used to obtain the upper bound.

The resulting 44-vertex graph is triangle-free and exactly
six-chromatic. This is a concrete finite budget gain for this specified
change of base. It is not a claim that 44 is the minimum possible order
of a six-chromatic triangle-free graph, nor a claim that this familiar
graph order is new. No asymptotic conclusion or solution of R2.H2 is
asserted.

## Exact input and added vertex

The old graph is [witness_22.json](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/witness_22.json)
at commit `d8effeb0081765561a56872267dbde2c8e870aee`, Git blob
`fd32c37c435b28f8ea52cbf240649e74e5f2f4bc`. Its exact bytes are retained
as `repository_witness_22.json` and checked against that identity.

Vertices 16 and 17 are nonadjacent. Their old neighborhoods are

    N_G(16)={1,3,6,8,11,21},
    N_G(17)={1,4,6,9,11,21}.

The new vertex has neighborhood {16,17}. Consequently the new graph
remains triangle-free and has 72 edges. The stored five-coloring of G
gives both 16 and 17 color 4, so assigning the new vertex color 0
provides a five-coloring of F. The retained five-chromatic graph G
provides the matching lower bound, proving chi(F)=5.

This is not false-twin duplication: no old vertex has the new
two-element neighborhood. The exact decrease in tau is consistent
with the already proved invariance for actual false-twin duplication.

## A concrete family of twenty independent sets

Write S={16,17} and

    T={0,2,5,7,10,12,13,14,15,18,19,20}.

This is exactly V(G) minus (S union N_G(S)). For each old vertex
v outside S, choose the independent set

    I_v = N_G(v) union {22}    if v is in T,
    I_v = N_G(v)               otherwise.

There are twenty such sets. Ordinary neighborhoods are independent
because G is triangle-free. For v in T, N_G(v) avoids S, so the new
vertex 22 has no neighbor in N_G(v), and adjoining it
preserves independence. The certificate lists every set literally.

The associated extension has the 23 vertices of F, twenty independent
clones, and one apex. It has 44 vertices and 232 edges. It is
triangle-free because F is triangle-free and all clone neighborhoods
are independent.

## Complete upper-bound verification

The extension graph has no proper five-coloring. A complete finite
coloring search verifies this in 863,914 nodes, with no node or time
cutoff. The portable verifier recomputes forbidden colors directly
from the graph at each recursive step; it does not import the faster
incremental oracle that discovered the example.

Fixing the apex color to 0 loses no possible coloring because any
proper coloring can have its color names permuted. At each later
branch, the search tries every available color already used and one
representative of the unused colors. Unused colors are interchangeable,
so this normalization is exhaustive. All branches are closed before
the search reports that no coloring exists.

If the twenty sets failed the color-cover condition for some proper
five-coloring of F and some apex color, each clone could take a missing
non-apex color from its original neighborhood. Together with that
base coloring and apex color, this would give a proper five-coloring
of the extension. The exhaustive rejection therefore proves that the
twenty sets form an actual independent cover.

Conversely the extension is six-colorable: retain the explicit
five-coloring of F, give every clone the fresh sixth color, and give
the apex color 0. The verifier checks this coloring on every edge.
Thus its chromatic number is exactly six, and tau(F,5)≤20.

## A matching lower bound for every independent cover

The verifier enumerates all 4,953 independent subsets of F and finds
exactly 87 maximal independent sets. The certificate supplies twenty
proper five-coloring/apex-color requirements. The eligible maximal
independent set indices for those requirements are:

| Requirement | Apex color | Eligible maximal independent set indices |
|---|---:|---|
| 1 | 0 | {59,62,66,67} |
| 2 | 0 | {3,8,26,36} |
| 3 | 3 | {41,47} |
| 4 | 1 | {10,38,50} |
| 5 | 2 | {18,19,55,56} |
| 6 | 4 | {71,76} |
| 7 | 0 | {58,61,65} |
| 8 | 3 | {0,6,11,14} |
| 9 | 4 | {44,85,86} |
| 10 | 0 | {45,48,54,68} |
| 11 | 3 | {2,7,20,23} |
| 12 | 4 | {46,83,84} |
| 13 | 0 | {16,29,52,53,63,64} |
| 14 | 0 | {21,22,30,31,33,34,35} |
| 15 | 1 | {4,9,12,49} |
| 16 | 0 | {43,82} |
| 17 | 3 | {69} |
| 18 | 3 | {70,77} |
| 19 | 0 | {5} |
| 20 | 0 | {25,32,73,79} |

Indices start at zero in the increasing vertex-bitmask ordering. All
twenty eligible families are nonempty and pairwise disjoint. Every
independent set extends to a maximal independent set, and extending
it preserves every color-hitting requirement it satisfies. Therefore
one independent set can satisfy at most one of these twenty
requirements. A valid cover must satisfy all twenty and hence has at
least twenty members. This proves tau(F,5)≥20.

Together with the actual twenty-member cover, this gives the exact
minimum tau(F,5)=20.

## Reproducible files and scope

- `witness23_cover_optimum_certificate.json` contains the exact added
  vertex, complete base and extension edge sets, all 87 maximal
  independent sets, twenty color requirements, and the upper family.
- `verify_witness23_cover_optimum.py` uses only that certificate, the
  frozen repository input, and the Python standard library.
- `witness23_cover_optimum_verified.json` records the passed complete
  check, including both independent-set and coloring-search counts.

The search seeds and discovered coloring requirements are retained
separately. No floating-point optimizer result is needed for the final
lower bound, and no unproved general partial-clone criterion is used
for the upper bound. The upper bound is checked on the actual finite
extension graph.

This finite certificate is an ordinary exact computation with an
explicit mathematical argument. The general cover theory is
kernel-checked, but this particular finite instance has not been
submitted as a Lean proof.
