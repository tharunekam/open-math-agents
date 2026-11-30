# No compression of the primary witness using at most three edge deletions

## Exact statement

Let `H` be the explicit 42-vertex, 225-edge, triangle-free six-chromatic
extension in `witness25_cover_optimum_certificate.json`, SHA256
`3d4aa5360299e0570f76156ef2db076a42c426e22d1fb1fcc17bed0e51074497`.

Choose any set `D` of at most three edges of `H`. Choose any two distinct
vertices `u,v` that are nonadjacent in `H-D`, and identify them, retaining
every remaining edge and coalescing duplicate edges. If the resulting
41-vertex graph is triangle-free, it is five-colorable.

This statement includes pairs that were adjacent in `H`, provided their
joining edge is deleted and charged to the three-edge budget. It does
not silently discard an edge-loop for free. It permits deletions anywhere
in the original graph, including a mixture of incident spokes and edges
away from the identified pair.

This is a complete exclusion of the stated bounded modification family
for one exact parent graph. It does not exclude four or more deletions,
edge additions or rewiring, a different parent, multiple identifications,
or unrelated 41-vertex graphs. It is an ordinary finite certificate,
not a Lean proof of the instance or a global graph-order lower bound.

## Why a finite list of 252 cases is complete

Fix a pair `u,v`. If `uv` is an original edge, it is a mandatory deletion.
Consider all original length-three paths

\[
u-x-y-v
\]

with distinct endpoints and internal vertices. A triangle created by
identifying `u,v` consists of the merged vertex together with `x,y`.
Its three edges survive exactly when one such path has all three edges
present after deletion. Both incident edges cannot originate at the
same endpoint: that would already be a triangle in the original
triangle-free graph.

Therefore, after deleting the mandatory joining edge if present, the
quotient is triangle-free exactly when the other deletions hit every
three-edge path between the pair. No triangle can arise away from the
merged vertex because the remaining original graph is a subgraph of `H`.

Every edge-deletion set hitting these paths contains an
inclusion-minimal hitting set. Removing superfluous deletions only adds
edges back to the quotient. If the quotient from this minimal deletion
set is five-colorable, its spanning subgraph from the larger deletion
set inherits the same coloring. Hence it suffices to enumerate all
inclusion-minimal path-hitting sets within the budget.

The enumeration branches on one unhit three-edge path and includes each
of its three edges in turn. Every hitting set must choose at least one,
so this branching is exhaustive. The budget bounds the depth; duplicate
states and nonminimal completed sets are removed. Both the producer and
the separate checker run this finite construction for every unordered
vertex pair, including originally adjacent pairs.

The exact case counts are:

| Deleted edges | Minimal cases |
|---:|---:|
| 1 | 6 |
| 2 | 55 |
| 3 | 191 |
| **Total** | **252** |

These cases involve 74 distinct vertex pairs. No originally adjacent
pair admits a triangle-free quotient within this budget, but such pairs
were included in the exhaustive check. Cases with a different pair or
a superfluous deletion are handled by the same completeness argument;
they are not omitted because of a search timeout.

## Literal evidence and checker

For every one of the 252 cases, the certificate records the chosen pair,
every deleted original edge, the full quotient vertex map, the exact
edge count and edge-list hash, and all 41 entries of a proper five-coloring.
There are no unknown or merely timed-out rows.

The standalone checker reconstructs each quotient from the frozen parent
edges, checks triangle-freeness, checks its exact edge hash, and checks the
literal color inequality on every surviving edge. It checks 54,432 edge
color inequalities across the 252 graphs. It then independently enumerates
the complete minimal-transversal family using set states and a different
path traversal, and verifies exact equality with the certificate's cases.

| File | SHA256 |
|---|---|
| `witness42_primary_mixed3_search.json` | `f35ad88c7655a9423463d5bc41dc1c68eefb33370992646f6a63638ab9557530` |
| `verify_bounded_identification_modifications.py` | `10086ec493a131cae203242d4216fbe73abb5190483b2856382f185bbf1729d6` |
| `witness42_primary_mixed3_verified.json` | `dad910a4feee0a0608a75b0f7cad9c4a6af4c9d9861f20b625379c262c07d9e8` |

Run:

```sh
python verify_bounded_identification_modifications.py \
  witness25_cover_optimum_certificate.json \
  witness42_primary_mixed3_search.json \
  witness42_primary_mixed3_verified.json
```

The checker uses only the Python standard library. It imports no
discovery program or coloring solver. The displayed five-colorings,
graph reconstruction, and complete path-transversal enumeration are
sufficient to prove the bounded exclusion. The search producer is
`bounded_mixed_identification_search.py`, SHA256
`0373947e6218d0892a6e013ba4e1c1fd64384b3cba3553d67c5bbe19038938a4`;
its internal optimizer/oracle statuses are not trusted by the checker.
