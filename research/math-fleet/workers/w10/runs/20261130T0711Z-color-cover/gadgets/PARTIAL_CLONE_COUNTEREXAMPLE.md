# An explicit failure of the partial-clone generalization

## Exact result and scope

The partial-clone transformation below does not always raise chromatic
number, even under the proposed non-extension condition. On the
nine-cycle with the independent set S={0,3}, it produces an eighteen-vertex
triangle-free graph with chromatic number exactly three, although the
intended new chromatic number is four.

This is a counterexample to the specified transformation. It is not a
counterexample to the bare assertion that some other triangle-free
four-chromatic graph exists on at most eighteen vertices, and it is not
a counterexample to R2.H2.

The proof is fully explicit: every added neighborhood is listed, a proper
three-coloring of all eighteen vertices is given, and the original odd
cycle remains present.

## Why this is the relevant construction to test

The repository's existing successful twelve-vertex base is obtained from
the Grötzsch graph by adjoining a vertex adjacent to its old clones 5 and 7.
Its nine stored clone neighborhoods agree, as an unordered family,
with the rule below. Thus this test addresses an actual extrapolation of
that finite success.

The primary source cited by Goedgebeur for the forty-four-vertex example
is [Droogendijk's original post](https://math.stackexchange.com/questions/1561029/a-triangle-free-6-chromatic-graph-with-44-vertices).
Its author-added 2018 correction withdraws the proposed general theorem
without further conditions. The post's condition concerns a triangle-free
k-chromatic G and independent S of size t<k: no (k−2)-coloring of the
vertices outside S and its neighborhood extends to a (k−1)-coloring of
G−S. The proposed order is 2|G|+2−t.

The finite counterexample below independently pinpoints the failure of
this natural partial-clone rule. We do not rely on the author's warning
as the proof.

Existing owner-repository example:
[COLOR_COVER.md](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/COLOR_COVER.md),
blob 40d0dc94456d688dfce1dee5e89c11d1c29eaa78.

## The precise transformation

Given G and an independent vertex set S, write

T = V(G) minus (S union N_G(S)).

Perform these steps:

1. Retain every vertex and edge of G.
2. Add one new original vertex z adjacent exactly to S.
3. For each old vertex v outside S, add a clone whose original
   neighborhood is N_G(v), additionally including z exactly when v is
   in T.
4. Leave all clones mutually nonadjacent.
5. Add an apex adjacent to every clone and to no original vertex.

There are n+1 originals, n−t clones, and one apex, so the order is
2n+2−t.

For triangle-free G, this transformation is triangle-free: ordinary
neighborhoods are independent; z is added to a clone neighborhood only
when that neighborhood avoids S. Consequently every clone neighborhood
is independent in the new base.

For the repository's Grötzsch example, S={5,7} and
T={0,2,6,8,9}. Direct regeneration gives exactly the nine stored
neighborhoods. This agreement was checked against
witness_22.json at the same pinned owner-repository snapshot.

## Input satisfying the proposed condition

Let G=C9, with vertices 0,...,8 in cyclic order, and let

S={0,3}, k=3, t=2.

The graph G is triangle-free and exactly three-chromatic. S is independent
and t<k. Its combined neighborhood is

N_G(S)={1,2,4,8},

so

T={5,6,7}.

The induced graph on T is the path 5−6−7. In particular it contains edge
5−6 and has no one-coloring. Therefore no one-coloring of T can extend
to a two-coloring of G−S: the proposed non-extension condition holds.

Notice that the condition is vacuous in this example because its input
one-coloring does not exist. That is permitted by the stated condition;
there is no omitted existence premise in the finite check.

## The eighteen-vertex output

Label the new original z by 9. The base graph has the nine cycle edges
and the two additional edges 9−0 and 9−3.

The seven clones are indexed by the old vertices 1,2,4,5,6,7,8, in that
order. Label them 10,...,16. Their neighborhoods are:

| New clone | Old vertex it clones | Original neighbors |
|---|---:|---|
|10|1|{0,2}|
|11|2|{1,3}|
|12|4|{3,5}|
|13|5|{4,6,9}|
|14|6|{5,7,9}|
|15|7|{6,8,9}|
|16|8|{0,7}|

Vertex 17 is the apex and is adjacent exactly to 10,...,16.

The output has eighteen vertices and thirty-five edges. Every displayed
neighborhood is independent, and the graph has no triangle.

## An explicit proper three-coloring

Assign the following colors:

| Vertices | Colors in the displayed order |
|---|---|
|0,1,2,3,4,5,6,7,8|(0,1,2,0,2,0,2,0,2)|
|9|2|
|10,11,12,13,14,15,16|(1,2,1,1,1,1,1)|
|17|0|

The cycle edges join distinct colors. Vertex 9 has color 2, while its
neighbors 0 and 3 both have color 0. Clone 11 has color 2 and neighbors of
colors 1 and 0. Every other clone has color 1 and a neighborhood using only
colors 0 and 2. Finally, all clones avoid the apex color 0.

Thus the entire output graph is three-colorable. Since the original
nine-cycle remains as a subgraph, it is not two-colorable. Its chromatic
number is exactly three.

The checked color-cover criterion exposes the same failure directly.
Take the displayed base coloring and apex color 0. A covering neighborhood
would need both colors 1 and 2. Every neighborhood except that of clone 11
misses color 1; clone 11's neighborhood misses color 2. Therefore the
specified seven-member family is not a color cover.

## The exact recoloring error

In the hypothetical recoloring argument, the apex color is 0 and the new
original color is 2. To obtain only k−2=1 colors on T, the argument would
need to remove both colors 0 and 2 from its vertices.

Replacing the colors of vertices 5,6,7 with those of their corresponding
clones 13,14,15 sends all three vertices to color 1. The edges 5−6 and 6−7
then become monochromatic.

The valid Mycielski proof recolors one independent color class at a time.
Here the attempted replacement acts on two color classes whose union
contains edges. Clone independence does not force distinct replacement
colors at those adjacent original vertices.

A valid repaired construction needs an additional condition or a
different coloring argument that controls these adjacent simultaneous
replacements. The non-extension condition by itself does not do so.

## Exact certificates and independent check

The data file is partial_clone_counterexample.json.
The checker verify_partial_clone_counterexample.py rebuilds the graph
from the stated transformation and verifies:

- the independent set S and its size;
- the exact set T and the edge that prevents its one-coloring;
- every generated clone neighborhood;
- symmetry, absence of loops, and zero triangles;
- all thirty-five edge-color inequalities;
- the retained odd cycle;
- an explicit missing required color for every clone;
- both failed recoloring edges.

Its passed output is partial_clone_counterexample_verified.json.

A separate reviewer independently regenerated the construction, checked
all edges and colors, and additionally exhausted all 512 two-colorings
of the retained nine-cycle. The separate review record is
PARTIAL_MYCIELSKI_COUNTEREXAMPLE_REVIEW.json.

These are ordinary finite proofs and computations. No Lean kernel
verification of this particular eighteen-vertex graph is asserted.

