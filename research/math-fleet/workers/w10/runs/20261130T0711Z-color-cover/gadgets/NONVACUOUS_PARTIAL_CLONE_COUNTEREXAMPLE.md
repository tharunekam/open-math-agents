# A nonvacuous four-color counterexample to the partial-clone rule

## Exact result

There is a twelve-vertex triangle-free graph G with chromatic number
four and an independent pair S such that:

- S has two common neighbors;
- T=V(G) minus (S union N_G(S)) is a connected five-vertex path, so it
  is two-colorable;
- no two-coloring of T extends to a three-coloring of G−S;
- the specified partial-clone construction P(G,S) is nevertheless
  four-colorable, and therefore does not raise the chromatic number.

The output has twenty-four vertices and seventy-six edges. Its chromatic
number is exactly four because it retains G. This gives a counterexample
even after adding both nonvacuity and the common-neighbor condition to
the proposed premise.

This result concerns the particular construction described below. It
does not refute the existence of some other triangle-free five-chromatic
graph on at most twenty-four vertices, and it does not refute R2.H2.

## The input graph

Start with the Mycielski graph of the five-cycle, using these labels:

- 0,1,2,3,4 form the cycle in that order;
- clone 5+i is adjacent to the two cycle neighbors of i, for each
  i from 0 through 4;
- vertex 10 is adjacent exactly to clones 5,6,7,8,9.

Add vertex 11 adjacent exactly to vertices 5 and 6. The resulting graph
G has twelve vertices and twenty-two edges. It is triangle-free:
the Mycielski construction is triangle-free here, and the two neighbors
of vertex 11 are nonadjacent clones.

Set S={2,7}. These vertices are nonadjacent. Their neighborhoods are

    N(2)={1,3,6,8},       N(7)={1,3,10}.

Thus their common neighbors are exactly 1 and 3, and

    T={0,4,5,9,11}.

The graph induced on T is precisely the path

    9 — 0 — 4 — 5 — 11.

Its two bipartition classes are A={0,5} and B={4,9,11}.

## The non-extension premise holds nonvacuously

Every proper two-coloring of this connected path gives one color to
A={0,5} and the other color to B={4,9,11}. Call those colors A and B.
Assume such a coloring extends to a three-coloring of G−S, and call
the remaining color C.

Vertex 6 is adjacent to vertex 0 of color A and vertex 11 of color B.
It must therefore have color C. But vertex 10 is adjacent to vertex 5
of color A, vertex 9 of color B, and vertex 6 of color C. No one of
the three colors is available at vertex 10. This is a contradiction.

This proof applies to both possible two-colorings of T. In particular,
the premise is not made true by a missing input coloring: T is an
explicit nonempty connected bipartite graph.

## The input has chromatic number exactly four

The retained Mycielski graph of C5 is not three-colorable. To see this
directly, suppose it had a proper three-coloring and let a be the color
of its apex 10. Its clones all avoid a. Recolor every original cycle
vertex of color a using the color of its corresponding clone. The
original a-color class is independent, and each corresponding clone
is adjacent to both original neighbors, so this produces a proper
two-coloring of C5. That is impossible.

The following four-coloring of G supplies the upper bound, in vertex
order 0 through 11:

    (1,0,1,2,0,1,2,1,2,3,0,0).

Every input edge has distinct endpoint colors. Hence chi(G)=4.

## The exact partial-clone output

Adjoin an original z=12 adjacent exactly to S={2,7}. Keep a clone v*
for every old vertex v outside S. Its original neighborhood is N_G(v),
additionally including z if and only if v is in T. Leave the clones
mutually independent and add an apex adjacent exactly to those clones.

Index the ten clones by old vertices 0,1,3,4,5,6,8,9,10,11, and give
them new labels 13 through 22 in that order. The new apex is vertex 23.

| Clone | Old vertex | Original neighbors |
|---|---:|---|
| 13 | 0 | {1,4,6,9,12} |
| 14 | 1 | {0,2,5,7} |
| 15 | 3 | {2,4,7,9} |
| 16 | 4 | {0,3,5,8,12} |
| 17 | 5 | {1,4,10,11,12} |
| 18 | 6 | {0,2,10,11} |
| 19 | 8 | {2,4,10} |
| 20 | 9 | {0,3,10,12} |
| 21 | 10 | {5,6,7,8,9} |
| 22 | 11 | {5,6,12} |

Each displayed set is independent in the new base. The old
neighbors of a clone's original index are independent by triangle
freeness, and the extra z appears only when the neighborhood avoids S.
The construction therefore remains triangle-free.

There are thirteen originals, ten clones, and one apex. There are
twenty-four edges among originals, forty-two edges between originals
and clones, and ten apex edges, giving seventy-six edges in total.

## Explicit four-coloring of the output

Use this coloring:

| Vertices | Colors in the displayed order |
|---|---|
| 0,1,2,3,4,5,6,7,8,9,10,11 | (1,2,0,1,2,0,2,0,1,0,3,3) |
| 12 | 3 |
| 13,14,15,16,17,18,19,20,21,22 | (1,2,1,2,1,2,1,2,3,1) |
| 23 | 0 |

The first row properly colors the retained input. The new original 12
has color 3 and its two neighbors 2 and 7 have color 0. Every clone
avoids all colors in its listed original neighborhood. Every clone
also avoids the apex color 0. These checks cover every edge of the
output graph, so it is four-colorable. The retained input G is
four-chromatic, proving that the output has chromatic number exactly
four as well.

The full color-cover criterion records the failure equally directly.
For apex color 0, each clone neighborhood would have to contain all
three other colors in order to serve that requirement. In the table's
order, the respective missing colors can be chosen as

    (1,2,1,2,1,2,1,2,3,1).

No clone neighborhood covers this particular coloring and apex color.

## What this resolves and what remains separate

The counterexample rules out the proposed general repair that merely
adds the existence of a (k−2)-coloring of T. It still fails when S has
common neighbors and T is a connected path, already at k=4.

The valid repaired theorem for k=3 uses a special fact unavailable here:
T is then independent, and certain problematic vertices of T must be
isolated. Here T has edges, and its fixed bipartition interacts with
vertices 6 and 10 to prevent extension, while the partial-clone graph
still has the displayed four-coloring.

The input is not vertex-critical because deleting vertex 11 leaves
the four-chromatic Mycielski graph. This example does not settle a
separate proposed repair that also requires vertex-criticality.

## Reproducible certificate

`NONVACUOUS_PARTIAL_CLONE_COUNTEREXAMPLE.json` stores the exact input
edges, S, T, a two-coloring of T, all clone neighborhoods, and the input
and output four-colorings. The checker
`verify_nonvacuous_partial_clone_counterexample.py` reconstructs the
graphs from the rule and verifies all claims. It checks the short
forced-color obstruction for both two-colorings of T, and independently
exhausts three-colorings of the retained Mycielski graph as a finite
check of its lower chromatic bound. Its passed report is
`nonvacuous_partial_clone_counterexample_verified.json`.

The proof above does not depend on the search that discovered the
example. These are ordinary finite proofs and exact computations;
no Lean kernel verification of this particular graph is asserted.
