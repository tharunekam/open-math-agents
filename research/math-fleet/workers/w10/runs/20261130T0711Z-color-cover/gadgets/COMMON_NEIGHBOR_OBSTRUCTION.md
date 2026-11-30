# Common neighbors do not repair the partial-clone construction

## Exact statement

Let G be a finite triangle-free graph with chromatic number k, where
k is at least two. Let S be a nonempty independent vertex set. Write
P(G,S) for the following partial-clone graph:

- keep G and add an original z adjacent exactly to S;
- for each v outside S, add a clone v*, adjacent to every member of
  N_G(v), and also to z when v has no neighbor in S;
- add an apex a adjacent to every clone; clones are mutually independent.

Suppose P(G,S) is k-colorable. Adjoin a new vertex u to G with
N(u)=S, obtaining G'. Then P(G',S) is also k-colorable. Moreover:

1. G' is triangle-free and has chromatic number exactly k.
2. S has a common neighbor in G', namely u.
3. The set T=V(G) minus (S union N_G(S)) is unchanged.
4. A fixed (k−2)-coloring of T extends to a (k−1)-coloring of
   G−S if and only if it extends to such a coloring of G'−S.

Thus the proposed non-extension premise is preserved, including its
nonvacuity or vacuity. A requirement that S have a common neighbor does
not exclude failed instances. Repeating the operation gives arbitrarily
many common neighbors with neighborhood exactly S.

This statement concerns the specified construction. It makes no claim
against the existence of other small graphs or against R2.H2.

## Proof

Choose a proper k-coloring c of P(G,S). Let a denote the apex color and
d the color of z. First, a and d are different.

Indeed, if a=d, every vertex of S avoids a because it is adjacent to z.
Consequently every old original vertex of color a lies outside S and
has a clone. Recolor each such original with the color of its clone.
The replacement colors avoid a because the clones are adjacent to the
apex. This is still a proper coloring of G: no edge has both endpoints
recolored, since the original a-color class is independent; when only
one endpoint is recolored, its clone is adjacent to the other endpoint.
The resulting coloring omits a, contradicting chi(G)=k.

Now compare the two partial-clone outputs. Only the old vertices in S
gain a neighbor when u is added to the input. Those vertices have no
clones, so all previously present clone neighborhoods remain unchanged.
Since S is nonempty, u belongs to N_{G'}(S), and its own clone receives
no extra edge to z. The new output therefore consists of the old output
together with exactly these additions:

- an original u adjacent to S;
- its clone u*, adjacent to S and to the apex.

Color both u and u* by d. Every member of S avoids d because it is
adjacent to z. The apex avoids d because a is different from d. These
are all the new edges, so this extends c to a proper k-coloring of
P(G',S). Restriction colors G', while the retained copy of G supplies
the reverse chromatic inequality. Hence chi(G')=k.

The graph G' remains triangle-free because the new neighborhood S is
independent. No old vertex changes membership in S union N(S), and u
itself lies in N(S), so T is unchanged. Finally, G'−S is G−S plus one
isolated vertex. Any extension to G−S extends further by assigning u
one of the k−1 available colors, and restriction proves the converse.
This proves every assertion.

## Explicit strengthened counterexample

Start with the nine-cycle on vertices 0 through 8 and S={0,3}. Add u=9
with neighbors 0 and 3. This gives a ten-vertex triangle-free graph G'
of chromatic number three, and S has the common neighbor 9.

The set T is still {5,6,7}. Its edge 5−6 prevents a one-coloring, so
the proposed non-extension premise holds. The partial-clone graph has:

- eleven originals, with the newly added z labeled 10;
- eight clones, indexed by old vertices 1,2,4,5,6,7,8,9 and labeled
  11 through 18 in that order;
- an apex labeled 19.

Its clone neighborhoods are:

| Clone | Original neighbors |
|---|---|
| 11 | {0,2} |
| 12 | {1,3} |
| 13 | {3,5} |
| 14 | {4,6,10} |
| 15 | {5,7,10} |
| 16 | {6,8,10} |
| 17 | {0,7} |
| 18 | {0,3} |

A proper three-coloring, in vertex order 0 through 19, is

    (0,1,2,0,2,0,2,0,2,2,2,1,2,1,1,1,1,1,2,0).

The graph has twenty vertices, forty edges, and no triangle. The
retained nine-cycle shows that its chromatic number is exactly three.
It therefore fails to raise the chromatic number despite the common
neighbor condition.

## Certificate scope

`common_neighbor_counterexample.json` contains the exact input, clone
family, and coloring. `verify_common_neighbor_counterexample.py`
reconstructs the transformation and checks every new edge, all
neighborhoods, absence of triangles, the common neighbor, the
non-one-colorable T, and the explicit coloring. The passed report is
`common_neighbor_counterexample_verified.json`.

These are ordinary finite proofs and exact computations. No Lean
kernel check of this particular twenty-vertex graph is asserted.

The addition of u is chromatically redundant. Therefore this example
does not by itself settle a further proposed condition requiring the
input graph to be vertex-critical as well as requiring a common
neighbor. Such a condition needs a separate argument or counterexample.
