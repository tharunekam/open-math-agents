# Exact deletion and homomorphic-compression obstructions

## The tested graphs

Three independently certified six-chromatic triangle-free extensions
have order 42:

| Parent finite certificate | Edges | Nonadjacent vertex pairs |
|---|---:|---:|
| `witness25_cover_optimum_certificate.json` | 225 | 636 |
| `witness26_13_19_optimum_certificate.json` | 230 | 631 |
| `witness26_12_18_optimum_certificate.json` | 228 | 633 |

For all three graphs, every nonadjacent pair has a literal length-three
path between its endpoints. Thus every identification of two
nonadjacent vertices creates a triangle. The primary 225-edge graph
and the 228-edge alternative have additionally been checked vertex by
vertex: every one of their 42 single-vertex deletions has an explicit
proper five-coloring.

The data exclude the specified local reductions. They do not establish
that 42 is the minimum order of a six-chromatic triangle-free graph.

## A stronger homomorphism statement

The path certificates prove more than the failure of one identification.
Let A be a simple graph in which every pair of distinct nonadjacent
vertices u,v is joined by a path u−x−y−v of length three. Then every
graph homomorphism from A to a triangle-free simple graph B is
injective.

To prove this, suppose f(u)=f(v) with u different from v. If u and v
are adjacent, their edge would map to a loop, impossible in a simple
graph. Otherwise use the stated path. Its three edges map to

    f(u)−f(x),       f(x)−f(y),       f(y)−f(v)=f(y)−f(u).

Adjacent endpoints cannot coincide in a simple target, so these edges
form a triangle on three distinct target vertices. That contradicts
triangle-freeness. Hence f is injective.

It follows that none of the three tested 42-vertex graphs has a
triangle-free homomorphic image on fewer vertices. This excludes any
loopless homomorphic compression, not only a single pair merge.
It does not exclude obtaining a smaller graph after deleting or changing
edges, since those operations need not preserve a homomorphism from
the original graph.

## Literal identification certificates

For each nonadjacent pair {u,v}, the data provide an edge x−y such that
x is adjacent to u and y is adjacent to v. Thus u,x,y,v is the required
length-three path. The verifier checks that its four vertices are
distinct, checks all three actual edges, and checks that the list of
pairs is exactly the complete nonedge set of the parent graph.

The files use prefixes `witness42_primary`, `witness42_alternative`,
and `witness42_weighted`. Each has an
`_identification_probe.json` file containing the literal witnesses.
`verify_identification_obstructions.py` checks them against the exact
parent certificate and writes an `_identifications_verified.json`
report. No coloring solver or heuristic result is needed to verify
these obstruction lists.

## Vertex-criticality

The 225-edge graph has 42 stored proper five-colorings, one for every
single-vertex deletion. The same is true of the 228-edge graph.
Every coloring is checked against all edges that survive that deletion.
Because each parent has exact chromatic number six, the existence of
these colorings proves vertex-criticality. In fact each vertex-deleted
graph has chromatic number exactly five: if it were four-colorable,
the removed vertex could use a fresh fifth color, contradicting the
parent's chromatic number six.

The primary data are in `witness42_vertex_deletion_probe.json`, checked
by `verify_witness42_vertex_critical.py`. The 228-edge alternative uses
`witness42_weighted_vertex_deletions.json`, checked by
`verify_vertex_deletion_colorings.py`.

## Deleting an old original from the 25-vertex base

A separate proposed route was to delete an old original from the
25-vertex base and then choose a new unrestricted cover. Every one
of its 22 old-original deletions has an explicit four-coloring.
Consequently none retains chromatic number five.

There is also a direct reason for this outcome once the old core's
criticality is known. The three added originals are mutually
independent and each has degree two. Any four-coloring of an old
core with one vertex deleted can be extended to all three added
vertices: each forbids at most two colors, and the added vertices
have no edges between them.

More strongly, any independent-clone-and-apex extension of one of
these four-colorable 24-vertex bases is at most five-colorable.
Use its four-coloring, give every clone a fresh fifth color, and
give the apex any original color. Thus changing the clone family
cannot rescue this particular delete-an-old-original route.

The exact 22 colorings are in
`witness25_old_vertex_deletion_four_colorings.json`. The standalone
`verify_witness25_old_vertex_deletions.py` checks every surviving
edge and writes `witness25_old_vertex_deletions_verified.json`.

## Scope

These are complete ordinary finite certificates and elementary
homomorphism arguments for the identified graphs. The general cover
theory is kernel-checked, but these graph-specific certificates have
not been submitted as Lean proofs. Other graph modifications and
other five-chromatic bases remain available for the search toward
smaller extensions; no conclusion about R2.H2 follows from these
local exclusions alone.
