# Exact unrestricted cover minimum for the repository's 22-vertex graph

## Result

For the specific 22-vertex graph G stored in the repository's frozen
`witness_22.json`,

    tau(G,5) = 22.

The minimization allows every independent vertex set as a possible clone
neighborhood. It is not restricted to neighborhoods already present in
the graph, to a retained subset of vertices, or to the partial-clone
construction studied earlier.

Consequently every independent-clone-and-apex extension over this fixed
base that raises its chromatic number from five to six has at least
22+22+1=45 vertices. The full-neighborhood extension attains that order.

In particular, the finite target tau(G,5)≤10 is false. The stronger
exact result shows that merely redesigning or pruning clone
neighborhoods over this unchanged base cannot save even one clone.
This does not give a lower bound for six-chromatic graphs in general,
and it does not exclude changing or enlarging the base before choosing
its independent cover.

## Frozen input

The input is the repository's existing graph, not a newly claimed graph:

- Repository: `tharunekam/open-math-agents`.
- Commit: `d8effeb0081765561a56872267dbde2c8e870aee`.
- File: [witness_22.json](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/witness_22.json).
- Git blob: `fd32c37c435b28f8ea52cbf240649e74e5f2f4bc`.
- SHA256: `2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b`.

The graph has 22 vertices and 70 edges. The checker verifies that it is
triangle-free and verifies the stored five-coloring on every edge. A
complete finite four-coloring search rejects all possibilities, using
a fixed degree-based vertex order and canonical first appearances of
colors. That search visits 46,314 nodes, has no resource cutoff, and
is separate from the dynamic coloring oracle used during discovery.
Thus the graph's chromatic number is exactly five.

## What a cover must do

For each proper five-coloring c of G and each selected apex color a,
some independent set in the family must contain a vertex of each of the
four colors different from a. A pair (c,a) is one requirement.

Every independent set of a finite graph extends to a maximal independent
set. Enlarging a set cannot destroy the property of meeting four
specified color classes. Therefore, to obtain a lower bound on arbitrary
independent covers, it is enough to identify which maximal independent
sets can satisfy each chosen requirement.

The checker independently enumerates all 2,995 independent subsets of G
by an include/exclude recursion. Exactly 81 are maximal. It compares
this complete list against the certificate. The order used in the
certificate is increasing order of the vertex-incidence bitmask, with
indices starting at zero.

## A 22-requirement lower certificate

The certificate contains 22 explicit proper five-colorings and their
apex colors. For each requirement, the checker recomputes every
eligible maximal independent set from the actual vertex colors.
The resulting eligible index sets are:

| Requirement | Apex color | Eligible maximal independent set indices |
|---|---:|---|
| 1 | 0 | {28,46,48,51} |
| 2 | 4 | {72,75} |
| 3 | 0 | {4,40} |
| 4 | 1 | {1,22} |
| 5 | 0 | {13,20,32,62} |
| 6 | 4 | {2,74} |
| 7 | 2 | {3,34} |
| 8 | 4 | {65,70} |
| 9 | 0 | {39,45,49} |
| 10 | 3 | {12,18,23,26} |
| 11 | 0 | {7,8} |
| 12 | 3 | {14,19,35,38} |
| 13 | 4 | {9,77,78} |
| 14 | 0 | {10,11,41,52} |
| 15 | 0 | {42,53,54,56,57,59,60,61} |
| 16 | 0 | {16,36,37} |
| 17 | 0 | {6,76} |
| 18 | 3 | {63} |
| 19 | 3 | {64,71} |
| 20 | 0 | {17} |
| 21 | 0 | {21,24,27,47,67,68,69} |
| 22 | 3 | {43,58,73,80} |

These 22 index sets are nonempty and pairwise disjoint. Hence one
maximal independent set can satisfy at most one of the listed
requirements. The same holds for every independent set: if one such
set satisfied two requirements, any maximal independent extension of
it would also satisfy both, contradicting the table.

A valid cover must satisfy all 22 requirements. It therefore needs at
least 22 members. This proves tau(G,5)≥22 by a direct integer argument.
The verification does not depend on a numerical optimizer or on having
enumerated every proper five-coloring.

The actual 22 color rows, all 81 maximal independent sets, and the
literal graph edges are included in
`witness22_cover_optimum_certificate.json`. The table is a summary of
that complete finite certificate, not a substitute for the vertex data.

## A matching 22-member upper bound

Take the 22 actual vertex neighborhoods N(v), one for each vertex v.
Every N(v) is independent because G is triangle-free. We show that
these sets form a cover.

Fix any proper five-coloring c and any apex color a. Suppose no
neighborhood meets all four other colors. For every vertex v choose
a color b(v) different from a that is absent from N(v). Recolor each
original vertex of color a to b(v), leaving other vertices unchanged.

The result omits a. It is proper: two original a-colored vertices
cannot be adjacent, and if only one endpoint of an edge is recolored,
its replacement color is absent from its neighborhood and hence differs
from the unchanged color at the other endpoint. This would be a proper
four-coloring of G, contradicting its exact chromatic number five.

Thus at least one neighborhood satisfies every prescribed (c,a)
requirement. The full-neighborhood family is a 22-member independent
cover, proving tau(G,5)≤22. Together with the lower certificate this
establishes equality.

The checker verifies the literal neighborhood family and its
independence. The universal upper-bound argument is the recoloring
proof just given, which is also the content of the already checked
general full-neighborhood cover theorem. No exhaustive enumeration of
all five-colorings is needed for this direction either.

## Discovery is separate from proof

An initial search processed 491,403 canonical five-colorings and stored
84,955 distinct requirements. That enumeration was incomplete. It was
used only to discover useful constraints and an initial 15-requirement
lower certificate.

A subsequent counterexample-guided search proposed independent families
and tested their associated extension graphs with a complete coloring
oracle. Every failed family yielded an actual proper coloring and hence
additional exact requirements. The final finite requirement collection
contained a packing of 22 pairwise-disjoint eligible-set families,
which is the lower certificate above. A separately found 22-member
cover also passed the complete five-coloring oracle, but the simpler
full-neighborhood proof supplies the published upper bound.

Neither the incomplete initial enumeration nor any solver's claimed
objective value is needed to verify the final result. All statements
used in the final lower proof are checked directly from 22 proper
colorings, and all statements used in the upper proof follow from the
exact input chromatic number and the explicit recoloring argument.

## Files and verification scope

- `repository_witness_22.json`: exact frozen repository bytes.
- `witness22_cover_optimum_certificate.json`: standalone finite
  certificate with graph, all maximal independent sets, 22 color
  requirements, and the full-neighborhood family.
- `verify_witness22_cover_optimum.py`: verifier using only those two
  inputs and the Python standard library.
- `witness22_cover_optimum_verified.json`: passed verification report.

The earlier lower-15 certificate, all discovery requirements, and the
counterexample-guided search journal are retained separately for
reproducibility. They are not prerequisites of the short final verifier.

This is an exact ordinary finite result for the identified graph.
The general cover lemmas have Lean verification, but this particular
finite graph certificate has not been submitted as a Lean proof.
No claim of catalog acceptance or a solution of R2.H2 is made.
