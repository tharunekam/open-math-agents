# Source status of the Erdos827 37-point target

## Finding

The exact catalog target n_5 <= 37 is a published bound, not the still-open
request to determine every n_k. The pinned formal-conjectures input classifies
the bound as research solved and cites Martínez--Roldán-Pensado, Theorem 1.2.
However, the accessible arXiv proof has the edge-overlap gap already identified
by this repository. A faithful complete formal proof still needs that gap
resolved. No corrected journal proof or erratum was verified in this bounded
source check.

## Exact formal interface

Pinned public build input:
https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/827.lean

Git blob: d584be1ac4aba727d5bca08c2136e30c3f60a3ef.

The finite point sets are in the Euclidean plane. General position means no
three collinear and no four concyclic; finsets already exclude repeated points.
HasDistinctCircumradii requires every pair of different triples to have
different circumradii. The desired conclusion is a five-point subset with all
ten triple radii distinct.

The root reduction used for comparison:
https://github.com/tharunekam/open-math-agents/blob/580adddf5fb8cea937b85b3b4bbec1b20b29b218/reductions/Erdos827.erdos_827.variants.n_five_le.R1.lean

Git blob: b148a6f5eda651dda96e6687c9f37e4ff36b2f66.

It explicitly separates fixed-chord geometry, a finite coloring argument when
all apex-radius classes have size at most twelve, and the remaining dense
geometric case. Its documentation already records the overlap issue.

## Primary literature

Martínez and Roldán-Pensado, Points defining triangles with distinct circumradii,
Acta Mathematica Hungarica 145 (2015), 136--141.
Publisher DOI: https://doi.org/10.1007/s10474-014-0443-z
Accessible author preprint: https://arxiv.org/pdf/1402.6276

Theorem 1.2 states n_4 <= 9 and n_5 <= 37. The paper uses the weaker condition
that no four points lie on a line or circle, so the repository's point sets
satisfy that condition. Theorem 1.1 states an O(k^9) bound. The publisher record
confirms the article but places the full journal text behind subscription access.
The inspected complete proof is arXiv v1, dated 25 February 2014.

The original problem page is https://www.erdosproblems.com/827. Earlier retrieved
primary-page search content marks determination of n_k open. The new direct
fetch returned HTTP403, and the forum fetch also failed. No new forum result
or current unverified status is used here.

## Exact local gap

The preprint's second part of Theorem 1.2 assigns to a non-rainbow five-set
an equal-radius pair of triangles and then counts distinct triangles from these
assignments. If the triangles share an edge, their union contains only four
points; the same pair may be assigned to several fifth-point extensions.
The needed injectivity does not follow from that local assignment.

An exact general-position five-set illustrating the issue is

(0,0), (1,0), (2,1), (-1,-1), (3,4).

The only equal-radius pairs of its triangles are ABC/ABD and ACD/BCD. Both
pairs share an edge and use only the first four points. The remaining six
triangle radii are different from these and from one another. The script
check_two_pair_converse.py verifies all determinants and squared radii by
rational arithmetic. This is an illustration of a missing inference, not a
counterexample to the 37-point theorem.

## Implication for continuation

The source status justifies pursuing a rigorous formalization of a published
bound. It does not justify importing its unproved statement as an axiom or
reporting a completed parent theorem. The paper's fixed-chord cap is already
present in the current reduction and does not supply an additional solution
to the two-dense-radius case.

The separate TWO_PAIR_CONVERSE.md provides a complete ordinary geometric
restriction: an exact two-pair four-face pattern forces a parallelogram.
That conclusion supplies an additive-incidence interpretation of the two-pair
correction term. The ordinary proof and symbolic checks have been independently reviewed;
see TWO_PAIR_CONVERSE_INDEPENDENT_REVIEW.json. Lean formalization remains
outstanding, and this result does not by itself resolve the dense case.
