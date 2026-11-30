# Independent review: boundary wheels and closed components

## Verdict and scope

**PASS.** The frozen conditional proof establishes the stated distinction:

| Precisely assumed inventory | Full boundary C36 wheels | Full-fan incidences in closed face-adjacency components |
|---|---:|---:|
| Original grouping, four distinct path-bearing radii at each apex | At most 3 | At least 55 of 58 |
| Regrouped inventory, eighteen path-bearing radii at each apex | At most 18 | At least 40 of 58 |

The premise is an actual common coloring of all triples realizing the specified local links. Separate local graph inventories do not establish that premise. The note does not construct such a coloring, exclude either inventory, or close registered Erdős827 H3. These are ordinary proofs with finite checks, not Lean acceptance.

All four author files remain unchanged. The accompanying receipt binds their exact hashes, the frozen wheel/code and binary-label notes and independent receipts, and this review's note and script.

## 1. Component dichotomy and normalization

A fixed-color pair has degree one or two because all nontrivial link components are cycles or two-edge paths. If a triangle contains a boundary pair, the reviewed wheel-propagation lemma supplies its entire wheel, centered at the triangle's opposite vertex. Every rim pair has just that incident face, and each spoke already has its two wheel faces. No face-adjacency edge can leave this wheel. Thus it is the whole face-adjacency component, even when other components share vertices with it.

Every other face-adjacency component has pair degree two. In such a component, each link is a disjoint union of cycles. Splitting an original vertex according to these link components is legitimate: the two faces incident to an edge assign the same copy at each endpoint, because their opposite link vertices meet through the common neighbor. Thus the splitting preserves each edge and face and gives a finite simplicial complex in which every edge has two faces and every vertex link is one cycle. This is a closed triangulated surface. Face adjacency, and hence connectedness of an original face-adjacency component, survives the splitting. No orientability or geometric embedding follows.

Every normalized link has length at least six in either stated inventory. Accordingly, with normalized counts V,E,F,

\[
3F=2E,\qquad 2E\ge6V,\qquad \chi=V-E+F=V-E/3\le0.
\]

An abstract surface obtained this way is not a plane embedding of its edges or faces. Triangle overlaps, multiple formal copies of an original point, and nonorientability remain possible. Applying planar Euler bounds to the original point drawing would not be justified.

## 2. Boundary accounting and full fans

At an apex, K36 has degree 35 at each completion vertex. Every cycle or path middle contributes even degree, so each completion vertex has odd path-endpoint multiplicity. Eighteen two-edge paths have exactly 36 endpoints. All 36 completion vertices therefore occur as endpoints exactly once.

Equivalently, each unordered pair of the original 37 points is boundary at exactly one radius. The wheel correspondence then assigns it to exactly one rim edge. Hence all boundary rims constitute an edge partition of K37, their total length is 666, and each point belongs to eighteen rims with multiplicity. The latter statement follows also by taking its degree 36 in the rim partition and noting that each rim incidence contributes degree two.

A full C36 fan is connected by face adjacency through its spokes. If any rim edge is boundary, propagation makes the whole C36 a boundary wheel. Otherwise all its rim and spoke pairs have degree two, so its component is closed by the dichotomy. A C36 full fan cannot occur at a rim vertex of a wheel, whose link there is a two-edge path. The 58 fans therefore divide into q full boundary wheels and 58−q full-fan incidences in closed components. There is no assertion that different incidences belong to different components.

Every full wheel uses 36 distinct boundary rim pairs. Thus 36q≤666 gives q≤18 and 58−q≥40. This common edge budget applies to both inventories.

## 3. Why the original inventory gives q≤3

Different full boundary wheels have different radii. Indeed, a full wheel at a puts every other vertex b on its rim, producing a whole two-edge path in the link at b at that radius. A second full C36 at b at the same radius would use all 36 completion vertices with degree two and cannot coexist with that path. Two distinct full fans at one center also cannot have the same radius, since there is just one link at that radius.

Any of the eight apices without full fans lies on every full-wheel rim. Under the original profile it has exactly four path-bearing radii, so q≤4. To exclude equality, suppose q=4 and let S be the set of wheel centers. Repeated centers are allowed; still |S|≤4. Every point outside S has all four of its path-bearing radii supplied by these wheels.

At a chosen a in S, at least one of the four radii instead carries a full C36 centered at a and cannot carry a path there. Thus at most three of these radii are path-bearing at a. Its required fourth path-bearing radius R is new. A path there makes a a rim vertex of another boundary wheel. Every rim vertex has a path at R. None may lie outside S, where all four available path-bearing radii are exhausted. This would force the entire rim into S, contradicting its length at least six and |S|≤4.

The contradiction proves q≤3 and the lower bound 55. It uses four distinct path-bearing radii, not merely the total of eighteen path components. The analogous argument does not exclude q=18 for the regrouped profile: a set of at most eighteen centers may contain a permitted rim. No stronger regrouped bound is claimed.

## 4. Independent finite verification

The reviewer script imports and executes no author module. It constructs link components and face-adjacency components with disjoint-set incidence operations. For every closed component it explicitly replaces a vertex by one copy per link cycle, reconstructs the resulting triangles and edges, and checks the normalized single-cycle links and Euler counts.

The replay covers all 1,024 three-uniform hypergraphs on five labeled vertices. Exactly 51 satisfy the cycle/two-edge-path link hypothesis. Across them the independent classification gives 35 wheel components and 15 closed components, agreeing with the frozen certificate. Odd local cycles are permitted in this small check because the dichotomy itself does not require evenness.

All six author fixtures are reproduced: wheels of lengths 6,10,12,36, two wheels sharing a vertex, and the abstract seven-vertex torus with (V,E,F)=(7,21,14), degree six and Euler characteristic zero. Two additional compact fixtures verify that a wheel and closed component, or two closed components, may share a vertex without becoming face-adjacent. Neither the torus nor the mixed fixtures claim a geometric realization.

The independent script verifies the exact endpoint, 666, 18, 40, 3 and 55 arithmetic. The q=4 exclusion and the general normalization proof are analytical arguments audited above, not deductions from the finite examples.

Default replay is read-only:

```
python independent_closed_component_review.py --packet PATH_TO_WHEEL_CLOSED --frozen-root PATH_TO_PRIOR_MATH_ERDOS827
```

The current `wheel-code` dependency is resolved beside the packet when present; older `binary-labels` inputs can be resolved from the supplied frozen root. Exact hashes are checked in either case. The remaining mathematical gap is the equal-circumradius, strong-general-position realizability or exclusion of the closed components and full inventories.
