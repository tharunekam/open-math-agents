# Boundary wheels and closed components in the two endpoint inventories

## Exact scope and result

Assume an actual circumradius coloring of all triples of a 37-point planar set with no three collinear and no four concyclic, realizing one of the two redistributed inventories. There are 29 apices with two full C36 radius fans each, eight apices with no full fan, and exactly 18 two-edge path components at every apex. Every other nontrivial component is a cycle. The original grouping has cycle lengths 6, 12, 36 and exactly four path-bearing radius fibers at every apex. The regrouped version has cycle lengths 6, 10, 12, 36 and eighteen path-bearing radius fibers.

The frozen wheel/code lemma applies to both inventories. The new conclusions are:

| Actual inventory | Full C36 boundary wheels | Full C36 fans in closed face-adjacency components |
|---|---:|---:|
| Original four-path-fiber grouping | At most 3 | At least 55 of 58 |
| Regrouped eighteen-path-fiber grouping | At most 18 | At least 40 of 58 |

The counts refer to fan/cycle incidences, not distinct radii or distinct closed surfaces. Several such fans may belong to one closed component. The argument does not exclude either inventory or prove the registered H3.

## 1. A precise component dichotomy

Fix a radius R. A pair is boundary when exactly one R-colored triangle contains it; otherwise every pair present has degree two, by the link-component hypothesis. Face adjacency means sharing an unordered pair. It does not mean merely sharing a vertex.

The preceding wheel lemma shows that a boundary pair forces a complete boundary wheel: its triangle's opposite vertex v is the center, and the boundary pair lies on a cycle in the link at v. All rim pairs have R-degree one, and all spokes have R-degree two. Consequently no additional triangle can share any pair with a triangle of this wheel. It is therefore an entire face-adjacency component.

Every face-adjacency component containing a boundary pair is such a wheel. Every other component has every pair of degree two. A direct propagation formulation gives the same conclusion: if all three pairs of a triangle abc have degree two, each of its link edges joins two degree-two vertices, hence lies in a cycle rather than a two-edge path. Across ab to triangle abd, the link at a forces ad to have degree two, and the link at b forces bd to have degree two. Thus absence of boundary pairs propagates across every face adjacency.

There is no assertion that different components have disjoint vertex sets. A connected set of triangles using vertex adjacency could have a boundary wheel and a closed component sharing a vertex. The dichotomy is specifically about face adjacency.

## 2. What “closed” establishes

In a component without boundary pairs, every vertex link is a disjoint union of cycles. Split a vertex into one formal copy for each of its link cycles. The resulting finite complex is a closed triangulated surface: every edge has two incident faces and every vertex link is one cycle. It may be nonorientable; no orientability premise is needed.

In the two inventories under discussion, every normalized vertex degree is at least 6. Writing V,E,F for a closed normalized component gives

\[
3F=2E,\qquad 2E\ge6V,\qquad
\chi=V-E+F=V-E/3\le0.
\]

This does not make the surface an embedded planar triangulation. Its triangles can overlap in the original point configuration, and normalization can create formal copies of one original point. Consequently ordinary planar graph bounds cannot be applied to dismiss it. Whether the equal-circumradius and strong-general-position constraints exclude or further restrict these closed components remains a geometric gap.

## 3. All boundary rims partition K37

At each apex a, the link fibers partition K36. Exactly 18 two-edge paths give 36 endpoint occurrences. The total degree of each completion vertex is 35, so its endpoint multiplicity is odd. Thus every completion vertex is a path endpoint exactly once.

Equivalently, every unordered pair of original points is boundary at exactly one radius. The wheel lemma puts that boundary pair on exactly one wheel rim, whose center is the unique third vertex of its boundary triangle. Therefore all boundary rims, over all radii and centers, form an edge partition of K37 into even cycles. Their total length is

\[
\binom{37}{2}=666.
\]

Every original point lies on exactly 18 rims, counted with multiplicity. All rim centers lie outside their own rim.

A C36 link cycle is either wholly boundary or has no boundary rim pair: one boundary edge would propagate around the entire cycle. A nonboundary C36 cycle lies in a closed face-adjacency component, by section 1.

## 4. The bound that applies to both groupings

Let q be the number of full C36 boundary wheels. They occupy 36q edges in the boundary-rim partition. Hence

\[
36q\le666,\qquad q\le18.
\]

There are 58 full C36 fans in the redistributed inventory, so at least 40 are in closed face-adjacency components. This applies to both groupings without asserting a stronger common bound.

## 5. The stronger original-grouping bound

First, distinct full boundary wheels have distinct radii. A full wheel at center v has every other point a on its rim. At radius R, the link at a then has a two-edge path component with middle v. Another full C36 at a at the same radius cannot coexist with that path, since a full cycle already uses all 36 completion vertices with degree two. Thus a radius containing one full boundary wheel has no other full fan, and in particular no second full boundary wheel.

In the original grouping, each apex has exactly four path-bearing radii. Every exceptional apex is outside all full-wheel centers, since it has no full fan. It lies on all q full-wheel rims, at q distinct radii. Therefore q≤4.

Suppose q=4, and let S be the set of their centers. Several full wheels can have the same center, but still |S|≤4. At every point outside S, the four full-wheel radii already exhaust all four path-bearing radii. Such a point cannot lie on a boundary wheel at any new radius.

Choose a center a in S. Every radius of a full wheel centered at a has a full C36 link there and hence no path component. Of the four full-wheel radii, at most three can be path-bearing at a. Since a must have exactly four path-bearing radii, it has a path component at a new radius R. The wheel lemma puts a on a boundary rim at R. All vertices on that rim have path components at R and must therefore lie in S. This is impossible: every cycle in this inventory has length at least 6, while |S|≤4.

Thus q≤3, and at least 58−3=55 full fans lie in closed face-adjacency components. This proof uses exactly four path-bearing radii. It is not asserted for the regrouped profile.

## 6. Reproduction and remaining gap

`python verify_closed_components.py` checks the wheel/closed-component dichotomy on the 51 admitted five-vertex hypergraphs from all 1024 possibilities, plus explicit even wheels and an abstract closed seven-vertex triangular torus. It checks normalization and the Euler count when minimum link length is at least 6, as well as the exact 666/18/40 and 3/55 arithmetic. The torus is an abstract combinatorial check, not an equal-radius GP realization.

This is a conditional ordinary proof, with exact finite sanity checks. It retains the unproved simultaneous geometric-realizability step explicitly. The frozen wheel/code and binary-label packets are unchanged.
