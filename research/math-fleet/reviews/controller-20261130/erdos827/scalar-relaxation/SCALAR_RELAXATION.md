# Erdos827: an exact witness to the scalar relaxation

## Conclusion and scope

The displayed scalar inequalities in the remaining registered H3 are jointly
feasible, even after adding the chord collision cap, fan degree bounds, fan
handshaking identities, and the numerical double-counting relation between fan
degree-two incidences and chord collisions. They do not yield an arithmetic
contradiction by themselves.

This is a route-exclusion certificate. It is **not** a counterexample to H3,
to the 37-point theorem, or to any planar geometric statement. No compatible
global triangle coloring or planar realization is supplied. The individual fan
graphs are constructed separately; no common edge partition is claimed.

## Exact target and source

Repository: `tharunekam/open-math-agents`.

Source commit: `580adddf5fb8cea937b85b3b4bbec1b20b29b218`.

Source path:
`reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean`.

Source Git blob: `1248d1e17e49d400e3e317b370a8e9fcf9a16a66`.

Source SHA256: `3fd44838529ff0480dd6988bec94d8f551c77bb475546fd1dbe0c7b92b93cc0f`.

Target:
`OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H3`.

The local copy `Erdos827_H3_source.lean` preserves those exact source bytes.
The checker recomputes its Git blob before reporting success.

## Constraint map

For a 37-point set X, fix an apex a and a radius r. The fan has the other
36 points as vertices; an edge {b,c} means that the triangle {a,b,c}
has circumradius r. Let e(a,r) be its number of edges and t(a,r) its number
of degree-two vertices. A geometric fan has maximum degree two. Each triangle
through an apex belongs to exactly one radius, so the sum of e(a,r) over r
is C(36,2) = 630.

Let:

- E1 = sum over (a,r) of e(a,r)(e(a,r)-1).
- EX = sum over (a,r) of e(a,r) max(e(a,r)-12,0).
- c(B) = number of ordered pairs of distinct equal-radius triangles containing
  the chord B; the geometric bound is c(B) <= 34 and c(B) is even.
- Def' = sum over the 666 chords B of (34-c(B)).
- D = number of four-subsets without distinct circumradii.
- k = number of convex-hull vertices.

The numerical double-counting identity is sum t(a,r) = sum c(B).
The factor of two is consistent: an unordered same-radius pair sharing an edge
contributes one degree-two fan incidence at each endpoint and two ordered
triangle pairs on that chord.

The H3 scalar hypotheses are:

1. 23310 + 21 Def' <= EX.
2. 38 k <= 222 + Def'.
3. 778554 <= 46 D + E1.
4. E1 + 18 Def' <= 803862.

H3 also requires an apex with two different dense radii, each with at least
13 edges. The relaxation has 35 distinct formal fan slots per apex, each of
size 18.

The additional necessary inequalities checked here are:

- 2 D <= 22644 - Def'.
- 2 e <= 36 + t.
- e(e-1) <= 17 e + 18 t.
- The derived consequence Def' <= 13320.

All sums, products and subtractions in this certificate are integers.
Natural subtraction in EX is represented by max(e-12,0).

## Witness

At each of the 37 formal apices, assign this multiset of individual fan graphs:

- 17 copies of an 18-cycle, with 18 other vertices isolated.
- 18 copies of a disjoint union of a 17-cycle and one edge, with
  17 other vertices isolated.

Both graph types have 18 edges and maximum degree two. Their numbers of
degree-two vertices are 18 and 17 respectively. Thus each apex contributes:

- 35 * 18 = 630 edges;
- 17 * 18 + 18 * 17 = 612 degree-two incidences;
- 35 * 18 * 17 = 10710 to E1;
- 35 * 18 * 6 = 3780 to EX.

Globally choose c(B)=34 on each formal chord, so:

- Def' = 0;
- sum c(B) = 666 * 34 = 22644 = 37 * 612;
- D = 11322;
- E1 = 396270;
- EX = 139860;
- k = 3.

Then:

- 23310 <= 139860;
- 114 <= 222;
- 778554 <= 46 * 11322 + 396270 = 917082;
- 396270 <= 803862;
- 2 * 11322 = 22644.

The graph constructions establish individual graphical feasibility only.
They deliberately do not assert that 35 graphs partition the same K36, that
the fan assignments at different apices agree on triangle colors, or that a
planar point configuration realizes the data.

## Consequence for the next mathematical step

An automated continuation must not treat the accepted weighted-link and
fan-energy leaves as closing this H3. Combining only the scalar budgets above
cannot produce a contradiction. A successful proof needs an additional
restriction or must use information discarded by this relaxation, such as
compatibility of radius classes across apices, full five-subset incidence data,
or actual geometric relations among different-radius fans.

This does not establish which additional condition will suffice. It preserves
a reproducible failed-route exclusion while the exact H3 remains unresolved.

## Reproduce

Run:

`python3 check_scalar_relaxation.py`

Observed result: exit 0; all 16 checks pass. The program constructs the two
individual graph types, recomputes all numerical quantities, and validates
the source identity. It does not invoke Lean and claims no kernel verdict,
new catalog proof, or parent closure.
