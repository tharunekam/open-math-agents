# Small two-pair budget and the complementary five-cycle residual

## Status and scope

This is ordinary mathematical research within `tharunekam/open-math-agents`.
It is not a Lean proof, a catalogue acceptance, or an exclusion of every
configuration with two full apices. All previously accepted Lean files and
the frozen TwinFull/ThirdShadow packets are unchanged.

The new conclusions are conditional on the actual geometric two-pairs count
`x` being at most eight. That scalar hypothesis is explicit here. Its latest
derivation from the no-rainbow and packing budgets is a separate argument.
The geometric results below do not depend on a particular derivation of it.

Let `X` have 37 distinct planar points in the original general position:
no three collinear and no four concyclic. Let one actual radius `r` be full
at distinct apices `a,b`: each of its two radius-link graphs has 36 edges
on the other 36 points. The fixed-chord cap makes each graph 2-regular.
Write `L_a,L_b` for those links and `H` for their common-edge graph on
`X \ {a,b}`. The two radius-`r` completions of the chord `ab` are `c,d`.

The established center argument is preserved in
[W08TwinFullFanCenters-notes.md](W08TwinFullFanCenters-notes.md), frozen
SHA-256 `cf1cbacd9c800c042d854228459abf8b16e8126b7f68b5f98e44698a33cbe86e`.
Its exact geometric input is the circumcenter-sum identity: two distinct
radius-`r` centers for the same chord `uv` sum to `u+v`. The centers are
distinct when the corresponding two triangles have four distinct GP
vertices, because a common center would make those four points concyclic.
This is the original `Erdos827Fan.chord_sum` mechanism from
[R1.H3.R1](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean),
Git blob `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`.

## 1. Antipodal pairs consume the actual two-pairs budget

Fix any center `M`. Suppose `p` distinct antipodal pairs about `M` occur
in `X`. The pairs are disjoint: a point has only one antipode. No point
of an antipodal pair equals `M`; in the application, `M` cannot belong
to `X`, since `a,M,b` would be three distinct collinear points.

Every choice of two pairs is a distinct four-point parallelogram.
General position makes it a nondegenerate nonrectangular parallelogram.
The half-turn gives two equal-radius pairs among its four triangles.
All four radii cannot be equal: the equal areas and equal adjacent-side
products would then force the two diagonals to have equal lengths,
making the parallelogram a concyclic rectangle. Equivalently, the
accepted `W08Parallelogram` result excludes `AllEqual` and supplies
`TwoTwo` under the actual geometric realization.

Thus every one of these four-sets is counted by the actual `x`, and

\[
\binom p2\le x.
\]

Only the inclusion of GP parallelograms in the two-pairs family is used.
No converse identifying every two-pairs four-set with a parallelogram
is assumed. If `x ≤ 8`, then `p ≤ 4`, since `choose(5,2)=10`.

## 2. A small common-link intersection

The frozen center argument gives:

- If `v` has two common neighbors `u,w` in `H`, then `u+w=a+b`.
- Every common path of three edges closes to a common four-cycle.
- Consequently every component of `H` is an isolated vertex, an edge,
  a two-edge path, or a four-cycle.
- The vertices `c,d` have no common neighbor except each other. Their
  possible common edge is an isolated component and makes
  `{a,b,c,d}` an actual four-equal orthocentric set.

These statements do not exclude triangle components of either individual
link. They concern only the common graph.

Put `M=(a+b)/2`, and let `k` be the number of common four-cycle components
and `l` the number of common two-edge-path components. Each four-cycle
supplies its two opposite pairs about `M`; each two-edge path supplies
its endpoint pair. All these pairs are distinct across components, and
none is `ab`. Hence at least

\[
1+2k+l
\]

antipodal pairs occur about `M`. Section 1 therefore yields

\[
\binom{1+2k+l}{2}\le x.
\]

In particular, at `x ≤ 8`,

\[
2k+l\le3,\qquad k\le1,\qquad4k+l\le5.
\]

The last quantity is the number of degree-two vertices in the common
graph. At most one whole four-cycle can be shared by the two full links.

There are 33 other vertices after removing `a,b,c,d`. If `j` is the number
of isolated common edges on these ordinary vertices, then

\[
4k+3l+2j\le33,
\qquad
|E(H\setminus\{c,d\})|=4k+2l+j.
\]

Together with `2k+l≤3`, this gives at most 19 ordinary common edges.
For example, the maximum in this finite relaxation is reached at
`k=1,l=1,j=13`. This is a count witness, not a geometric realization.
The optional isolated edge `cd` gives at most 20 common edges in total.
It is absent when the actual four-equal count is zero.

The same calculation gives a more detailed table:

| Upper bound on `x` | Ordinary common edges | Including optional `cd` |
|---:|---:|---:|
| 0 | 16 | 17 |
| 1 or 2 | 17 | 18 |
| 3, 4 or 5 | 18 | 19 |
| 6, 7 or 8 | 19 | 20 |

Thus at least 16 of the 36 edges in each full link are not common,
or at least 17 when `cd` is absent and `x≤8`.

There is one further exact restriction on a common two-edge path
`u-v-w`: its middle point `v` has no antipode in `X` about `M`.
If `v*=2M−v` belonged to `X`, the half-turn would send the two actual
radius-`r` triangles at each apex to triangles at the other apex, adding
both common edges `u-v*` and `w-v*`. All four vertices are distinct
(otherwise an original path point or an apex is repeated, or `v=M`
violates GP). This would close the component to a four-cycle, contrary
to its being a two-edge path.

## 3. Exact reduction for a separate five-vertex block

Consider a block of five original points
`S={p0,p1,p2,p3,p4}` disjoint from `a,b`. Suppose the radius-`r` links
restricted to this block are each five-cycles. Each block vertex then
already has both of its neighbors inside the block at both apices.

This is a specific possible residual component. It is not a
classification of all GP9 configurations with two full apices.
For example, a nine-point configuration can also have an eight-cycle
through the opposite apex, which is not addressed by this reduction.

Fix the first cycle as `p0-p1-p2-p3-p4-p0`. For an apex `h`, a five-cycle
ordered `q0-q1-q2-q3-q4-q0` has the following actual center for the edge
`q0q1`:

\[
C_h(q_0q_1)=
\frac{h+q_0+q_1-q_2+q_3-q_4}{2}.
\]

This follows by successively applying
`center(previous edge)+center(next edge)=h+q_i` and closing the odd cycle.
For an edge common to the two cycles, GP and the chord-center identity
give

\[
C_a(p_ip_j)+C_b(p_ip_j)=p_i+p_j.
\]

There are twelve unoriented five-cycles on the fixed five labels. Relative
to the first cycle, their common-edge counts are:

| Common edges | Number of second cycles | Consequence |
|---:|---:|---|
| 5 | 1 | Two block points coincide |
| 3 | 5 | Two block points coincide |
| 2 | 5 | A block point is the midpoint of `a,b` |
| 0 | 1 | The complementary five-cycle; not excluded here |

The first eleven cases are therefore impossible under the actual
distinctness and GP assumptions. Each consequence is an exact rational
linear combination of the displayed shared-edge center equations.
The accompanying audit emits and verifies that combination for every
labeled cycle, without relying on a numerical rank computation.

For example, if the second cycle is
`p0-p1-p3-p4-p2-p0`, the common edge `p0p1` immediately gives
`a+b=2p2`. If the second cycle is
`p0-p1-p2-p4-p3-p0`, its shared-edge equations force two block points
to coincide. Thus the unresolved pairing is exactly

\[
L_a|_S=(0,1,2,3,4),\qquad L_b|_S=(0,2,4,1,3).
\]

## 4. The remaining complementary case, with no missing assumptions

Write `P=p0+p1+p2+p3+p4`. The center formula above gives an equivalent
necessary condition:

- The five diagonal sums `p_i+p_(i+2)` lie on a radius-`r` circle
  centered at `(P−a)/2`.
- The five side sums `p_i+p_(i+1)` lie on a radius-`r` circle
  centered at `(P−b)/2`.

The circles have equal radii and different centers. The summed points
on each circle are distinct: otherwise two circumcenters of one full
link coincide and force four original GP points onto one circle.

For an explicit normalized algebraic formulation, translate `a` to zero
and divide coordinates by the positive radius. Choose unit vectors
`z_i` giving the first cycle's centers and write

\[
p_i=z_i+z_{i+1},\qquad |z_i|=1.
\]

The second cycle requires

\[
\left|z_{i+1}+z_{i+2}-z_{i+4}-\frac b2\right|=1
\quad(i\bmod5).
\]

When this block belongs to a whole twin-full configuration, the chord
`ab` has two distinct radius-`r` centers, so the normalized separation
also satisfies `0<|b|<2`. Merely solving the five norm equations is
insufficient: the original points must remain distinct and in GP, and
the actual no-rainbow hypothesis must still be tested.

In particular, no-rainbow on the five block points does not mean that
one of their four-subsets is bad. The repeated radii can come from two
triangles meeting in only one vertex. A sound finite case analysis must
include both kinds of radius-equality witness.

No exclusion of this complementary case or exact surviving configuration
is claimed here. Bounded numerical searches found only degenerate
candidates; that failure is not evidence of a theorem and is not used
in any conclusion above. The actual remaining tasks are to exploit
the original no-rainbow condition in these norm equations, or to find
a nondegenerate exact solution and check its five-subset radii exactly.

## 5. Reproducible finite audit

[W08SmallTwinIntersection-audit.py](W08SmallTwinIntersection-audit.py)
uses only Python's standard library. It reads no files, makes no network
calls, and changes no state. Its SHA-256 is
`dee1c3a1d168611ef12959c2aa9695ff028a90f055151af142b134ed721bf2a1`
(6,291 bytes).

The observed replay exited with code zero and status
`PASS_EXACT_FINITE_AUDIT`. It checked all twelve labeled second cycles,
verified an explicit exact linear-combination witness for every one
of the eleven exclusions, retained the unique complementary cycle
without declaring it excluded, and enumerated the stated common-edge
bounds for every integer upper bound `x=0,…,8`.

These finite checks support the ordinary arguments above. They do not
prove that the finite count maxima are geometrically attainable, do not
check an actual 37-point counterexample, and do not replace a Lean
kernel check.
