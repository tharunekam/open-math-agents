# Two full links at one radius: exact center identities and a surviving example

## Status and scope

This is an ordinary mathematical investigation, with one exact integer/rational
audit. It is not a Lean module, a kernel certificate, a new catalogue solution,
or a contradiction for a 37-point configuration. No worker branch, catalogue
claim, active checker request, or control file is changed.

The center identity and small residual cases below were independently derived
by the workspace-recovery and desk-delta reviewers. The half-turn proof of the
common-path closure and the common-four-cycle removal argument were supplied
by the desk-delta reviewer. The explicit rational surviving example and its
complete finite audit were produced by the workspace-recovery reviewer.

The exact example has a rainbow five-set. It therefore refutes a blanket
obstruction from two full links alone, and is not an example satisfying the
global no-rainbow hypotheses of the current 37-point research problem.

## 1. Geometric setup and source boundary

Let X be a finite set of N points in the Euclidean plane, with no three
collinear and no four concyclic. Let a and b be distinct members of X. Fix one
radius r. An edge xy in the radius-r link at a means that a, x, y are distinct
and lie on a circle of radius r. Suppose both the a-link and b-link are full:
each has N−1 edges on its N−1 vertices.

The fixed-chord degree bound is at most two. Consequently every vertex of
each full link has degree exactly two. The radius is positive, since one of
its circles contains distinct points. Each triangle has a unique center, and
two distinct triangles through the same apex have different centers: an equal
center would put at least four points of X on the same circle.

The existing source fact used throughout is
`Erdos827Fan.chord_sum`:

    a ≠ b, p ≠ q,
    dist(a,p) = dist(a,q) = dist(b,p) = dist(b,q) = r
    imply a+b = p+q.

It is a statement about two distinct intersections of two distinct equal-radius
circles. It makes no choice of clockwise orientation or square-root sign.
The exact original source is
[R1.H3.R1 at the original W08 pin](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.lean),
Git blob `e23a6b8d42c153db20905ce35cf8bcd7a39c7c1f`. Its header credits
@ivillar and @Genbox for the underlying fixed-chord/radius-coloring material.
The same file supplies `third_face_forces_fourth` for three equal-radius faces
of a four-set. These helpers already have hosted compilation evidence in the
recovery work; the new arguments in this note have not been formalized.

The center-distinctness and reflection pattern also appears in the accepted
recovery module `W08FanMultiplicity.lean`, extracted from the same-fork H2
source, blob `9cf22fba4fa993d5aef5db05692f061aa59cfe4e`, credited there to
@bnb9001.

## 2. The two center graphs

Let C_a be the set of centers of the N−1 radius-r triangles through a.
It has N−1 distinct members, all on the circle of radius r about a.
For every x in X other than a, the two triangles through the chord ax have
distinct centers c_x and c'_x. The source identity gives

    c_x + c'_x = a+x.                                      (1)

Thus x is the sum of its two incident centers minus a. Regard C_a as a graph:
the edge labeled x joins c_x to c'_x. Each triangle center is incident with
its two non-apex vertices, so this is again a disjoint union of cycles.
The graph has neither loops nor parallel edges. In particular, two different
centers cannot both contain the same three noncollinear original points.

There are exactly two radius-r triangles through ab. Write their third
vertices as c and d, and their distinct centers as p and q. Then

    p+q = a+b.                                             (2)

The sets of absolute centers satisfy

    C_a ∩ C_b = {p,q}.

Indeed, a shared center must contain a and b and one third point. If the
triangles witnessing membership of that center had different third-point
sets, their union would contain at least four original points on one circle.
Conversely, the two triangles through ab supply both shared centers.

The center graph for a has an edge pq labeled b; the center graph for b has
the same edge pq labeled a. Deleting these edges leaves a p-to-q path and
possibly additional cycles in each graph. There is no justification for
identifying the two paths, their orders, or their additional cycle supports.

One exact global identity follows by summing (1). With S the vector sum of X
and n=N−1,

    S = 2 sum(C_a) − (n−1)a,
    sum(C_b) − sum(C_a) = ((n−1)/2)(b−a).                   (3)

For N=37 the coefficient in the second identity is 35/2. For the relative
centers the difference is instead −37(b−a)/2. These are exact centroid
relations, but their immediate norm bounds are weaker than the fixed-chord
distance bound. They do not provide a contradiction.

## 3. Common-link components

Let G be the intersection of the two links on X without a and b. Suppose x
has two common neighbors u and v. All five original points a,b,x,u,v are
distinct. Choose A_u,A_v as the centers of axu, axv and B_u,B_v as the centers
of bxu, bxv. No four concyclic points ensures all distinctions needed below.
Applying `chord_sum` to the four relevant chords gives

    A_u+A_v = a+x,       B_u+B_v = b+x,
    A_u+B_u = x+u,       A_v+B_v = x+v.

Adding the first row and the second row, then canceling 2x, proves

    u+v = a+b.                                             (4)

This local identity requires the four displayed triangles, and does not
require fullness of either entire link.

Now let x0–x1–x2–x3 be a simple three-edge path in G. The two inner vertices
give

    x0+x2 = a+b = x1+x3.

The half-turn H(z)=a+b−z swaps a with b, x0 with x2, and x1 with x3.
Applying this isometry to the radius-r triangles ax1x2 and bx1x2 gives the
triangles bx3x0 and ax3x0. Therefore x3x0 is a common edge. Since each link
has degree two, these four vertices form an entire C4 component in both
links. A common triangle is impossible: its neighbor-sum identities identify
two vertices. Hence every common component is one of

    an isolated vertex, an edge, a two-edge path, or a four-cycle.

In a two-edge path, the endpoints sum to a+b. In a four-cycle, both opposite
pairs sum to a+b. This is only local symmetry; it does not assert that X is
centrally symmetric.

The completion vertices c,d deserve separate treatment. If a common edge
cx exists, the three equal-radius faces abc, acx, bcx force the face abx.
Since ab has exactly the two completions c,d, one has x=d. Thus c and d are
either isolated in G or form a single isolated edge. The edge cd occurs
exactly in the orthocentric four-point block on a,b,c,d. Every other common
component is on X without a,b,c,d.

## 4. Alternating sums and small residual obstructions

Orient the a-link component containing b as

    b, c=x0, x1, ..., xm=d, b.

Its center path from p to q has m+1 edges labeled x0,...,xm. If its successive
centers are z0=p,...,z_(m+1)=q, equation (1) reads

    z_(i+1) = a+xi−zi.

Iterating, and using (2), gives the following two cases, with no orientation
assumption beyond the chosen listing:

    m odd:   q−p = sum_i (-1)^(m−i) xi;
    m even:  b   = sum_i (-1)^(m−i) xi.                     (5)

For the b-link, the even case has a on the left. The odd case has the same
q−p when both paths start at c and end at d.

These identities give short exact exclusions for N=5,6,7.

* **N=5.** Each link must be C4. After deleting the other apex, each is the
  same path c–u–d. The even case of (5) gives both a=c−u+d and b=c−u+d,
  contradicting a≠b.
* **N=6.** Each link must be C5. The remaining paths on c,d,u,v either agree,
  which is forbidden by the common-three-edge-path closure, or are
  c–u–v–d and c–v–u–d. The odd case of (5) gives
  −c+u−v+d = −c+v−u+d, hence u=v.
* **N=7.** A full link is C6 or two C3s. If the component through the other
  apex is C3, the three-face closure forces the same orthocentric block in
  the other link. The remaining three vertices would then form a common
  triangle, impossible by (4). Thus both links must be C6.

  Write the first path c–u–v–w–d. The second cannot have the same first or
  last edge, since c,d have no common neighbor except each other. An identical
  middle vertex in the two orders gives a=b by (5). Up to reversing the
  paths, the only remaining order is c–v–w–u–d. Equation (5) gives

      b = c−u+v−w+d,       a = c−v+w−u+d,
      b−a = 2(v−w).

  The centers of the common edge vw in the two links, obtained by the same
  recurrence, are

      A = a+v−u+c−p,       B = v−c+p.

  Applying `chord_sum` to the chord vw gives A+B=v+w, and therefore
  u=a+v−w=(a+b)/2. The three distinct points a,u,b are collinear, contrary
  to general position.

  There is a separate check using only the relation b−a=2(v−w) and the
  common edge. After a Euclidean similarity, write a=(−1,0), b=(1,0),
  v=(s+1/2,t), w=(s−1/2,t). General position gives t≠0. Directly from
  the side-length/area formula, the difference between the squared
  circumradii of avw and bvw is

      2s(s²+t²+3/4)/t².

  Equal radii therefore force s=0. Then all four points lie on the
  circle centered at (0,(t²−3/4)/(2t)), contradicting no four concyclic.
  This verifies the sign and orientation of the half-chord relation by
  a different argument; the midpoint proof above is already sufficient.

A common C4 can be deleted while preserving both full links on the remaining
points, because its vertices use their two incident edges entirely within
that component in each link. In a 37-point set, eight such components would
leave five points, excluded above. Thus there are at most seven common C4
components. Nothing here rules out a residual configuration of 9,13,...,37
points with different completion paths and unshared cycles.

## 5. An explicit surviving GP configuration

The following eight points have full links at both a and b for the same
radius r=65:

| Point | Coordinates |
|---|---|
| a | (−39,0) |
| b | (39,0) |
| c | (0,117) |
| d | (0,13) |
| u | (−69,−72) |
| v | (46,−17) |
| −u | (69,72) |
| −v | (−46,17) |

The centers for abc, abd, acd, bcd are respectively

    (0,52), (0,−52), (−39,65), (39,65).

Their displayed squared distances are all 65². Thus the link at a contains
the triangle on b,c,d, and the link at b contains the triangle on a,c,d.

For the additional four-cycle, take these vectors relative to a:

    w1=(−63,−16), w2=(33,−56), w3=(52,39), w4=(56,33).

Each has squared norm 65², and their sum is (78,0)=−2a. The four adjacent
sums a+w1+w2, a+w2+w3, a+w3+w4, a+w4+w1 are respectively u,v,−u,−v.
The actual circle center a+wi therefore witnesses the two adjacent original
vertices and a at radius 65. Reflecting in the origin gives the same cycle
at b. Both full links are exactly a C3 and this C4.

The separate executable
`hosted/audit_twin_full_centers.py` checks all statements using only integer
determinants and exact `Fraction` arithmetic. Its observed output is:

* 56 three-point determinants are nonzero; the minimum absolute value is 156.
* 70 four-point circle determinants are nonzero; the minimum absolute value
  is 896376. Together these establish general position of the listed set.
* Exhaustive triangle-radius computation gives exactly seven radius-65 edges
  in each of the a- and b-links, with degree two at all seven vertices.
* Of the 56 five-subsets, exactly eight have ten distinct circumradii.

One rainbow witness is {a,c,d,u,−u}. In lexicographic triple order its ten
squared radii are

    4225, 1900405, 220545/49, 5064085/961, 267865/9,
    129285/4, 13478257/529, 1553617/529,
    5543785/529, 161481385/529.

Every quantity is positive, so distinct squared radii give distinct actual
circumradii. This explicitly documents the missing global hypothesis.

The example also gives an actual local family: slightly perturb the sum
w1+w2 while retaining its two radius-65 endpoints, and choose the other two
endpoints with sum −2a−(w1+w2). Both sums are strictly shorter than 130 here,
so these endpoints vary continuously. The cycle relations remain exact.
All finitely many general-position determinants remain nonzero in a
sufficiently small neighborhood of the displayed example. This is a family
of eight-point twin-full configurations, not a construction at cardinality37
or under no-rainbow5.

## 6. What remains genuinely open in this angle

The local midpoint system is strong enough to classify common components,
exclude the residual sizes 5,6,7, and constrain both completion paths by
alternating sums. It does not identify the two full link graphs. The explicit
eight-point family shows that a proof must use either the required odd
cardinality, the no-rainbow condition, or another established global budget.

One concrete remaining parity test is a disjoint five-vertex block carrying
two different C5 links at a and b with the same radius. For a cyclic order
x0,...,x4 and S their sum, solving the center equations expresses the relative
centers as

    (S−a)/2 − (xj+xk),

where jk runs through the complementary pentagon diagonals. If the b-cycle
is that complementary C5, its corresponding side sums lie on a radius-r
circle centered (S−b)/2. This is an exact reduction to two cyclic pair-sum
pentagons. No classification of that system has been proved here.

The existing same-fork note
[TWO_TANGENT_FANS.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/geometry/TWO_TANGENT_FANS.md),
blob `425c4174b57456899bffa3e0f33cd27d0c4e77f7`, concerns distinct radii at
one apex and explicitly assumes a tangent orientation/short-diagonal pattern.
Those assumptions have not been derived for the present same-radius,
two-apex system, so that result has not been imported into this argument.
