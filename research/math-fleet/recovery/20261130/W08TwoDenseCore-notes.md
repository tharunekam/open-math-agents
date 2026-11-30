# The actual two-dense-radius core: compatibility and exact countermodels

## Status and result

This is mathematical research and exact rational computation, **not a Lean proof or catalogue submission**. It addresses the literal remaining `P.H3` at the same-fork checkpoint, where

~~~text
P = Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.
~~~

The useful geometric reformulation is exact: after inversion about the common apex, a circumradius class becomes a graph of pairs whose joining lines are tangent to one fixed circle. Two radius classes correspond to two **concentric** tangent circles. This gives a precise geometric compatibility problem while preserving the original incidence relation.

Two explicit rational configurations show why several tempting local shortcuts fail. Each has 37 points in general position and two distinct radius fibers of exactly 13 edges at one apex. In the first, the fibers are vertex-disjoint 13-cycles. In the second, their 13-cycles share a vertex having degree two in both fibers. Every one of the 7,770 triples and 66,045 quadruples was checked by exact integer determinants. Neither configuration has a collinear triple or a concyclic quadruple.

These configurations refute a local incompatibility claim based only on two dense fibers and general position. They also refute an inference of a common conic from those local hypotheses. They do **not** refute `P.H3`: the first fails its excess and weighted inequalities and has an explicit rainbow five-set. The remaining core requires additional structure from the global hypotheses or from the hypothetical absence of a rainbow five-set.

No frozen Lean source, worker state, reduction, or verifier protocol was changed by this investigation.

## Exact obligation and provenance

The checkpoint is commit `4a70269a65ca7e854b93d099f917d0bc956a30c7` in `tharunekam/open-math-agents`. The declaration is `H3` inside the reduction file

~~~text
reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean
~~~

The Git blob is `1248d1e17e49d400e3e317b370a8e9fcf9a16a66`. [Exact same-fork source](https://github.com/tharunekam/open-math-agents/blob/4a70269a65ca7e854b93d099f917d0bc956a30c7/reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.lean). The reduction credits `@mht77`, reusing the preceding statement by `@bnb9001` and the original geometry/counting contributors named there.

For a 37-point set `X` in the original general position, the hypotheses are:

\[
\begin{aligned}
23310+21\delta&\le EX,\\
38h&\le222+\delta,\\
778554&\le46D+E_1,\\
E_1+18\delta&\le803862,
\end{aligned}
\]

and there is one apex \(a\in X\) with two distinct circumradii \(r,s\), each occurring on at least 13 unordered edges in its link. The required conclusion is an actual five-subset with the original `HasDistinctCircumradii` predicate.

Here \(D\) is the number of four-subsets without distinct circumradii. If \(e_{a,r}\) is the number of triangles of radius \(r\) incident to apex \(a\), then

\[
EX=\sum_{a,r} e_{a,r}\max(e_{a,r}-12,0),\qquad
E_1=\sum_{a,r}e_{a,r}(e_{a,r}-1).
\]

The deficit is the sum over chords \(B\) of \(34-C_B\), where \(C_B\) counts **ordered** pairs of distinct equal-radius triangles through that chord. The source uses natural-number truncated subtraction. General position gives \(C_B\le34\), so the concrete computation below agrees with ordinary integer subtraction. Finally, \(h\) counts the points not in the convex hull of the others.

The source's `H2` is the general fan upper bound, not the unresolved two-radius geometric core. Adding more lower bounds on the total number of dense apex-radius pairs does not by itself prove this `H3`.

## The exact center representation

Translate the selected apex to the origin. Write a different point as \(b\), and let an edge \(\{b,c\}\) have circumradius \(r\). Its circumcenter \(o\) satisfies

\[
\lVert o\rVert=r,\qquad
2o\mathbin{\cdot}b=\lVert b\rVert^2,\qquad
2o\mathbin{\cdot}c=\lVert c\rVert^2.
\]

The first equality says that all edge centers of this radius lie on the circle centered at the apex with radius \(r\). The other two follow by subtracting \(\lVert o\rVert^2=r^2\) from the two point-on-circle equations. Conversely, these equations recover those point-on-circle equations. The original general-position assumptions ensure that the three triangle vertices are distinct and noncollinear, so the center is unique and \(r>0\).

For a fixed vertex \(b\), its possible radius-\(r\) centers lie on the perpendicular-bisector line

\[
o\mathbin{\cdot}b=\lVert b\rVert^2/2
\]

and the circle \(\lVert o\rVert=r\). There are at most two. A center cannot serve two distinct radius-\(r\) link edges: their circle would contain the apex and at least three other points, contradicting no four concyclic points. This recovers the degree-at-most-two bound.

If \(b\) has degree two, its two centers are the endpoints of a chord of the center circle with midpoint \(b/2\). Therefore

\[
b=o_1+o_2.
\]

Without translating, the statement is \(b=o_1+o_2-a\), exactly the existing same-radius chord-sum geometry.

For two different radii, a vertex of degree two in both has centers

\[
o_{r,\pm}=\frac b2\pm
\sqrt{r^2-\frac{\lVert b\rVert^2}{4}}\,\frac{Jb}{\lVert b\rVert},
\]

and the analogous pair with \(r\) replaced by \(s\), where \(J\) is a quarter-turn. All four centers are collinear on the same perpendicular-bisector line, with the same midpoint. This is compatible geometry. General position constrains the original points, not this auxiliary set of centers. The second exact construction below realizes precisely this situation.

A small additional necessary inequality follows immediately. Let \(m_r\) count original non-apex points at distance strictly below \(2r\), and let \(b_r\) count points at distance exactly \(2r\). The first group has link degree at most two, the second at most one, and points farther away have degree zero. Hence

\[
2e_{a,r}\le2m_r+b_r.
\]

This is a valid radial-support constraint, but it does not make two 13-edge classes incompatible.

## Triangle cycles must be retained

General position does **not** exclude triangle components in a radius link. They are the orthocentric four-sets responsible for the all-equal correction.

Take the three unit-circle centers

\[
c_1=(1,0),\quad c_2=(3/5,4/5),\quad c_3=(-5/13,12/13).
\]

With the apex \(a=(0,0)\), choose

\[
b_1=c_1+c_3=(8/13,12/13),\quad
b_2=c_1+c_2=(8/5,4/5),\quad
b_3=c_2+c_3=(14/65,112/65).
\]

The three triangles containing the apex have centers \(c_1,c_2,c_3\), and the fourth triangle has center

\[
c_1+c_2+c_3=(79/65,112/65).
\]

All four circumradii equal one. Their signed doubled areas, in the order of the four increasing index triples of \((a,b_1,b_2,b_3)\), are

\[
-64/65,\quad56/65,\quad168/65,\quad48/65.
\]

None is zero. The determinant of the three rows \((b_{i,0},b_{i,1},\lVert b_i\rVert^2)\) is \(-10752/4225\ne0\), which excludes a circle through all four points including the origin. Thus this is an exact general-position four-set whose radius-one link at the origin is a triangle. No cycle-exclusion lemma is used in this note.

## Inversion gives a genuine compatibility problem

For each non-apex point define

\[
u=I(b)=\frac b{\lVert b\rVert^2}.
\]

Inversion is an involution away from the origin. The center equations become

\[
o\mathbin{\cdot}I(b)=o\mathbin{\cdot}I(c)=1/2.
\]

Thus the line joining the two inverted points has equation \(o\cdot x=1/2\). Its distance from the origin is \(1/(2\lVert o\rVert)=1/(2r)\). Equivalently, it is tangent to the origin-centered circle of radius \(1/(2r)\).

Conversely, if the line through two inverted points has unit normal \(n\) and equation \(n\cdot x=h\), with \(h\ne0\), setting \(o=n/(2h)\) recovers a circle through the original apex and both original points, with radius \(1/(2|h|)\). The original no-three-collinear condition ensures that this line does not pass through the origin.

Therefore this is an equivalence:

> A radius-\(r\) edge at the original apex corresponds exactly to a joining line of two inverted points tangent to the circle of radius \(1/(2r)\).

No four original points concyclic implies no three inverted points lie on one such joining line: otherwise their inverse circle would also contain the apex. From any inverted vertex there are at most two tangents to a fixed circle, giving the same degree bound in dual form. Triangle components become circumscribed triangles; longer cycles become possibly nonconvex or self-intersecting tangential polygons. No convex-order assumption is justified merely by being a link cycle.

For the two dense radii the circles are concentric, but tangencies on separate vertex sets are possible, as are shared vertices with two tangent pairs. A useful future geometric lemma would have to use additional restrictions on the entire inverted set or couple this description across several different original apexes. Simply drawing two concentric tangent circles does not yield a contradiction.

## Countermodel A: two disjoint dense cycles

Define the rational unit-circle parametrization

\[
C(t)=\left(\frac{1-t^2}{1+t^2},\frac{2t}{1+t^2}\right).
\]

Use the following 37 original points:

- The apex \(a=(0,0)\).
- Thirteen red vertices \(C(i)+C(i+1)\) for \(i=1,\ldots,12\), together with \(C(13)+C(1)\).
- Thirteen blue vertices \(2(C(j)+C(j+1))\) for \(j=20,\ldots,31\), together with \(2(C(32)+C(20))\).
- Ten filler vertices \((t,t^2)\), for \(t=100,\ldots,109\).

The red edge between two consecutive red vertices has their shared center \(C(i+1)\); its radius is exactly one. The analogous blue edge has shared center \(2C(j+1)\) and radius exactly two. Closing edges have the same explicit construction.

Exact enumeration of all 630 link pairs shows that these are **all** radius-one and radius-two edges. Each color is exactly a 13-cycle, and their vertex supports are disjoint. Exact determinant checks give:

| Check | Result |
|---|---:|
| Distinct points | 37 |
| Collinear triples among 7,770 triples | 0 |
| Concyclic quadruples among 66,045 quadruples | 0 |
| Radius-one link edges | 13 |
| Radius-two link edges | 13 |
| Intersection of the two link supports | 0 |

This set cannot lie on any nonzero quadratic conic. Indeed, any quadratic polynomial vanishing on its ten filler points restricts on \((t,t^2)\) to a polynomial of degree at most four with ten distinct roots. Its coefficients force the original polynomial to be a multiple of \(y-x^2\). A red vertex, for example \(C(1)+C(2)=(-3/5,9/5)\), does not lie on that parabola. The multiple must therefore be zero.

### Exact global counts and the scope of the countermodel

The complete exact circumradius computation gives:

| Quantity | Value |
|---|---:|
| `EX` | 26 |
| `E1` | 364 |
| `δ` | 22,592 |
| Bad four-sets `D` | 26 |
| Two-two four-sets | 0 |
| All-equal four-sets | 0 |
| Hull vertices `h` | 12 |
| Dense apex-radius pairs in the whole configuration | 2 |
| Largest radius class at any apex | 13 |

The four scalar premises of `P.H3` evaluate to:

| Premise | Concrete comparison | Holds? |
|---|---|---|
| Excess | \(497742\le26\) | No |
| Hull | \(456\le22814\) | Yes |
| Weighted link | \(778554\le1560\) | No |
| Fan upper bound | \(407020\le803862\) | Yes |

The five fillers with parameters 100 through 104 form an explicit rainbow five-set. Their ten squared circumradii are all distinct. This is therefore a countermodel to an unconditional local obstruction or common-conic inference, **not** to the stated theorem with its complete hypotheses.

## Countermodel B: a degree-two vertex shared by both dense cycles

Identify rational pairs with complex numbers for the following multiplication. Let

\[
u=(1/2,1),\qquad v=(1/2,2).
\]

Take the red center list

\[
u,\ \overline u,\ uC(1),\ uC(2),\ldots,uC(11)
\]

and the blue center list

\[
v,\ \overline v,\ vC(20),\ vC(21),\ldots,vC(30).
\]

Each list has 13 centers on a circle about the origin. Form each corresponding 13-cycle of original vertices by summing consecutive centers, cyclically. Both vertex lists begin with

\[
B=u+\overline u=v+\overline v=(1,0).
\]

Include \(B\) once, add the apex, and add eleven filler points \((t,t^2)\), \(t=100,\ldots,110\). There are exactly 37 distinct points. Exact checks again find zero collinear triples and zero concyclic quadruples.

The two relevant squared radii are \(5/4\) and \(17/4\). Each fiber has exactly 13 edges and is exactly the prescribed 13-cycle. At the shared vertex \(B\), both fibers have degree two. The four incident centers are

\[
(1/2,1),\ (1/2,-1),\ (1/2,2),\ (1/2,-2),
\]

which lie on the common perpendicular bisector \(x=1/2\), with midpoint \(B/2\). This explicitly rules out treating that center-line configuration as a general-position contradiction.

## Reproducible exact verification

The following standalone Python uses only the standard library and rational/integer arithmetic. It reconstructs both configurations, checks every relevant general-position determinant, checks the exact dense fibers, and reproduces the first configuration's aggregate quantities. It writes no files and uses no floating-point tolerance.

~~~python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm

def unit(t):
    t = F(t)
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))

def add(a, b):
    return (a[0]+b[0], a[1]+b[1])

def sub(a, b):
    return (a[0]-b[0], a[1]-b[1])

def cmul(a, b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])

def scale(q, a):
    return (q*a[0], q*a[1])

def n2(a):
    return a[0]*a[0] + a[1]*a[1]

def cross(a, b):
    return a[0]*b[1] - a[1]*b[0]

def cycle(centers):
    return [add(centers[i], centers[(i+1) % len(centers)])
            for i in range(len(centers))]

def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
            - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

def det4(rows):
    return sum((-1)**j * rows[0][j] * det3(*(
        tuple(v for k, v in enumerate(row) if k != j)
        for row in rows[1:])) for j in range(4))

def integer_rows(p):
    d = lcm(p[0].denominator, p[1].denominator)
    x, y = int(d*p[0]), int(d*p[1])
    return (x, y, d), (x*d, y*d, x*x+y*y, d*d)

def radius2(a, b, c):
    area2 = cross(sub(b, a), sub(c, a))
    assert area2 != 0
    return n2(sub(a,b))*n2(sub(a,c))*n2(sub(b,c))/(4*area2*area2)

def check_gp(X):
    assert len(X) == len(set(X)) == 37
    rows, lifted = zip(*(integer_rows(p) for p in X))
    assert all(det3(*(rows[i] for i in T)) != 0
               for T in combinations(range(37), 3))
    assert all(det4([lifted[i] for i in Q]) != 0
               for Q in combinations(range(37), 4))

def link_edges(X, squared_radius):
    return {(i,j) for i,j in combinations(range(1,37),2)
            if radius2(X[0],X[i],X[j]) == squared_radius}

def cycle_edges(indices):
    return {tuple(sorted((indices[i], indices[(i+1) % len(indices)])))
            for i in range(len(indices))}

redA = cycle([unit(t) for t in range(1,14)])
blueA = cycle([scale(2,unit(t)) for t in range(20,33)])
XA = [(F(0),F(0))] + redA + blueA + [
    (F(t),F(t*t)) for t in range(100,110)]
check_gp(XA)
assert link_edges(XA,F(1)) == cycle_edges(list(range(1,14)))
assert link_edges(XA,F(4)) == cycle_edges(list(range(14,27)))

u, v = (F(1,2),F(1)), (F(1,2),F(2))
redB = cycle([u,(u[0],-u[1])] + [cmul(u,unit(t)) for t in range(1,12)])
blueB = cycle([v,(v[0],-v[1])] + [cmul(v,unit(t)) for t in range(20,31)])
assert redB[0] == blueB[0] == (F(1),F(0))
XB = [(F(0),F(0))] + redB + blueB[1:] + [
    (F(t),F(t*t)) for t in range(100,111)]
check_gp(XB)
assert link_edges(XB,F(5,4)) == cycle_edges(list(range(1,14)))
assert link_edges(XB,F(17,4)) == cycle_edges([1] + list(range(14,26)))

tri = {T: radius2(*(XA[i] for i in T))
       for T in combinations(range(37),3)}
classes = [Counter() for _ in XA]
chords = {B: Counter() for B in combinations(range(37),2)}
for T, value in tri.items():
    for a in T:
        classes[a][value] += 1
    for B in combinations(T,2):
        chords[B][value] += 1
EX = sum(m*max(m-12,0) for row in classes for m in row.values())
E1 = sum(m*(m-1) for row in classes for m in row.values())
chord_counts = [sum(m*(m-1) for m in row.values()) for row in chords.values()]
assert all(0 <= n <= 34 for n in chord_counts)
delta = sum(34-n for n in chord_counts)
D = sum(len({tri[T] for T in combinations(Q,3)}) < 4
        for Q in combinations(range(37),4))
assert (EX,E1,delta,D) == (26,364,22592,26)
assert sum(m >= 13 for row in classes for m in row.values()) == 2
assert len({tri[T] for T in combinations(range(27,32),3)}) == 10

def hull_chain(points):
    out = []
    for p in points:
        while len(out) > 1 and cross(sub(out[-1],out[-2]),sub(p,out[-1])) <= 0:
            out.pop()
        out.append(p)
    return out

ordered = sorted(XA)
hull = hull_chain(ordered)[:-1] + hull_chain(reversed(ordered))[:-1]
assert len(hull) == 12
print("Both configurations pass exact GP and link checks.")
print("Countermodel A: EX=26, E1=364, delta=22592, D=26, hull=12.")
~~~

The determinant criterion is exact: collinearity uses rows \((x,y,1)\), and concyclicity uses rows \((x,y,x^2+y^2,1)\). Clearing each row's rational denominators multiplies its determinant by a nonzero integer and preserves the zero test. Once no collinear triple is present, the four-point lifted determinant detects precisely concyclicity. The squared-radius formula is the standard side-product divided by sixteen times squared triangle area; all areas are nonzero here.

## What this does and does not advance

The center representation and inversion equivalence are rigorous usable implications. The configurations show that neither disjoint support, shared degree-two vertices, auxiliary-center collinearity, nor long cycle components can be dismissed under general position. They also show why a common-conic conclusion needs a genuine additional argument.

The unresolved step is to force restrictive compatibility using the **global** excess/weighted structure or the assumed absence of every rainbow five-set, and to preserve the resulting geometric information across apexes. A theorem about two local dense fibers alone cannot be justified by the proposed cycle or center-line exclusions. No impossibility claim, new global contradiction, or Lean acceptance is made here.

## Comparison with the newer tangent-fan checkpoint

The same fork's later checkpoint `7ba7373fb51429b6450b14efb39fb033a3b1db9c` contains [TWO_TANGENT_FANS.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/geometry/TWO_TANGENT_FANS.md), Git blob `425c4174b57456899bffa3e0f33cd27d0c4e77f7`. That ordinary mathematical note uses the same inversion representation. Its obstruction has additional explicit hypotheses: both fans are saturated; the second graph joins the second neighbors of an oriented first cycle; and the positive/negative tangent orientations agree in the prescribed way. A convex cycle enclosing its tangent disk with all short diagonals gives one sufficient case for those orientations.

Neither countermodel above satisfies these stronger premises. Each dense class has 13 edges and leaves other vertices isolated, so it is not a full 36-edge fan. In countermodel A the supports are disjoint, and in countermodel B they share only one vertex; the second graph is not the second-neighbor graph of the first cycle. In A every red inverted point has positive second coordinate, so the origin-centered disk is not enclosed by their convex hull either. These examples therefore do not refute that conditional tangent-fan obstruction. Conversely, its stated extra pattern and orientation assumptions cannot be omitted by appealing merely to the two-dense-fiber hypothesis.

## How the global packing slack selects a harder local regime

The useful quantitative bridge is already present in the same fork's [PACKING_RESIDUAL.md, section 7](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round2/h1/PACKING_RESIDUAL.md), Git blob `3c0f1e53f7d86fff36a023d01a977d5ab2175a77`. It proves the ordinary bound `F >= 53 J`, where `F = 255078 + 864 K - E1` is the sharp packing slack, `K` counts all dense apex-radius pairs, and `J` counts those dense pairs whose multiplicity is at most 35. This was independently re-derived during this investigation, but it is an existing checkpoint result and is not claimed as new recovery work.

Its mechanism is directly visible in the tangent-circle model. At one apex the 630 link edges are partitioned into radial levels of sizes `m <= 36`. A nonfull dense level costs at least 59 in `864 - m(m-12)`, with cost at least 116 when `m <= 34`. The thin-level residue modulo 12 supplies the remainder needed for the sharp aggregate charge 53. Equality of that scalar constant can occur in the partition consisting of six classes of size 35 and thirty-five classes of size 12; this is a scalar sharpness certificate, not a geometric realization.

Consequently, whenever the other global arguments establish `F < 53(K-37)`, more than 37 dense pairs must be full 36-edge fibers. Some apex then supports two distinct **saturated** fibers on all its 36 other vertices. This is a rigorous conditional reduction to a much more rigid local problem than the original two-13-edge premise. This note does not assert that the original four scalar premises alone force the displayed inequality. The later global checkpoint audit owns that deduction and its additional classification inputs.

The explicit examples here explain the distinction: their slack is large, and their two circle graphs have extensive isolated-vertex sets. They do not model the low-slack saturated regime.

## A global center-incidence model that preserves the coupling across apexes

For each positive radius `r`, take the actual circumcenters of the radius-`r` triangles as a second vertex set. A center is incident to the original points at distance `r` from it. General position makes every such center incident to exactly three original points: its defining triangle supplies three, and a fourth would violate no four concyclic points. Distinct radius-`r` triangles have distinct centers for the same reason.

Thus each center is one actual triangle node, and the degree of an original point `a` is exactly `e[a,r]`. In particular, the sum of those degrees is three times the number of radius-`r` triangles. Any pair of original points has at most two common center neighbors; any pair of distinct centers has at most two common original-point neighbors. Both statements follow from intersection of two equal-radius circles. Across different radii a center must be indexed together with its radius, so concentric circles are not incorrectly merged.

This model expresses `E1` as the sum of ordered center-pair incidences at original vertices, while `EX` weights the same degrees above twelve. It preserves the fact that one triangle participates in three apex fans; independent arbitrary tangent-graph constructions at each apex would discard that essential coupling. It also identifies precisely what a future global compatibility lemma must use: the actual shared degree-three triangle nodes, or a justified saturated two-fan structure, rather than center positions treated as additional points subject to the original general-position condition. No new extremal bound or contradiction is claimed from this representation alone.
