# Eight GP points with two full equal-radius links and no rainbow five-set

## Status and purpose

This is an explicit ordinary mathematical construction, verified by exact
integer/rational and quadratic-field arithmetic. It is not a Lean module,
does not change any accepted source, and is not a counterexample to the
37-point target. Its purpose is to identify which proposed local obstructions
are false before using them in that target.

The construction satisfies all three local properties simultaneously:

1. No three points are collinear and no four are concyclic.
2. Two distinct apices have full links at the same radius.
3. Every five-subset contains two triangles with equal circumradius.

Both full links are a three-cycle and a common four-cycle. All eight points
lie on the nondegenerate rectangular hyperbola xy=1. This shows that adding
the two actual chord-completion vertices to a common four-cycle need not
produce a rainbow five-set.

## 1. Exact parameters

Write P(t)=(t,1/t). Define

    V = (281 + 5 sqrt(2185))/234,
    v = sqrt(V) > 0.

Then

    117V² − 281V + 52 = 0,       2 < V < 9/4.

The quadratic discriminant is 54625, which is not a square. Thus V is
irrational, and v is irrational as well. The displayed interval follows
because the polynomial takes values −42 and 193/16 at 2 and 9/4, and is
strictly increasing there. In particular all parameters below are nonzero
and distinct.

| Point name | Parameter t |
|---|---|
| a | 1 |
| b | −1 |
| u | 3/2 |
| −u | −3/2 |
| w | v |
| −w | −v |
| c | 2 |
| d | 1/2 |

The symbols −u and −w denote actual negatives of planar points, since
P(−t)=−P(t). The audit uses the labels `v` and `minus_v` for the points
called w and −w in this note, to match their parameter names.

## 2. General position

For distinct nonzero parameters s,t,z, the squared oriented double area of
P(s),P(t),P(z) is

    (s−t)²(s−z)²(t−z)² / (s²t²z²),

which is nonzero. Thus no three of the eight points are collinear.

Four distinct points on xy=1 can lie on one circle only if the signed product
of their parameters is 1. Indeed a circle with center (alpha,beta) and radius
R, evaluated at P(t) and multiplied by t², gives the monic polynomial

    t⁴ − 2 alpha t³ + (alpha²+beta²−R²)t² − 2 beta t + 1.

Four distinct parameter roots therefore have product 1.

No four parameters in the construction have this product. If a four-set
contains exactly one of v,−v, its product is a nonzero rational multiple of
v and is irrational. If it contains both, its product is a nonzero rational
multiple of V and is irrational. The fifteen four-products using only
{1,−1,3/2,−3/2,2,1/2} take values in

    {−1, ±3/4, ±9/8, ±3/2, ±9/4, ±3, ±9/2},

none of which is 1. Hence no four points are concyclic.

This is a signed-product test. Replacing it with an absolute-product test
would be incorrect: the four core parameters 1,−1,2,1/2 have product −1,
and they are not concyclic.

## 3. The common radius

The squared circumradius for three distinct nonzero hyperbola parameters is

    R²(s,t,z) =
      (1+s²t²)(1+s²z²)(1+t²z²) / (4s²t²z²).             (1)

This follows directly from the side-length and area formulas. It is also the
κ=1 specialization of the actual geometric formula in the accepted recovery
module `W08ConicRadius.lean`, source SHA256
`84253eba8ad0137e46b4701a82ad91554ced63d677e35d581fa35884e1d5cd82`.
That module's compilation is recorded in its own notes; the new construction
here has not been converted to a Lean certificate.

Set r²=25/8, so r=5/(2 sqrt(2)) is positive. Every one of the four faces of

    {P(1),P(−1),P(2),P(1/2)}

has squared radius 25/8, by substitution in (1).

For the transversal triple with parameters 1,3/2,v, equation (1) gives

    R²(1,3/2,v) = 13(1+V)(4+9V)/(144V).

The equality to 25/8 is precisely

    13(1+V)(4+9V) = 450V,
    117V² − 281V + 52 = 0.

Since (1) depends only on individual parameter squares, all eight triples
with one point from each of the pairs

    {a,b}, {u,−u}, {w,−w}

have this same radius r.

## 4. Both links are full

In the radius-r link at a, the vertices b,c,d form a triangle. The remaining
four vertices form the cycle

    u, w, −u, −w, u.

Every listed edge is witnessed by the equalities in Section 3. Each of the
seven link vertices has degree two, giving seven edges. General position
allows at most two radius-r completions of any fixed chord, so no additional
edge at this radius can occur. Thus the link at a is full.

The same argument applies at b: its triangle is on a,c,d, and its four-cycle
is the same one. The exact audit independently calculates every one of the
twenty-one possible link edges at each apex and recovers exactly these seven.

## 5. There is no rainbow five-subset

Take any five of the eight points.

If the five-set contains an antipodal pair, choose two of its other points.
The two triangles obtained by adding the opposite members of that pair have
equal squared radii by the sign-invariance of (1), and hence equal positive
circumradii. These are distinct triangles.

Otherwise the five-set contains at most one point from each of the three
antipodal pairs. To have five points it must therefore be exactly

    {c,d, epsilon_a a, epsilon_u u, epsilon_w w},

where each epsilon is a sign. The transversal triangle
{epsilon_a a,epsilon_u u,epsilon_w w} and the triangle
{epsilon_a a,c,d} both have radius r by Section 3. They are distinct because
all eight points are distinct. So this five-set also fails to be rainbow.

There are forty-eight five-subsets of the first kind and eight of the second.
The proof covers all of them without a numerical search or a genericity
assumption.

## 6. Exact executable audit

Run the separate, deterministic standard-library script:

    python research/math-fleet/recovery/20261130/hosted/audit_no_rainbow_eight.py

It represents a quadratic-field element as a+bV and uses

    V² = (281/117)V − 52/117.

Because the quadratic is irreducible, coefficient equality is equality at
the chosen real root. Inversion uses the nonzero rational norm
a²+(281/117)ab+(52/117)b². Every operation is exact `Fraction` arithmetic.
The script has no inputs, external packages, floating-point operations, or
file writes.

Observed audit results:

| Check | Result |
|---|---:|
| Four-products checked different from 1 | 70 |
| Rational-only / one v / both signs of v cases | 15 / 40 / 15 |
| Triangle squared radii calculated exactly | 56 |
| Radius-r edges at each of a,b | 7 |
| Degree at every vertex of each full link | 2 |
| Five-subsets checked | 56 |
| Five-subsets with / without an antipodal pair | 48 / 8 |
| Rainbow five-subsets | 0 |

The numbers of distinct squared radii in a five-set are distributed as
follows: sixteen five-sets have five values, eight have six, twenty-four have
seven, and eight have nine. None has ten.

This is an ordinary exact algebraic audit. It does not promote the Python
implementation or the geometric bridge into a Lean kernel check.

## 7. What the example does and does not settle

For any common four-cycle at two same-radius apices, its six-point support
is a full bad six-set: its three antipodal pairs give eight equal-radius
transversal triangles. A four-subset with pair pattern (2,1,1) contains two
such triangles; one with pattern (2,2,0) has a pair of half-turn-congruent
faces. Consequently any extension of that support by just one point has no
rainbow five-set automatically.

The construction above goes further: both actual ab-completion vertices
can be added while retaining general position, both full links, and no
rainbow five-set. It disproves an unconditional local exclusion of a common
four-cycle even after both completions are included.

All eight points in this construction lie on the canonical conic of that
six-point support. The earlier integer GP8 example in
`W08TwinFullFanCenters-notes.md` has eight rainbow five-subsets. These two
examples motivate, but do not establish, a stronger propagation question:
under no-rainbow5, must both completion vertices lie on the support's
canonical rectangular hyperbola? No such necessity is claimed here.

The cardinality is eight. The example does not satisfy, or attempt to model,
the 37-point mass totals, K=61 budgets, required odd cardinality, or the
original global target. The accepted cap of eighteen points on one
nondegenerate rectangular hyperbola is fully consistent with it.
