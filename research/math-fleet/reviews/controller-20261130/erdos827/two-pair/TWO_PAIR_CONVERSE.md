# A geometric converse for the two-pair four-face pattern

## Status and exact scope

This is a complete ordinary coordinate proof, with exact symbolic identities
reproduced by `check_two_pair_converse.py`. It is complementary research for
the remaining Erdos827 geometry. It is not Lean checked and does not close
the 37-point bound or any catalog target.

The source comparison covered PR16 commit
`baf60857ba3b526f1584628fb9c7423c5496162b`, proof blob
`575f00df60652052342c31f78a2bd972e92218a1`, and was refreshed against the
current observed head `5fbcec43d4880a051fb72b13db96e218d3c6daee`, proof blob
`429bf6109c7cbc3935ef661548de91735fd13a1d`. Those sources contain the forward
parallelogram-to-two-pair direction in
`W08FourCycleGeometry.parallelogram_radius_pairs`, and derive a
parallelogram from an actual equal-radius fan four-cycle. I did not find the
reverse two-pair-to-parallelogram implication in those exact sources. This is
a bounded source comparison, not a claim of mathematical novelty.

## Lemma

Let A, B, C, D be four distinct points of the Euclidean plane with no three
collinear. Assume they are not concyclic. If

R(ABC) = R(ABD) = r,
R(ACD) = R(BCD) = s,
and r is different from s,

then A + B = C + D.

Thus AB and CD are the two diagonals of a nondegenerate parallelogram.
In a general-position four-set, the exact two-pair face-color pattern is
equivalent to being a parallelogram, with the shared chords of the two
equal-face pairs as diagonals.

The nonconcyclic assumption is automatic from the other assumptions and r != s,
but is retained to match the existing general-position interface. The inequality
r != s is essential: a nondegenerate orthocentric four-set can have all four
radii equal without being a parallelogram.

## Coordinate proof

Apply a similarity, allowing reflection, to put

A=(0,0), B=(1,0), C=(x,y), D=(u,v).

No three collinear gives y != 0 and v != 0. Write

C2=x^2+y^2,
B2=(x-1)^2+y^2,
K=x^2-x+y^2,
A2=u^2+v^2.

In particular C2 and B2 are positive. The circumcenter of ABC is
(1/2, K/(2y)), and its squared radius is C2 B2/(4y^2).

A circle of that radius through A and B has one of the two centers
(1/2, K/(2y)) and (1/2, -K/(2y)). D cannot lie on the first circle,
since the four points are not concyclic. If K=0 those two centers coincide,
which is also impossible. Hence K != 0 and D lies on the second circle:

F := y(A2-u) + K v = 0.                                      (1)

No three collinear also ensures that the areas of ACD and BCD are nonzero.
The squared circumradius formula, cancelling the positive squared length CD,
shows that R(ACD)=R(BCD) implies

E := C2 A2 ((x-1)v - y(u-1))^2
     - B2 ((u-1)^2+v^2) (xv-yu)^2 = 0.                       (2)

### Vertical branch u=0

Since v != 0, (1) gives v=-K/y. Direct expansion in (2) gives

E(0,-K/y) = -4(x-1) C2 K^3/y^2.

All factors except x-1 are nonzero, so x=1. Then K=y^2 and
D=(0,-y)=B-C, as required. This branch explicitly handles the denominator
that would otherwise be lost by using the slope v/u.

### Nonvertical branch u != 0

Put t=v/u. Then t != 0, and (1) gives

u=(y-Kt)/(y(1+t^2)),  v=tu.

Because u != 0, y-Kt is nonzero. Substitution into (2) gives the exact identity

E = -4 t^2 C2 K (t(x-1)-y)(ty+x-1)(Kt-y)^2
        / (y^3(1+t^2)^3).                                   (3)

All factors outside the two unsquared linear factors are nonzero. Therefore
either t(x-1)=y or ty=1-x.

If t(x-1)=y, then x != 1. Substituting t=y/(x-1) into u yields
u=1-x and v=-y. Again D=B-C.

If ty=1-x, substitution yields

u=x,  v=x(1-x)/y.

This is the orthocenter of ABC: its displacement from A is perpendicular
to BC, its displacement from B is perpendicular to AC, and its displacement
from C is perpendicular to AB. The unequal-radius assumption rules it out
without needing any separate orthocenter theorem. For this value of D,

AD^2 = x^2 B2/y^2,
CD^2 = K^2/y^2,
det(C,D) = -xK/y.

Here x != 0 because u=x != 0. Hence

R(ACD)^2
 = C2 (x^2 B2/y^2) (K^2/y^2) / (4 x^2 K^2/y^2)
 = C2 B2/(4y^2)
 = R(ABC)^2.

Both circumradii are positive, so s=r, contradicting the premise.
Only the parallelogram branch remains.

## Connection to the current counting problem

In a general-position set, every four-set classified as TwoPairs is therefore
a parallelogram. Conversely, the existing source proves every such
parallelogram has exactly the two distinct radius classes. Consequently the
two-pair correction count can be expressed as a count of two unordered
chords with equal vector sum.

For each vector z, let m_z be the number of unordered pairs {p,q} of distinct
points with p+q=z. Two distinct such pairs are disjoint: if they shared p,
cancellation would make their other endpoints equal. Choosing two pairs thus
gives four distinct vertices of a parallelogram. No three collinear excludes
a degenerate parallelogram, and a four-set has at most one diagonal pairing
with equal sums.

It follows that the number P of two-pair four-sets is

P = sum_z choose(m_z,2).

This exact identification retains additive incidence information discarded
by the scalar relaxation. The no-three-collinear hypothesis also supplies
the following stronger count.

## No-three-collinear packing bound: P <= 1887

Any three distinct noncollinear points A, B, C admit only these three possible
fourth vertices for a parallelogram:

D1=A+B-C, D2=A+C-B, D3=B+C-A.

These possibilities are distinct. Their pairwise sums are
D1+D2=2A, D1+D3=2B, and D2+D3=2C. If two different completions belonged
to X, the corresponding original vertex would be their midpoint, giving
three distinct collinear points of X. Thus at most one completion of any
given triple can lie in X. Consequently two distinct parallelogram four-sets
in X cannot share three vertices.

Fix an unordered pair B of points of X. Each parallelogram containing B
has a complementary two-point set Q\\B in X\\B. Those complementary pairs
are pairwise disjoint: an intersection would make two distinct parallelograms
share the two points of B and a third point. There are 35 points outside B,
so at most floor(35/2)=17 parallelograms contain B.

Double-count the incidences (B,Q) where B is an unordered pair contained in
the parallelogram Q. Every Q contains exactly six unordered pairs, and X
has 666 unordered pairs. Hence

6P <= 666 * 17 = 11322,

which gives P <= 1887. This packing argument requires only that X have
37 distinct points with no three collinear. Identifying P with the two-pair
circumradius correction term additionally uses the geometric converse and
the existing forward implication.

This is a bound on that correction term, not a proof of the remaining H3.
No compatibility with the remaining constraints is presumed to close the
parent theorem.

## Degenerate and symmetric branches checked

- The u=0 branch is handled separately in the proof.
- Right triangles are allowed; they do not create a missing division.
- Perpendicular diagonals are allowed. They give a rhombus, which need not
  have equal diagonal lengths or equal face radii.
- Equal diagonal lengths in a parallelogram give a rectangle and hence
  concyclicity; those configurations are excluded.
- The orthocentric branch is real and requires the r != s hypothesis to
  eliminate it. The script includes an exact nonparallelogram example with
  all four radii equal.

## Verification

Run `python3 check_two_pair_converse.py`.

The script verifies the universal rational identities by symbolic polynomial
cancellation and checks the stated special configurations using exact rational
arithmetic. These computations support the algebra written above; the ordinary
proof supplies the nonzero conditions and all branches. No floating-point
inference, Lean invocation, catalog proof claim, or remote mutation is involved.
