# Off-conic completions can survive all eight-point no-rainbow constraints

## Exact scope: the two apex links are not full on these eight points

This construction has general position, no rainbow five-subset, the common
four-cycle at two same-radius apices, and both completions of their shared
chord. Those two completions lie off the common six-point support's canonical
rectangular hyperbola.

However, each apex has **six**, rather than seven, radius-r link edges on
this eight-point set. The completion vertices each have degree one there.
Thus this is a counterexample to propagation from the eight-point local data
alone. It is **not** a counterexample to a statement that additionally uses
completed twin-full links in a larger global configuration.

The purpose is to locate that missing premise exactly. A proposed conic
propagation argument must use the extra completion neighbors outside the
eight-point restriction, or another global restriction. No 37-point example,
global packing profile, or extension of this configuration is asserted.

This is an ordinary exact algebraic construction audited using SymPy 1.14.0.
It has not been formalized in Lean. All previously accepted Lean sources and
the frozen twin-full and no-rainbow-eight packets remain unchanged.

## 1. Fixed six-point support

Use the six integer points

    a=(−39,0),       b=(39,0),
    u=(−69,−72),    −u=(69,72),
    v=(46,−17),     −v=(−46,17).

Their radius is r=65. As in `W08TwinFullFanCenters-notes.md`, the four
relative centers

    (−63,−16), (33,−56), (52,39), (56,33)

have norm 65 and sum −2a. Adjacent sums plus a give u,v,−u,−v. Hence
the four-cycle on these vertices occurs at both a and b with radius 65.
Every transversal triangle with one point from each of

    {a,b}, {u,−u}, {v,−v}

has that radius.

The fixed six points lie on the same nondegenerate rectangular hyperbola

    H: 23x² + 9xy − 23y² = 34983.                         (1)

This is the canonical conic of any of its parallelogram subrings. Its
quadratic part has trace zero and negative determinant, and the right side
is nonzero.

## 2. The two off-conic completion points

Let t be the unique real root in (−13,−12) of

    p(t) = 614953 t⁶ − 87036768 t⁵ + 2942017848 t⁴
           + 15938077428 t³ − 342808260912 t²
           + 3352240073520 t + 17546330279556.

The polynomial is irreducible over the rationals. It has two real roots,
and none below −13. These facts are checked exactly by factorization and
Sturm root counts in the audit.

Define

    s = (29653 t³ + 1971216 t² + 67623660 t + 707912946)
        / (129168 t(t−26)),
    c=(s,t),       d=(−s,−t).

The denominator is nonzero on the specified root interval. Exact reduction
modulo p gives

    s²+t²−104t−1521 = 0.                                  (2)

Thus c lies on the radius-65 circle centered at (0,52), which also contains
a and b. Its negative d lies on the reflected circle centered at (0,−52).
Consequently abc and abd both have circumradius 65. General position,
verified below, makes c and d the two actual radius-65 completions of ab.

The second enforced equation is most simply written using

    rho = s²+t²,       C = −72s+69t.

It is

    rho(9945−rho)² + 4(rho−4225)C² = 0.                    (3)

For the antipodal chord cd and the point u, the squared circumradius is

    R²(c,d,u) = rho[(9945−rho)²+4C²]/(4C²).

Here 9945=|u|² and C is the determinant of c,u. General position gives
C≠0. Equation (3) therefore says R²(c,d,u)=4225, so the circumradius is 65.
The half-turn gives the same radius for cd(−u).

Equations (2) and (3) are identities at the chosen algebraic root. The audit
checks both directly; no inference from approximate roots or numerical
residuals is used.

Finally,

    23s²+9st−23t²−34983 ≠ 0,                              (4)

as an exact element of the degree-six field. Thus c is off H. Equation (1)
is even in the coordinates, so d is off H as well.

## 3. General position is an exact finite check

In the field Q[t]/(p), the audit constructs all eight actual point coordinates
and verifies that each of the 56 three-point determinants is nonzero. It also
verifies nonzero values for all 70 four-point determinants with rows

    (x, y, x²+y², 1).

The first test excludes collinear triples and duplicate points. With it in
place, the second test excludes concyclic four-sets.

Irreducibility of p ensures that a nonzero reduced field element cannot
vanish at the chosen real embedding. Thus these are exact nonvanishing
checks. They are not floating-point thresholds or genericity claims.

## 4. All five-subsets have repeated circumradii

The eight points form four antipodal pairs. Every five-subset has either
two complete pairs or exactly one complete pair.

If it has two complete pairs, their four points form a parallelogram. Two
of its triangular faces are related by the central half-turn and have equal
circumradii. Thus the five-set is not rainbow.

Suppose it has exactly one complete pair and that pair is one of the three
old support pairs {a,b}, {u,−u}, {v,−v}. The five-set then has one point from
each of the other three pairs. Taking the complete old pair together with
the single points from the other two old pairs gives two transversal
triangles of radius 65. So this five-set is also not rainbow.

The remaining case has the complete pair {c,d} and one point from each of
the three old pairs. The old transversal triangle has radius 65. The
triangle consisting of c,d and the selected member of {u,−u} also has
radius 65 by (3). The two triangles are distinct, so this case is not
rainbow either.

These cases account for respectively 24,24,8 five-subsets, covering all 56.
The ordinary geometric argument is independent of the audit's exhaustive
radius comparison.

## 5. What remains missing from twin-fullness

At a, the radius-65 link has the four-cycle on {u,−u,v,−v}, and the two
additional edges bc and bd. The b-link has the same four-cycle, and edges
ac and ad. Exact enumeration gives no other radius-65 edges in either link.

Thus c and d each have degree one in both links; all other link vertices
have degree two. In particular there is no radius-65 edge cd in either
link. The two radius-65 triangles avoiding both apices are exactly cdu
and cd(−u).

If this local configuration were embedded in a larger set where both links
became full, the missing neighbors of c,d could not belong to the existing
common four-cycle: those vertices already have degree two in both links.
Deleting that common four-cycle from a putative completed configuration
would leave both full links on the residual set. The proved residual
exclusions of sizes 5,6,7 show that adding only one, two, or three points
cannot complete this example. At least four additional points would be
required. No existence or impossibility claim is made for such a completion.

The eight-point four-face multiplicities are also explicit: six four-sets
have partition (2,2), twelve have partition (2,1,1), and fifty-two have all
four radii distinct. There is no monochromatic four-set. The six (2,2)
sets are consistent with the four antipodal pairs; this local example is
not excluded merely by a bound of eight on the global (2,2) count.

## 6. Reproducible audit and its observed result

Run:

    python research/math-fleet/recovery/20261130/hosted/audit_off_conic_local_eight.py

The script uses SymPy's exact rational polynomial, real-root isolation, and
algebraic-number arithmetic. It has no external inputs, floating-point
operations, or file writes. Its observed output records:

| Check | Result |
|---|---:|
| Degree of the irreducible defining polynomial | 6 |
| Chosen real-root interval | (−13,−12) |
| Nonzero three-point determinants | 56 |
| Nonzero four-point circle determinants | 70 |
| Off-conic completion points | Both |
| Rainbow five-subsets | 0 of 56 |
| Radius-65 link edges at each apex | 6, explicitly not full |
| Completion-vertex degree at each apex | 1 |
| Radius-65 triangles avoiding both apices | Exactly 2 |

This establishes only the advertised local counterexample. The question
whether completed twin-fullness together with all global no-rainbow
constraints forces those completions onto H remains unresolved here.
