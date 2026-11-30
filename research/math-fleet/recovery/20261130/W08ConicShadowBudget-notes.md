# Canonical conics, stronger shadow charges, and the surviving moment profile

## Result and verification boundary

This ordinary mathematical continuation combines previously separate
same-fork geometric inputs with the frozen third-shadow argument. It
does not change any accepted Lean source or previous certificate. It is
not a kernel proof or a solution of the remaining GP37 no-rainbow-five
core.

Under that hypothetical core and K=61, the new consequences are

    G=F+2Z ≤266,        x≤7,          f₆≤4,
    J≤4,               at least 57 full apex-radius classes.

Here J counts partially saturated dense classes. For any radius full
at two distinct apices a,b, at least thirteen further triangles of that
radius avoid a,b.

An exact integer profile with G=264 survives the retained scalar,
triple/five moments, full-five-extension moments, and all the aggregated
six-graph moments used here. It also has exact local 630-triangle
partitions. This identifies a concrete limitation of further linear
elimination of these same constraints: V₅₂ can be zero. The profile is
not a globally realizable bad-four family, radius coloring, or planar
configuration.

## 1. Frozen inputs and notation

Retain the definitions, provenance and proofs in
[W08ThirdShadow-notes.md](W08ThirdShadow-notes.md), frozen SHA256
9407b7d23a7a248c0c38cfb967b32d948e949644df1f33d1c0adcd528eb4a089.
In particular

    d=11322−x−δ/2−5y,                 R=864K−46620=6084,
    5H=2U+3M₂+4M₃+3M₄,
    10M₅=20d−116550+U−M₂−3M₃−6M₄,
    2H+G+19δ+226y ≤ R+B−50x,
    120H+60f₆ ≥72d−466200+60M₂+60M₃+V₅₂,             (1)
    V₅₂=Σ_Q u(n_Q)(52−n_Q),   u(n)=(n−5)(n−6)/2,
    0≤n_Q≤34,  U=Σ_Q u(n_Q),  V₅₂≥18U≥0.

The already independently replayed coefficient-31 mixed charge gives

    30f₆≥48d−349650−70H+37M₂+39M₃.                   (2)

Its prerequisite U≤8350 follows from the earlier bounds independently
of the improvements below. In particular there is no circular use of
the new G or x bounds to validate that certificate.

All full-six geometric classification dependencies remain ordinary
mathematics with exact finite algebra replays, as described in the
frozen predecessor packet. The present note additionally uses the
no-rainbow cap of eighteen points on a nondegenerate rectangular
hyperbola. It does not ascribe kernel acceptance to this entire
composition.

## 2. A fixed parallelogram has at most seven full-six extensions

The exact same-fork source is
[PARALLELOGRAM_SIX.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/shadow/PARALLELOGRAM_SIX.md),
Git blob 5140a001ee49429de4729d1dcec13f81a8f7ba0e.

For a parallelogram Q centered at the origin and written as
{u,v,−u,−v}, the source fixes the canonical conic

    Im[(z²−u²) conjugate(v²−u²)]=0.

It proves that every full-six extension of Q lies on this same
canonical conic and that its extra two points are antipodal about the
center of Q. The conic depends only on Q, not on the chosen extension.
If it is the degenerate pair of perpendicular lines, its four corners
already give two points on each line. A fifth GP point cannot lie on
either line, so there is no full-six extension in that case.

Otherwise take the actual finite intersection of X with the fixed
nondegenerate conic. It has at most eighteen points by the no-rainbow
conic cap from
[SEVEN_ON_A_HYPERBOLA.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/geometry/SEVEN_ON_A_HYPERBOLA.md),
Git blob cb0f83081cbb4777e828a545c96b1a740669f117. At most fourteen
points remain outside Q. Distinct antipodal pairs at a fixed center
are disjoint, so at most seven unordered extension pairs are possible.

Every classified full six-set supplies three distinct parallelograms,
one from each choice of two of its three antipodal pairs. Each is an
actual two-pairs four-set counted by x; the converse is not needed.
Consequently

    3f₆≤7x.                                         (3)

This improves the previous coefficient 16, which used all 33 possible
external points without restricting them to the fixed canonical conic.
It is separate from the fan-apex incidence cap I≤14P.

The source's full classification chain also excludes full six-sets
with a monochromatic four-face and those with no special face. Thus
there is no additional 528y term to retain in (3).

## 3. Two stronger charges for the conic correction

The established conic-family count in
[FULL_SIX_K61.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/shadow/FULL_SIX_K61.md),
Git blob 7781c7997ce2ac3565154df71e5781d9d32c0948, uses

    B_h≤4(s−4)q,          q≤choose(p,2),
    M_h=p[choose(s−2,3)−(p−1)(s−4)].                 (4)

Here s is the number of actual X-points on one canonical conic,
p its number of antipodal pairs, and q its assigned parallelograms.
The M_h sets have exactly one antipodal pair and three other
magnitudes. They have exactly three bad four-faces. If either
four-face omitting one endpoint of the antipodal pair were bad,
the radius difference formula would force absolute parameter product
one; one of the two signs would then give four concyclic original
points, contrary to GP.

These mixed-five families are disjoint for distinct nondegenerate
conics: two distinct irreducible conics cannot share five distinct
points. This is the same disjointness used in the source. Therefore
Σ_h M_h≤M₃ and Σ_h q≤x.

For p≤1 or q=0 the desired local estimates are immediate. Otherwise
M_h≥0 and p−1≤(s−2)/2. Hence the ratio needed to bound B_h−M_h is

    6(s−4)−2 choose(s−2,3)/(p−1)
      ≤6(s−4)−(2/3)(s−3)(s−4)
      =(2/3)(s−4)(12−s)
      =32/3−(2/3)(s−8)²
      ≤32/3.

Using q≤choose(p,2) gives

    B_h≤(32/3)q+M_h,
    B≤(32/3)x+M₃.                                   (5)

There is also a useful complementary charge

    B≤16x+M₃/2.                                     (6)

For it the relevant ratio is

    5(s−4)−choose(s−2,3)/(p−1).

The maximum over 4≤s≤37 and 2≤p≤floor(s/2) is 16, reached at
(s,p)=(10,5) and(12,6). This finite integer inequality is included in
the exact audit. It can also be checked by separating even and odd
s after maximizing p. The coefficient 32/3 in (5) is reached at
(s,p)=(8,4).

The root reviewer supplied the coefficient 16 with half of M₃;
the coefficient 32/3 form is its further quadratic simplification.
Both use the actual same-family assignment and disjoint mixed-five
counts, rather than independently chosen conics for each extension.

## 4. Elimination and the small number of parallelograms

Combine (1), (3), and (5). The retained budget multiplied by 60 gives

    120H≤60R−2360x−60G−1140δ−13560y+60M₃.

Use 60f₆≤140x and d=11322−x−δ/2−5y in (1). This yields

    2148x+60G+1104δ+13200y+60M₂+V₅₂≤16056.           (7)

All terms are nonnegative, so x≤7 and G≤267. Likewise, using (6)
instead gives

    1828x+60G+1104δ+13200y+60M₂+30M₃+V₅₂≤16056.     (8)

The small x bound strengthens the full-six incidence further. If
one center had five distinct antipodal pairs in X, choosing any two
pairs would give ten distinct GP parallelograms. Each has the
two-pairs radius pattern; a rectangle would violate no-four-concyclic
GP. Thus x≤7 implies at most four antipodal pairs at any center.
For a fixed parallelogram, at most two further pairs remain. Therefore

    3f₆≤2x,                   f₆≤4.                 (9)

Substitute (9) instead of (3) into the same eliminations. The stronger
final forms are

    2248x+60G+1104δ+13200y+60M₂+V₅₂≤16056,           (10)
    1928x+60G+1104δ+13200y+60M₂+30M₃+V₅₂≤16056.     (11)

The independent coefficient-31 inequality (2), using (5) and (9),
also gives the integer form

    3926x+1923δ+23010y+105G+111M₂+12M₃≤57402.        (12)

These statements retain V₅₂. Its nonnegativity was used only for
the easy coarse conclusions, not to rewrite the underlying moment
identity.

## 5. Parity and the sharper partial-fiber loss

The actual partner count E1=Σ m(m−1) is even, and
F+E1=255078+864K has an even right side. Thus F is even and so is
G=F+2Z. Consequently G≤267 sharpens to

    G≤266.                                          (13)

The preceding credited bound F≥53J first gives J≤5. At one apex
let k≤5 be its number of partial dense classes. If they all have
size 35, their dense loss is 59k. All other dense classes have size 36,
so the remaining thin mass is 6+k modulo 12. The thin-partition bound
gives loss at least(6+k)(6−k)=36−k². Hence

    F_a≥59k−k².

If any partial class has size at most 34, its loss is at least 116,
which is 57 more than 59. Nonnegativity of the thin loss then gives
F_a≥59k+21, which is stronger. Summing over the apices,

    F≥59J−Σ_a k_a²≥59J−J².

At J=5 this is 270, contradicting F≤G≤266. Therefore

    J≤4,                    number of full pairs≥57. (14)

For J=0,1,2,3,4 the lower values 0,58,114,168,220 are sharp as
scalar partitions: put all J size 35 classes at one apex, use one
thin class of size 6+J, and fill the remaining mass by size 12 classes.
This is not a claim of geometric attainment. The root reviewer
supplied this refinement; its residue and exceptional-size cases
were independently checked here.

## 6. At least thirteen extra triangles for a shared full radius

Let r be full at two distinct apices a,b. Let c,d be the two
r-completions of ab. As in the frozen third-shadow note, the 70
r-triangles through a or b give multiplicity 3 at c,d and 4 at each
of the other 33 vertices outside a,b.

Let T count r-triangles avoiding a,b, and e_v their incidence at v.
Then Σe_v=3T. The previously proved local G bounds for specified
multiplicities 3,4,5,6 are 18,16,12,0. Together with G_v≥0 these imply

    G_v≥16−8e_v   at the 33 ordinary vertices,
    G_v≥18−8e_v   at c,d.

For an ordinary vertex only e_v=0,1 need checking; at e_v≥2 the
right side is nonpositive. At a completion vertex e_v=0,1,2 use the
table, and e_v≥3 is again immediate. Summing,

    G≥564−24T.

For T≤12 the right side is at least 276, contradicting (13). Thus

    T≥13.                                           (15)

This bound was independently supplied and checked by the desk
reviewer. It constrains actual additional triangles. It does not
force the two longer fan-completion paths to close immediately,
and it does not assert an impossibility for T≥13.

## 7. An exact surviving aggregate profile

The following integer data satisfy all retained inequalities above:

    K=61, x=y=δ=B=U=V₅₂=M₂=M₃=f₆=Z=0,
    G=F=264, H=2910, d=11322, A=22644,
    E=M₀=109137, M₁=313831, M₄=4850, M₅=8079,
    E1=307518, Φ=21978, n₁=1332.

The triple degrees are 5 at 1332 triples and 6 at 6438 triples. Thus

    Σn_Q=45288=4d,   Σchoose(n_Q,2)=109890,
    Σchoose(n_Q,3)=142080,   U=V₅₂=0.

At the d bad four-sets, take w=3 at 4893 and w=4 at 6429. Then

    Σw=40395=5M₅,              L₅=53253.

The scalar identities and inequalities include

    Σ_j M_j=435897=choose(37,5),
    Σ_j jM_j=373626=33d,
    Σ_j choose(j,2)M_j=109890,
    5H=3M₄,  2H+G=6084,
    2(L₅−15f₆)=106506≤116400=24M₄,
    3Σchoose(n_Q,3)+60f₆=426240≥426024=8L₅.

The stronger (10) has slack 216, since 60G=15840. Thus a proposed
bound substantially below 264 cannot follow only from these scalar
conditions and V₅₂≥18U: this profile has U=0 exactly.

### Six-graph moment consistency

This profile can also match the full histograms of five-face counts
inside six-sets, the graph-triangle moment and L₅ simultaneously.
The graph convention is the complementary bad-four graph from the
third-shadow note.

| Six-vertex graph | Multiplicity | Degree counts (0,1,4,5) | Triangles | choose(f,2) |
| --- | ---: | --- | ---: | ---: |
| K₆ with one edge removed | 8875 | (0,0,2,4) | 16 | 6 |
| K₆ with two disjoint edges removed | 3 | (0,0,4,2) | 12 | 1 |
| K₆ with a perfect matching removed | 3 | (0,0,6,0) | 8 | 0 |
| K₅ with one pendant vertex | 2 | (0,1,4,1) | 10 | 0 |
| K₁,₄ and an isolated vertex | 137412 | (1,4,1,0) | 0 | 0 |
| K₁,₅ | 223020 | (0,5,0,1) | 0 | 0 |
| Three disjoint edges | 1396307 | (0,6,0,0) | 0 | 0 |
| Empty graph | 559162 | (6,0,0,0) | 0 | 0 |

These multiplicities sum to 2324784=choose(37,6). For every j the
total number of vertices of degree j is 32M_j, as required because
each five-set has 32 possible sixth points. The total triangle count
is 142080, the total choose(f,2) is 53253, and there is no complete
six-graph. Edge and first-degree moments follow as well.

This is a multiset of small graphs with compatible aggregate moments.
It is not a construction assigning them consistently to the six-subsets
of one 37-point set. In particular it does not realize the proposed
near-full graph K₆ minus one edge by six actual planar points.

### Local fiber-partition consistency

There are also compatible separate local partitions at all 37 apices.
Give 13 apices one full size 36 fiber each and 24 apices two such fibers
each, for 61 dense fibers total. Each remaining mass is 6 modulo 12.
At 11 of the first 13 apices use three size 2 fibers in place of one
size 6 fiber; all other thin fibers have size 12. At the other 26
apices use one size 6 fiber and fill by size 12 fibers.

Across all apices this gives 61 fibers of size 36, 1741 of size 12,
26 of size 6, and 33 of size 2. Their total mass is 23310, their partner
sum is 307518, and their packing slack is 264. A size 2 fiber can be
a two-edge path, so its two triangle vertices need not be isolated;
this local model does not force Z>0.

These partitions are likewise not one globally consistent triangle
coloring. Their role is to exhibit why local packing and the listed
moments alone leave room, not to supply a counterexample to the
geometric problem.

## 8. Reproducible audit and next geometric target

[W08ConicShadowBudget-audit.py](W08ConicShadowBudget-audit.py) uses only
Python's standard library. It checks both conic-charge inequalities
at every permitted finite integer parameter triple (s,p,q), the new
elimination coefficients, the partial-class residue arithmetic, every
listed moment and inequality in the integer profile, all eight graph
types directly from their edge sets, and the local fiber partitions.

The canonical-conic coverage and cap 7 bridge were independently
reviewed by both peer reviewers. The root reviewer read the exact
sources and supplied the half-M₃ charge and sharper partial-class
packing. The arithmetic replay complements these mathematical
arguments; it does not verify geometric realizability.

The dominant surviving six-graph type is K₆ with one edge removed.
It means fourteen of the fifteen actual four-subsets are bad, with
four full five-subsets. Determining whether that pattern is possible
for six GP planar points addresses the surviving profile directly.
No exclusion of that pattern is assumed in this note.

Observed audit: exit code 0, status PASS_EXACT_SCALAR_AND_MOMENT_AUDIT.
Both conic charges passed all 9996 permitted integer cases. All eight
small-graph types, all listed moment equalities and inequalities, and
all 37 local partitions passed exact integer checks. The audit source
is 8811 bytes, SHA256 5b846c236bb38ca5d4cafe6afdb97d1539621cb2a16f2847a0840ea76e237b2e.
