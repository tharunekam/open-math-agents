# A third shadow moment for the shared-radius full-fan residual

## Result and scope

This is an ordinary mathematical continuation of the same-fork checkpoint
7ba7373fb51429b6450b14efb39fb033a3b1db9c and the separately frozen
[W08MixedCharge31-notes.md](W08MixedCharge31-notes.md). It is not a Lean
proof, a catalogue acceptance, or a solution of the remaining geometric
core. The preceding coefficient-31 certificate is not changed or rerun
by this note.

Assume the hypothetical general-position 37-point configuration with no
rainbow five-set and exactly K = 61 dense apex-radius pairs. Retain all
actual count definitions and the independently replayed ordinary full-six
classification from that packet. Let F be its exact packing slack, and
let Z be the total number of isolated vertices in the original triangle
adjacency graphs at the 37 apices. Put

    G = F + 2Z.

A new third shadow count gives

    620G + 11360δ + 135920y + 652M₂ + 64M₃ + V₅₂ ≤ 322200,
    V₅₂ = Σ_Q u(n_Q)(52−n_Q) ≥ 0.

Consequently G ≤ 519, F ≤ 519, and at most nine dense classes are
partial. At least 52 of the 61 dense classes are full. The already
reviewed palette argument still gives at most 50 distinct radii among
the full classes.

For any one radius full at two distinct apices a,b, let T count its
triangles avoiding both a and b. The new bound implies

    T ≥ 3.

This excludes the cases with zero, one, or two additional triangles.
It does not exclude the shared-radius double-full-apex configuration
with three or more additional triangles.

## 1. Count dictionary and exact inputs

The underlying bad four-set family is the actual family whose four
triangle circumradii are not all distinct. Use:

| Symbol | Meaning |
| --- | --- |
| d | Number of bad four-sets |
| x | Two-pairs four-sets, previously d22 |
| y | Four-equal four-sets, previously d4 |
| A | Ordered distinct equal-radius triangle pairs sharing an edge |
| δ | 22644−A |
| E | Five-sets containing no bad four-set |
| H | E+25d−389277 |
| M_j | Five-sets with exactly j bad four-faces |
| f₆ | Six-sets all of whose fifteen four-subsets are bad |
| n_Q | Number of bad four-sets containing the triple Q |
| w(C) | Number of full five-sets containing the bad four-set C |
| L₅ | Σ_C choose(w(C),2) |
| B | Four times the total number of four-cycle components in the original apex triangle adjacency graphs |

A full five-set means all of its five four-faces are bad. A full
six-set is a set of six original planar points; it is not a six-edge
radius fiber. Here H is the scalar shadow slack, not an apex graph.

The exact collision and shadow identities are

    A = 2d+2x+10y,                  A+δ = 22644,
    d = 11322−x−δ/2−5y,
    0 ≤ n_Q ≤ 34,                 Σ_Q n_Q = 4d,
    u(n) = (n−5)(n−6)/2,          U = Σ_Q u(n_Q),
    5H = 2U+3M₂+4M₃+3M₄,
    10M₅ = 20d−116550+U−M₂−3M₃−6M₄.

All displayed subtraction identities are ordinary integer or rational
identities. In particular u is the integer polynomial, including for
n < 5; it is not a product of truncated natural subtractions. It is
nonnegative at every integral n.

The existing full-five tangent, conic charge, and independently
replayed ordinary full-six classification give

    L₅ ≥ 15M₅−6d,
    B ≤ 44x+M₃,
    3f₆ ≤ 16x.

The first inequality follows from choose(w,2) ≥ 3w−6 and
Σ_C w(C)=5M₅. The last inequality depends on the actual geometric
classification preserved in the previous packet. This note does not
replace it with a statement about abstract six-vertex graphs.

Source provenance:

- [FULL_SIX_K61.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/shadow/FULL_SIX_K61.md), Git blob 7781c7997ce2ac3565154df71e5781d9d32c0948.
- [FULL_SIX_PROPAGATION.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/shadow/FULL_SIX_PROPAGATION.md), Git blob e96bd36e866044ec6484f4713613e752a6386210.
- [W08SaturatedFans-notes.md](W08SaturatedFans-notes.md), frozen SHA256 ce5dcf446aec44bafe61aca0c68a66beae2e51567fa188409f15b841ae185404, records both classification replays and their exact source/output hashes.
- [W08MixedCharge31-notes.md](W08MixedCharge31-notes.md), frozen SHA256 2ab7f77b714dee160f80ee485cb06d50ea0e1f91c5eff585396138e934400c99, gives the coefficient-31 charge and the noncircular U ≤ 8350 prerequisite.

## 2. Retain the isolated-vertex term instead of discarding it

At apex a, the original graph has one vertex for each of its 630
triangles. Two vertices are adjacent when their triangles have the same
radius and share a second point besides a. Its maximum degree is two.
Let Z_a count isolated vertices and let Z=Σ_a Z_a.

The exact component and degree-deficit identities in
[THIRTY_NINE_DENSE_PAIRS.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round2/root/THIRTY_NINE_DENSE_PAIRS.md),
Git blob 376e62daa7867be5823c6791b30f34cf9dc243a8, are

    Φ = 23310−n₁−T_tri−B,
    n₁+2Z = 1332+2δ,
    T_tri ≤ 12y.

Therefore the retained estimate is

    Φ ≥ 21978−2δ−12y−B+2Z.                         (1)

The checkpoint used the weaker inequality obtained by dropping 2Z.
Keep it here. With the exact packing identity

    E1+F = 255078+864K

and H=E+25d−389277, the same vertex-budget elimination gives

    2H+G+19δ+226y ≤ R+B−50x,
    G=F+2Z,                 R=864K−46620.            (2)

At K=61, R=6084. In particular, use B≤44x+M₃ to obtain

    2H+G+19δ+226y ≤ 6084−6x+M₃.                   (3)

No earlier coefficient-31 prerequisite is invalidated by retaining
this nonnegative term. For example, dropping G from (2) recovers the
same bound on H used to prove U≤8350. Thus the reviewed coefficient-31
argument applies with G in the place where its weaker presentation
used F. Its endpoint conclusion is

    2x+641δ+7670y+35G+37M₂+4M₃ ≤ 19134.            (4)

## 3. Count triangles in the complementary graph of a six-set

For each six-subset S, make a simple graph on its six original labels.
The pair {i,j} is an edge exactly when S without i,j is a bad four-set.
Let f be the number of degree-five vertices and t the number of graph
triangles.

A degree-five vertex v means precisely that the five-set S without v
is full. If the graph is not complete, f≤4. Every triangle using at
least two of these f universal vertices is forced, so

    t ≥ choose(f,3)+choose(f,2)(6−f).

The relevant values are:

| f | Forced minimum t | 3t | 8 choose(f,2) |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 0 |
| 2 | 4 | 12 | 8 |
| 3 | 10 | 30 | 24 |
| 4 | 16 | 48 | 48 |

For the complete graph, f=6 and t=20, so 3t+60=120=8 choose(6,2).
Thus every graph has

    3t + 60·1_complete ≥ 8 choose(f,2).             (5)

Two exact double counts translate this local inequality:

1. A graph triangle on three labels of S leaves a complementary
   triple Q. Its three edges say exactly that each of the other
   three labels is a bad extension of Q. Therefore
   Σ_S t = Σ_Q choose(n_Q,3).
2. A pair of universal vertices gives a pair of full five-sets with
   intersection a bad four-set C. Conversely such a pair has a unique
   union S. Therefore Σ_S choose(f,2) = L₅.

The complete graphs correspond exactly to the f₆ full six-sets. Hence

    3Σ_Q choose(n_Q,3)+60f₆ ≥ 8L₅.                 (6)

The coefficient 60 accounts for the 60 already contributed by the
complete graph's twenty triangles. Using 120 here would be a valid
but unnecessarily weaker estimate.

## 4. Eliminate the first two shadow moments

The polynomial identity, valid also for n=0,1,2, is

    3choose(n,3) = 30n−120+u(n)(n+8).

There are choose(37,3)=7770 triples. Thus

    3Σ_Q choose(n_Q,3)
      = 120d−932400+Σ_Q u(n_Q)(n_Q+8).

Insert this and L₅≥15M₅−6d into (6), then substitute the exact
M₅ and H identities from section 1. The result is

    120H+60f₆ ≥ 72d−466200+60M₂+60M₃+V₅₂,
    V₅₂ = Σ_Q u(n_Q)(52−n_Q).                      (7)

Every V₅₂ summand is nonnegative because u(n_Q)≥0 and n_Q≤34.
For a coefficient check, before eliminating H the expression on the
right for 60f₆ is

    72d−466200+12U−Σ_Q u(n_Q)(n_Q+8)
       −12M₂−36M₃−72M₄.

Adding

    120H = 48U+72M₂+96M₃+72M₄

cancels M₄ and changes the U sum to V₅₂ exactly.

Multiply (3) by 60 and use 60f₆≤320x. Then (7), together with
d=11322−x−δ/2−5y, gives

    60G+1104δ+13200y+60M₂+V₅₂ ≤ 16056+32x.        (8)

Add sixteen times (4) to (8). The x terms cancel:

    620G+11360δ+135920y+652M₂+64M₃+V₅₂≤322200.    (9)

In particular 620·520=322400>322200, so G≤519. Since F≤G and
the credited checkpoint packing lemma gives F≥53J for the number
J of partial dense classes, J≤9. At least 52 dense classes are full.
The earlier palette argument excludes 51 or more distinct full radii
already at F<576, so it still applies. This gives at least two surplus
full pairs beyond one per full radius: either one radius has at least
three full apices or at least two radii each have two full apices.

## 5. Four exact local packing lower bounds

At an apex, write the actual positive radius multiplicities as a
partition of 630 with all parts m≤36. Define

    Q_a = Σ_(m≤12) m(12−m),
    D_a = Σ_(m≥13) (36−m)(m+24),
    F_a = Q_a+D_a−36,       G_a=F_a+2Z_a.

The exact dense loss is (36−m)(m+24). Each radius class of size one
gives an isolated vertex in the triangle adjacency graph, so Z_a is
at least the number of such classes. A larger radius class may also
have isolated vertices; using only size-one classes is a lower bound.

Suppose one specified thin radius has multiplicity m∈{3,4,5,6}.
Then

| Specified m | Lower bound on G_a |
| ---: | ---: |
| 3 | 18 |
| 4 | 16 |
| 5 | 12 |
| 6 | 0 |

If any other dense class is partial, its loss is at least 59, so
even 59+m(12−m)−36 proves every bound in the table. Otherwise all
dense classes have size 36. The remaining thin mass is congruent to
630−m modulo 12. The sharp thin-partition bound gives, for m=3,4,6,
remaining losses at least 27,20,0, respectively. Including the
specified class and subtracting 36 yields 18,16,0.

For m=5 the remaining thin mass is 1 modulo 12 and odd. Its loss is
at least 11 and is odd. If it exceeds 11, it is at least 13, giving
F_a≥35+13−36=12. If it equals 11, there is exactly one non-twelve
remaining thin class: its size must be 1 or 11. The residue forces
size 1. This supplies Z_a≥1 and hence

    G_a ≥ (35+11−36)+2 = 12.

These are scalar partition lower bounds. The equality case does not
specify the shape of the size-five radius link or imply geometric
closure.

## 6. Two full apices need at least three further triangles

Let radius r be full at distinct apices a,b. A full fan has 36 edges
on 36 other vertices and maximum degree two, so it is 2-regular.
The chord ab consequently has exactly two r-completions c,d. There
are 36+36−2=70 distinct r-triangles through a or b.

At c,d, these triangles give r-multiplicity 3: two from each fan,
with the triangle through a,b counted twice. At every one of the
other 33 vertices outside a,b they give multiplicity 4. This uses
actual triangle incidence, without any assumption on the relative
positions of the two fan cycles.

Let T be the number of further r-triangles avoiding a,b. With no
such triangles the table above gives

    G ≥ 2·18+33·16 = 564.

If T≤2, every remaining vertex's multiplicity increment is at most
two. At an ordinary vertex, increments one and two lower the bound
16 to 12 and 0, respectively, for reductions 4 and 16. At a completion
vertex c or d the corresponding reductions from 18 are only 2 and 6.
Thus it is safe to maximize the total reduction as if all affected
vertices were ordinary.

- T=0 gives G≥564.
- T=1 gives three increments one, so G≥564−12=552.
- T=2: the two distinct triangles intersect in k≤2 vertices. There
  are k increments two and 6−2k increments one. The maximum reduction
  is 16k+4(6−2k)=24+8k≤40, so G≥524.

All three possibilities contradict G≤519. Therefore T≥3.

No further triangle is assumed to be present merely because two
circumcenters reflect across a chord. No claim is made that the two
longer completion paths close after one edge. The exact surviving
geometric task is to control three or more additional triangles and
their interaction with the two full links and the other endpoint
counts.

## 7. Reproducible checks and remaining status

[W08ThirdShadow-audit.py](W08ThirdShadow-audit.py) uses only Python's
standard library. It checks (5) on all 32768 simple graphs on six
labeled vertices, the integer polynomial identity on all 35 possible
triple degrees, the four local lower bounds by an exact 630-mass
partition dynamic program, and all possible two-triangle overlap
degrees including the two completion vertices. These checks complement
the proofs above; they do not verify the geometric classification or
the full original counterexample assumptions.

Observed replay: exit code 0, status PASS_EXACT_FINITE_AUDIT; all 32768
graphs passed, with 5805 equality cases and minimum slack zero. The
630-mass partition minima were exactly 18,16,12,0, and the overlap
minima for T=0,1,2 were exactly 564,552,524. The audit source is 4731
bytes, SHA256 dfebba9d13e15bef1448fac2bf2fe547fa17b2f01dce92d10901d950476005f4.

The third-shadow graph argument and the elimination coefficients were
independently reviewed by both the workspace and desk reviewers. The
desk review also checked the T≤2 local overlap argument. The exact
retained Z term is displayed in section 2 with its original source
rather than being treated as an unexamined strengthening. This note's
statements remain ordinary mathematics, with no new Lean acceptance
claimed.
