# The K = 61 endpoint forces two saturated fans at one apex

## Status and scope

This is an ordinary mathematical continuation and an independent exact
Python replay of two existing same-repository classification programs.
It is not a Lean proof, a kernel certificate, an accepted catalogue
submission, or a proof of the remaining H1 target.

The new endpoint deduction here is conditional on the reviewed ordinary
geometric and counting chain at commit
**7ba7373fb51429b6450b14efb39fb033a3b1db9c** of
**tharunekam/open-math-agents**. It extends that checkpoint's high-degree
charge through K = 61 and yields

    20x + 730δ + 8740y + 40F + 42M₂ + 4M₃ ≤ 30240.

In particular, F ≤ 756. The already existing packing charge F ≥ 53J
then gives J ≤ 14, so at least 47 of the 61 dense apex-radius pairs
have the maximum multiplicity 36. Some apex therefore has two distinct
radius classes of size 36. Both link graphs are 2-regular on all 36
other points.

This statement concerns the hypothetical K = 61 endpoint. It neither
excludes that endpoint nor controls every K ≥ 62. No geometric
incompatibility of two arbitrary saturated fans is asserted.

The bound F ≥ 53J is credited to section 7 of the earlier
[PACKING_RESIDUAL.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round2/h1/PACKING_RESIDUAL.md),
Git blob 3c0f1e53f7d86fff36a023d01a977d5ab2175a77. It is not a new
lemma of this note.

## 1. Actual geometric hypotheses and count dictionary

Let X consist of 37 planar points, with no three collinear and no four
concyclic. Suppose there is no five-subset whose ten triangle
circumradii are pairwise distinct. All counts below are the actual
geometric counts in the cited checkpoint, not unrelated scalar
variables chosen independently.

| Symbol | Meaning |
| --- | --- |
| d | Number of bad four-subsets |
| E | Number of five-subsets containing no bad four-subset |
| A | Ordered distinct equal-radius triangle pairs sharing a chord |
| x | d22, four-subsets with two distinct equal-radius face pairs |
| y | d4, four-subsets with all four face radii equal |
| δ | The chord-collision deficit, 22644 − A |
| K | Number of dense apex-radius pairs, with multiplicity at least 13 |
| E1 | The total ordered equal-radius triangle-partner count through an apex |
| F | Exact packing slack, defined by F + E1 = 255078 + 864K |
| H | Exact shadow slack, defined by H + 389277 = E + 25d |
| M_j | Five-subsets containing exactly j bad four-faces |
| n_Q | Number of bad four-subsets containing a triple Q |
| U | Sum over triples of u(n_Q), where u(n) = (n−5)(n−6)/2 |
| B | Four times the actual fan/parallelogram incidence count I |
| f₆ | Six-subsets all of whose four-subsets are bad |

The checkpoint uses N for the count called E1 in this table. That N
must not be confused with a dense-pair count in earlier recovery
modules.

All multiplicities, F, H, and the other displayed counts are
nonnegative integers. For the polynomial u(n), the subtraction is
interpreted in the integers or rationals, not truncated natural
subtraction. For integral n, u(n) is nonnegative, including n < 5.

The retained exact identities and inequalities are:

    A = 2d + 2x + 10y,                 A + δ = 22644,
    5H = 2U + 3M₂ + 4M₃ + 3M₄,
    0 ≤ n_Q ≤ 34,
    2H ≤ R + B − 50x − F − 19δ − 226y,
    R = 864K − 46620.

The collision identities make δ even and give

    d = 11322 − x − δ/2 − 5y.

The geometric conic charges used below are

    B ≤ 47x + M₃/7,                  B ≤ 44x + M₃.

These are existing checkpoint premises, with their ordinary proofs
reviewed there. This note does not assume their conclusions as a new
Lean interface.

The main sources are
[FULL_SIX_K61.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/shadow/FULL_SIX_K61.md)
(blob 7781c7997ce2ac3565154df71e5781d9d32c0948) and
[FULL_SIX_PROPAGATION.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/shadow/FULL_SIX_PROPAGATION.md)
(blob e96bd36e866044ec6484f4713613e752a6386210).

## 2. Extend the mixed-five charge from K ≤ 60 to K = 61

At K = 61,

    R = 864·61 − 46620 = 6084.

From the first conic estimate and the retained budget,

    2H ≤ R + M₃/7.

The shadow identity implies 4M₃ ≤ 5H and 2U ≤ 5H. Consequently

    (51/28)H ≤ 6084.

Since H is integral,

    H ≤ 3340,                       U ≤ 8350.

The original checkpoint used the weaker endpoint R ≤ 5220 to bound U
when proving K ≥ 61. The following explicit checks show its same
coefficient 36 remains valid at R = 6084.

For a triple Q, let n = n_Q and let b_Q be the sum of the weights
2/(6−k) over mixed five-sets Q+a+b, with a,b both bad extensions
of Q and k their five-set's number of bad four-faces. These weights
are 1/2, 2/3, and 1 for k = 2, 3, and 4. The existing combinatorial
charge proves

    b_Q ≤ choose(n,2),
    8b_Q ≤ 4choose(n,2) + Σ_(Q' adjacent to Q)(n_Q'−1).

There are exactly 3n distinct neighboring triples: the triples P+a,
where P is a pair in Q and a is a bad extension of Q. For integral m,

    m−1 ≤ 10 + u(m)/10,
    u(m) − 10(m−11) = (m−15)(m−16)/2 + 5 ≥ 0.

Thus the distinct-neighbor sum is at most 30n + U/10, and

    8b_Q ≤ 4choose(n,2) + 30n + 835.

For 7 ≤ n ≤ 31, the crude binomial bound suffices:

    choose(n,2)(n−6)/u(n)
      = n(n−1)/(n−5)
      = n+4+20/(n−5) < 36.

For n ≤ 6, the positive-part factor (n−6)₊ vanishes. The only
remaining degrees have the following exact checks:

| n | Upper bound for 8b_Q | 8·18(n−5) |
| --- | ---: | ---: |
| 32 | 3779 | 3888 |
| 33 | 3937 | 4032 |
| 34 | 4099 | 4176 |

Therefore, for every triple,

    b_Q(n_Q−6)₊ ≤ 36u(n_Q).

This is the required extension. It uses the actual integral shadow
identity and the distinctness of the 3n neighboring triples; replacing
that neighbor collection by a multiset would not justify the U bound.

## 3. The endpoint weighted inequality

Let w(C) count full five-sets through a bad four-set C, and put
L = Σ_C choose(w(C),2). The existing full-five pair count gives

    L ≥ 20M₅ − 10d,
    10M₅ = 20d − 116550 + U − M₂ − 3M₃ − 6M₄.

Splitting n−2 ≤ 4+(n−6)₊ in the paired-full-five charge and using
the bound from section 2 yields

    2(L−15f₆) ≤ 2M₂ + 8M₃ + 24M₄ + 36U.

Eliminating L and M₅ gives

    30f₆ ≥ 60d − 466200 − 32U − 6M₂ − 20M₃ − 48M₄
          = 60d − 466200 − 80H + 42M₂ + 44M₃.

The independently replayed classification says a full six-set consists
of three antipodal pairs on its canonical rectangular hyperbola. It
therefore contains three parallelograms; a fixed parallelogram can be
extended by at most 16 further antipodal pairs among the remaining
33 points. Hence

    30f₆ ≤ 160x.

Use B ≤ 44x+M₃ in the retained budget, multiply by 40, and substitute
the resulting upper bound on 80H into the lower bound for 30f₆.
Then use d = 11322−x−δ/2−5y. The result before imposing K = 61 is

    0 ≥ 213120 − 40R
        + 20x + 730δ + 8740y + 40F + 42M₂ + 4M₃.

At R = 6084 this becomes

    20x + 730δ + 8740y + 40F + 42M₂ + 4M₃ ≤ 30240.       (E)

All terms are nonnegative. In particular,

    F ≤ 756,             δ ≤ 40,             y ≤ 3.

For δ, the direct bound is δ ≤ 41 and its evenness sharpens this to
40. Combining δ ≤ 40 with the existing actual hull budget
38·hullCount ≤ 222+δ gives hullCount ≤ 6.

The same algebra at K ≤ 60 has positive constant at least 4320 and
recovers the checkpoint's K ≥ 61. The extension (E) is a necessary
condition at the new endpoint, not a contradiction there.

## 4. At least 47 full fans

Let J count dense apex-radius classes of multiplicity 13 through 35.
Section 7 of the cited earlier packing note proves, without restricting
the number of dense radii at any apex,

    F ≥ 53J.

For clarity, its local proof uses

    Q_a = Σ_(thin m) m(12−m),
    L_a = Σ_(dense m) (36−m)(m+24),
    F_a = Q_a+L_a−36 ≥ 0,              F = Σ_a F_a.

Each partial dense fiber contributes at least 59 to L_a. With at least
six such fibers, 59J_a−36 ≥ 53J_a. With one through five, either a
fiber has size at most 34 and contributes at least 116, or all partial
fibers have size 35. In the latter case the thin mass is 6+J_a modulo
12, and its sharp partition loss is at least 36−J_a². This proves
F_a ≥ 53J_a in all cases.

At K = 61, equation (E) gives

    53J ≤ 756 < 53·15.

Thus J ≤ 14 and at least 61−14 = 47 dense classes have multiplicity
36. As there are only 37 apices, at least one apex a supports two
distinct such radii r and s.

For a fixed (a,r), its link graph has the other 36 points as vertices,
and an edge bc exactly when triangle abc has circumradius r. The
original fixed-chord radius cap gives degree at most 2 at each vertex.
The graph has 36 edges, so the sum of its degrees is 72. Every one of
the 36 vertices must therefore have degree exactly 2.

The two radius classes at a give two 2-factors on precisely the same
36-point vertex set. They are edge-disjoint because a noncollinear
triangle has a unique circumradius and r ≠ s. Both radii are positive.

This is stronger than two arbitrary dense classes of size 13, whose
supports can be small and whose local compatibility is known to be
possible in general position.

## 5. What inversion does and does not give

Translate the common apex to 0 and invert the other points by

    p ↦ p/‖p‖².

A circumcircle of radius r through 0 becomes a line at distance
1/(2r) from 0. Consequently each full fan becomes a 2-factor all of
whose edge lines are tangent to one fixed circle centered at 0.
The two full fans use two distinct concentric circles.

Every inverted point lies strictly outside both circles. If it lay
on one circle, its two incident edges for that fan would have to use
the sole tangent line there, giving three inverted points on a line.
That would yield either three original collinear points or four
original concyclic points including the apex.

Four inverted points at the same distance from 0 give four original
points at the reciprocal distance from the apex, also forbidden by
general position.

However, inversion does not preserve circumradii or the assertion that
a five-set has ten different circumradii. A no-rainbow statement in
the original plane cannot simply be applied to the inverted set.
Any use of radius color information after inversion needs an explicit
transported equation.

The checkpoint's
[TWO_TANGENT_FANS.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/geometry/TWO_TANGENT_FANS.md),
blob 425c4174b57456899bffa3e0f33cd27d0c4e77f7, proves an obstruction
when the second graph follows the second neighbors of an oriented
cycle in the first graph and the stated tangent-sign conditions hold.
It also derives those signs when the first cycle is a convex
circumscribed polygon and the second graph uses all short diagonals.

Its contraction argument is valid under those premises: writing
f_i = arccos(d/‖p_i‖), g_i = arccos(e/‖p_i‖)−f_i with 0<e<d,
the two edge relations give

    2f_(i+1) = g_i+g_(i+2).

The scalar function g(f) has derivative strictly between −1 and 0,
so a nonconstant finite family would satisfy simultaneously
range(f) ≤ range(g) < range(f), a contradiction.

An arbitrary pair of full fans has not been shown to have that edge
pattern, to be convex, to surround the relevant disk, or to have
tangency feet within its edge segments. Those are remaining
obligations, not consequences of degree two alone.

## 6. Independent exact replay of the classification programs

Both programs were fetched from the exact checkpoint, read before
execution, and copied byte-for-byte. The actual Git blob SHA was
recomputed before execution. Each was run once, with one BLAS/OpenMP
thread, a 180-second soft CPU limit, a 185-second hard CPU limit,
a 240-second wall limit, and a 3 GiB address-space limit.

The environment used Python 3.12.14, NumPy 2.3.5, and SymPy 1.14.0.
The saved results were read back after the temporary executor outage;
no repeated job was started in response to the outage.

| Program | Exact source Git blob | SHA256 |
| --- | --- | --- |
| check_six.py | 4d373359b12e22c6789fa9314d86abae0cc561fa | 930f10059a5459baa5e63796f7e83d9b5248a2df6e5715b8a7b140f6c6c69b4d |
| check_ring_six.py | f27ecd54c1e9a2247e2825654d0f983aa84b09a4 | b7bbb12014ad369ce83c135a8ab9d05f8b12d0526c949078b7d1a900af0b8a1d |

Observed results:

| Program | Exit | Elapsed | Log SHA256 |
| --- | ---: | ---: | --- |
| check_six.py | 0 | 183.744 s | 3f470a0a1207a7d62de29090d777f4c1bcf04491566c2e50df5335e3c1bebb48 |
| check_ring_six.py | 0 | 11.969 s | c727b84decf02d7e35d7546e91dbc7326f6263c06f2bfa88d54148fa5530f9d1 |

The no-special-six program generated 13 five-label representatives,
1116 labeled five patterns, 32539 anchored six extensions, and
3791 six-label orbits. Integer-span checks rejected 3722 for general
position and 42 for extra ties. The final five orbits were excluded
over 688 finite torsion components and 20 one-parameter components.
The recorded number of unexcluded orbits is zero.

The ring program checked 1296 labeled patterns and 183 dihedral
orbits. Its output records 165 forbidden-direction eliminations, one
canonical-conic orbit, eight unit minor ideals, three collinear
factors, four nonpositive metric factors, and seven number fields.
The 234 sixth-point branches split as 183 forced collinearities,
11 forced unions of collinearity lines, and 40 unit-ideal exclusions.

The exact local sources, logs, and result JSON files are retained in
[hosted/classification-replay-7ba7373](hosted/classification-replay-7ba7373/).
The checkpoint's own independent review is
[SIX_CLASSIFICATION_REVIEW.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/root/SIX_CLASSIFICATION_REVIEW.md),
blob 71b8580a4c1c9cf38fc19e2a7bdd91f3b0e86835.

A successful exact Python replay confirms reproducibility of these
programs and their stated finite eliminations. It does not turn their
mathematical reduction, symbolic algebra engine, or ordinary geometric
bridge into a Lean kernel certificate. The full-five exclusion of a
monochromatic four-face is a separate ordinary geometric input.

## 7. The remaining aggregate and geometric gap

The checkpoint's
[SIZE_SIX_LINK_BLOCKS.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/shadow/SIZE_SIX_LINK_BLOCKS.md),
blob 4926871965e30f73cd573ca308dc9ce148721912, gives the following
feasible aggregate profile:

    K=61, x=y=δ=B=F=0, d=11322, A=22644, E1=307782,
    E=109227, Φ=21978, H=3000, U=0,
    (M₀,M₁,M₂,M₃,M₄,M₅)=(109227,313681,0,0,5000,7989),
    f₆=f₇=f₈=f₉=0.

Its triple degrees 5 and 6 occur 1332 and 6438 times, respectively.
The exact triple/five moments and the retained inequalities check
arithmetically. Equation (E) also allows the profile. No hypergraph
or planar realization has been supplied.

At F=0 every dense class would be full, so this numerical profile
would require 61 saturated fans. The checkpoint identifies the
recurrence of mixed five-sets with four bad faces, particularly
six-label configurations with just one good four-face, as a remaining
geometric constraint not captured by the aggregate inequalities.

The endpoint reduction above makes another concrete requirement
available: at least two of the full fans must cover the same 36
points from one apex, while the other full fans and the small global
packing deficit constrain the same triangle-radius coloring.
The local two-tangent-cycle problem is therefore relevant, but its
known oriented short-diagonal obstruction has not yet been connected
to these actual two 2-factors.

## 8. Two full fans force at least ten further triangles of their colors

There is a further global packing requirement on the two full radii
r ≠ s at a common apex a. Let T count all triangles avoiding a whose
radius is either r or s. At a point b ≠ a, write m_r and m_s for its
two actual radius multiplicities and put

    e_b = (m_r−2)+(m_s−2).

Both multiplicities are at least two: the full fan at a has exactly
two incident edges at b. These are precisely the triangles of that
radius through both a and b. Consequently e_b counts the triangles
of the two colors through b that avoid a, and

    Σ_(b≠a) e_b = 3T.

The local packing loss satisfies

    F_b ≥ 24 − 4e_b + 2(e_b mod 2).                       (P)

For e_b ≥ 6 the right side is nonpositive, so F_b ≥ 0 suffices.
For e_b = 0 through 5, both specified multiplicities are thin.
Their combined thin loss is at least 40. If some other partial dense
class occurs at b, its loss is at least 59, giving
F_b ≥ 40+59−36 = 63, which is more than required. The existing
thin contribution must be retained here: 59−36 alone would not
prove the e_b = 0 case.

Otherwise all remaining dense classes have size 36. Their removal
does not change the thin-mass residue modulo 12. After removing
the specified classes, the remaining thin mass has residue

    h = (630−m_r−m_s) mod 12.

Its sharp thin loss is at least h(12−h). Minimize

    m_r(12−m_r) + m_s(12−m_s) + h(12−h) − 36

over m_r,m_s ≥ 2 with m_r+m_s = 4+e_b. The complete small table is:

| e_b | Minimum local loss | Right side of (P) |
| --- | ---: | ---: |
| 0 | 24 | 24 |
| 1 | 22 | 22 |
| 2 | 16 | 16 |
| 3 | 30 | 14 |
| 4 | 40 | 8 |
| 5 | 46 | 6 |

This proves (P). Summing over the 36 points b ≠ a and using F_a ≥ 0,

    F ≥ 864 − 12T + 2Σ_(b≠a)(e_b mod 2).

If T ≤ 8, the right side is at least 768, contradicting F ≤ 756.
If T = 9, the sum of the e_b is 27, so at least one is odd and the
right side is at least 758, again a contradiction. Therefore

    T ≥ 10.

This is an actual restriction on the mutual triangle colors in a
putative K = 61 configuration. Constructing two isolated full fans
would not supply these additional same-radius triangles. The bound
still does not rule out a compatible global coloring or geometry.

An independent ordinary review recomputed the table, the parity step,
and all 69 possible values of e_b permitted by
2 ≤ m_r,m_s ≤ 36. No Lean proof is claimed for this addition.

## 9. At the exact F = 0 barrier, a radius is full at two apices

The numerical checkpoint barrier in section 7 has F = 0. Under this
additional assumption a different type of repeated full fan is
forced: two distinct apices share one full radius.

The credited F ≥ 53J bound first gives J = 0. Every dense class
therefore has size 36. As each F_a is nonnegative and their sum is
zero, each local thin partition has loss exactly 36 and total mass
630 modulo 36, hence mass 6 modulo 12.

Equality in the sharp thin-partition bound forces all its positive
parts to be 12 except one part 6. For completeness, two parts below
12 could always be replaced by their sum, or by 12 and their sum
minus 12, strictly reducing the loss while preserving total mass.
Thus a minimum-loss partition has at most one part below 12, and
the residue identifies that part as 6.

Let L be the number of distinct radii that occur in at least one full
fan. Each such radius occurs at every apex, since a full fan covers
all the other 36 points. For those L radii, count their triangle
multiplicities over all 37 apices. A baseline multiplicity 12 gives
444L. The 61 full apex-radius classes each contribute an extra 24.
There is at most one size-six class per apex, so the total downward
adjustment is at most 6·37. Their degree mass is consequently at least

    444L + 24·61 − 6·37 = 444L + 1242.

All triangle colors together have degree mass 37·630 = 23310. Hence

    444L ≤ 22068,                    L ≤ 49.

There are 61 full apex-radius pairs but at most 49 corresponding
radii. At least one radius is therefore full at two distinct apices.

This conclusion is specific to F = 0. For example, local fiber
partitions alone allow J = 12, 49 distinct full-radius colors, and
F = 684: six apices can have two size-35 classes, one size-eight
class and 46 size-12 classes; 24 can have two size-36 classes, one
size-six class and 46 size-12 classes; the remaining seven can fill
their mass with size-12 and size-six classes, with one further full
class at one of them. All 49 full colors can appear at every apex
in this scalar relaxation. This is not a consistent triangle
coloring, hypergraph, or geometric realization, and it has not been
asserted to satisfy all full-five moments.

For a single radius full at two apices a and b, the dual formulation
uses equal-radius circles C_x centered at the original points x.
Every intersection of C_a or C_b with another C_x must be a
three-circle intersection, and no four C_x share a point by the
original prohibition on four concyclic points. Reflection of a
circumcenter across a common chord produces the second possible
circumcenter. A finite-closure obstruction for this two-apex
configuration remains to be proved; the circle description alone
does not establish one.
