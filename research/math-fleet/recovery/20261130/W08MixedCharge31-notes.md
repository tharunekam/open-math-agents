# A 31U mixed-five charge and repeated full radius at K = 61

## Result and verification boundary

This is an ordinary mathematical continuation of the exact same-fork
checkpoint 7ba7373fb51429b6450b14efb39fb033a3b1db9c. Its finite
arithmetic step is accompanied by an exact rational dual certificate
and a standard-library Python verifier. It is not a Lean proof,
catalogue acceptance, or a solution of the remaining geometric core.

The new charge is

    Σ_Q b_Q(n_Q−6)₊ ≤ 31U                   when U ≤ 8350.

It improves the coefficient 36 used in the checkpoint's full-five
overlap count. At the hypothetical K = 61 endpoint, combine it with
the sharper integer tangent choose(w,2) ≥ 3w−6 for the number of
full-five extensions of a bad four-set. The result is

    2x + 641δ + 7670y + 35F + 37M₂ + 4M₃ ≤ 19134.

Thus F ≤ 546, at most ten dense classes are partial, and at least
51 dense apex-radius classes are full. A separate common-palette
packing argument shows that these full classes use at most 50
different radii. Consequently one radius is full at two distinct
apices.

This excludes the previous local fiber relaxation with J = 12,
49 distinct full colors, and F = 684. It does not assert that two
full apices of one radius are geometrically impossible.

The already reviewed definitions, exact checkpoint sources, replay
receipts, and K = 61 bound U ≤ 8350 are preserved in
[W08SaturatedFans-notes.md](W08SaturatedFans-notes.md), frozen at
SHA256 ce5dcf446aec44bafe61aca0c68a66beae2e51567fa188409f15b841ae185404.
The present note is separate so those bytes remain unchanged.

## 1. The existing local charge

Retain the actual bad four-set family on the 37 points. Its triple
adjacency graph has one vertex for each triple Q; two vertices are
adjacent when their union is a bad four-set. If n_Q is the number
of bad four-sets containing Q, then

    0 ≤ n_Q ≤ 34,                       deg(Q) = 3n_Q.

The 3n_Q neighbors are distinct: each is obtained by replacing one
of Q's three points by a bad extension outside Q.

For integral n put

    u(n) = (n−5)(n−6)/2,                U = Σ_Q u(n_Q),
    w_Q = (n_Q−6)₊.

Here u is an integer polynomial, not a truncated natural subtraction.
It is nonnegative at every integral n. For n ≥ 7,

    u(n) = w(w+1)/2,                    n = w+6.

Let b_Q be the existing mixed-five charge: sum 2/(6−k) over unordered
pairs of bad extensions of Q whose five-set has k = 2, 3, or 4 bad
faces. The checkpoint proves both inequalities

    b_Q ≤ choose(n_Q,2),
    8b_Q ≤ 4choose(n_Q,2) + Σ_(Q' adjacent to Q)(n_Q'−1).   (1)

The source is
[FULL_SIX_K61.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/shadow/FULL_SIX_K61.md),
Git blob 7781c7997ce2ac3565154df71e5781d9d32c0948.
The coefficient-31 argument below needs only this simple graph,
its degree bounds, (1), and U ≤ 8350.

Write the total positive-degree charge as

    C₊ = Σ_Q b_Q w_Q.

## 2. Separate high triples from the directly controlled triples

Call a triple high when n_Q ≥ 27. Write H for this family and h for
its size. Its positive weights lie between 21 and 28. If H is
nonempty, put

    W = Σ_(Q∈H) w_Q > 0.

Since every high triple contributes at least u(27) = 231 to U,

    1 ≤ h ≤ 36,                        21h ≤ W ≤ 28h.

Indeed 37·231 = 8547 > 8350.

For positive low weights 1 ≤ w ≤ 20, the naive bound in (1) leaves
the nonnegative credit

    D(w) = 31u(w+6) − choose(w+6,2)w
         = w(−w²+20w+1)/2 ≥ 0.                          (2)

The last quadratic is at least one on the integral interval 1 to 20.
Triples of degree at most six have zero charge and nonnegative u.
Therefore, if H is empty, C₊ ≤ 31U follows immediately. No division
by W or certificate case is used in this branch.

For a high triple, use n_Q'−1 ≤ 5+w_Q' in the second inequality
of (1). Its contribution is at most

    I(w_Q) + (w_Q/8)Σ_(Q' adjacent to Q)w_Q',

where

    I(w) = w(w+6)(2w+25)/8.

The difference between its coefficient-31 budget and this intrinsic
part is

    G(w) = 31u(w+6) − I(w)
         = w(−2w²+87w−26)/8.                             (3)

The remaining weighted adjacency sum has its source vertex only
in H. An edge joining two high vertices contributes 2ww′. An edge
from a high vertex of weight w to a low vertex of weight m
contributes wm once. This asymmetry is essential.

## 3. Complete the high family to a clique

For an upper estimate on the last weighted sum, we may replace the
triple adjacency graph by a graph in which H is a clique, while
retaining every original degree upper bound 3n_Q.

Add a missing edge between high vertices Q and Q′. If an endpoint
is at its degree bound, first remove one of its edges to a vertex
outside H. Such an edge exists: a high vertex has degree bound
at least 81, whereas it has at most h−1 ≤ 35 high neighbors.
If its current degree is below the bound, no removal is needed.
Removing an edge only decreases the degree of its low endpoint.

Every removed low weight is at most 20, including zero-weight
vertices. The increase in the high-sourced weighted sum is at least

    2ww′ − 20w − 20w′ ≥ 42 > 0,

because w,w′ ≥ 21. Repeating this operation completes H. Counts
and weight labels are held fixed; the modified graph is an upper
relaxation, not asserted to remain an actual triple graph.

After completion, a high vertex of weight w has at most

    3(w+6)−(h−1) = 3w+19−h

neighbors outside H.

Let a_w count high vertices of weight w. For each low weight
m ∈ {1,...,20}, define an effective count

    z_m = (1/W)Σ_(Q∈H) w_Q ·
                    #{neighbors of Q having weight m}.

If N_m is the actual number of low vertices of weight m, then
0 ≤ z_m ≤ N_m. A fixed low vertex receives at most the full high
weight sum W, proving this comparison.

The effective counts satisfy

    Σ_m z_m
      ≤ (1/W)Σ_(Q∈H) w_Q(3w_Q+19−h)
      ≤ 103−h,

using w_Q ≤ 28. Their u-budget is

    Σ_w a_w w(w+1)/2 + Σ_m z_m m(m+1)/2 ≤ 8350.           (4)

This follows from z_m ≤ N_m and nonnegativity of all discarded
u-values, including the degree-at-most-six vertices.

The high-high contribution after completion is exactly

    W² − Σ_w a_w w².

The high-low contribution is exactly WΣ_m mz_m. Replacing the
actual low credit N_mD(m) by the smaller z_mD(m) is allowed by
(2). We have consequently proved

    C₊−31U ≤ W²/8
      + Σ_w a_w[-w²/8−G(w)]
      + Σ_m z_m[Wm/8−D(m)],                             (5)

subject to a_w,z_m ≥ 0, (4), and

    Σ_w a_w = h,               Σ_w wa_w = W,
    Σ_m z_m ≤ 103−h.                                    (6)

The indices w range from 21 to 28 and m from 1 to 20.
Allowing the a_w to be real in this final relaxation only enlarges
the possibilities.

An independent ordinary reviewer checked the completion argument,
its high-sourced edge multiplicities, the effective counts, and the
polynomial identities (2)–(5). This review is separate from the
finite arithmetic replay below.

## 4. Exact rational dual certificate for the final relaxation

The remaining choices h and W are integers. For fixed h,W,
write W = ah+r with 0 ≤ r < h. The least possible high u-cost is

    (h−r)a(a+1)/2 + r(a+1)(a+2)/2.

The discrete convex inequality

    u(w+6) ≥ a(a+1)/2 + (a+1)(w−a)

proves that lower bound; its slack is (w−a)(w−a−1)/2.
Pairs h,W with cost above 8350 can be discarded. Exactly 2699
pairs remain.

For each pair the certificate supplies rational numbers
λ, μ, α, β, with λ,μ ≥ 0, satisfying

    λ·w(w+1)/2 + α + βw ≥ −w²/8−G(w)       (21 ≤ w ≤ 28),
    λ·m(m+1)/2 + μ ≥ Wm/8−D(m)             (1 ≤ m ≤ 20).

Multiply these inequalities by a_w and z_m, respectively, and use
(4)–(6). The right side of (5) is at most

    W²/8 + 8350λ + (103−h)μ + hα + Wβ.                  (7)

Every listed rational bound (7) is strictly negative. The largest
is −4741/7, in case h=1,W=28. Thus C₊ < 31U whenever H is
nonempty, and section 2 handles the empty case. This proves the
claimed non-strict bound in all cases.

Files:

- [W08MixedCharge31-certificate.json](W08MixedCharge31-certificate.json)
  contains all 2699 rational dual witnesses.
- [W08MixedCharge31-certificate.py](W08MixedCharge31-certificate.py)
  checks the exact domain, absence of duplicate or missing cases,
  multiplier signs, all 75572 rational dual inequalities, and
  strict negativity of every final bound.

The default replay uses only Python's standard library:

    python W08MixedCharge31-certificate.py

Observed artifact readback:

    status: PASS_EXACT_RATIONAL_REPLAY
    case_count: 2699
    dual_inequalities_checked: 75572
    worst_upper_bound: -4741/7
    worst_case: [1, 28]

Exact bytes:

| File | Bytes | SHA256 |
| --- | ---: | --- |
| Certificate JSON | 268095 | 563702fe81b34bc457418496541c7a9a20aade60bc038460d6e80a1635a95a95 |
| Generator and exact verifier | 7737 | d3a16b0e67e639b1097b9d37b9d4665fe8df1456e79598ca243258599128dd53 |

SciPy 1.17.0, NumPy 2.3.5, and Python 3.12.14 were used to discover
the candidate duals. The optional regeneration mode reconstructs
them with the same solver interface. Solver results are never
accepted directly: all candidates are converted to rational
fractions and checked exactly before the JSON is written.
Verification of the saved JSON uses no floating-point computation
or optimization library. The certificate binds the verifier's exact
source hash and the fixed mathematical parameters.

This is a reproducible ordinary finite arithmetic certificate.
Its graph reduction and geometric inputs are not automatically
kernel-verified by a successful Python replay.

## 5. A sharper full-five pair moment

Return to the geometric K = 61 configuration and the count dictionary
in the preceding notes. The bound U ≤ 8350 follows before using the
new charge:

    2H ≤ 6084+M₃/7,       4M₃ ≤ 5H,
    H ≤ 3340,            2U ≤ 5H.

Thus there is no dependence of that prerequisite on the conclusion
F ≤ 546.

Let w(C) count full five-sets containing a bad four-set C, and let
L₅ = Σ_C choose(w(C),2). The exact incidence sum is
Σ_C w(C) = 5M₅. The integer inequality

    choose(w,2) ≥ 3w−6

has slack (w−3)(w−4)/2 ≥ 0. It gives

    L₅ ≥ 15M₅−6d.                                      (8)

The paired-full-five argument from
[FULL_SIX_PROPAGATION.md](https://github.com/tharunekam/open-math-agents/blob/7ba7373fb51429b6450b14efb39fb033a3b1db9c/research/erdos827-continuation/round3/shadow/FULL_SIX_PROPAGATION.md),
blob e96bd36e866044ec6484f4713613e752a6386210, now gives

    2(L₅−15f₆) ≤ 2M₂+8M₃+24M₄+31U.                    (9)

Use the exact pair-shadow identity

    10M₅ = 20d−116550+U−M₂−3M₃−6M₄.

Combining (8) and (9), then eliminating M₄ through
5H = 2U+3M₂+4M₃+3M₄, yields

    30f₆ ≥ 48d−349650−28U−5M₂−17M₃−42M₄
          = 48d−349650−70H+37M₂+39M₃.                 (10)

The U coefficient cancels exactly; this is why coefficient 31 is
useful beyond another small change to a numerical relaxation.

The existing conic charge B ≤ 44x+M₃ and the retained budget imply

    70H ≤ 35R−210x−35F−665δ−7910y+35M₃,
    R = 864K−46620.

Substitute this and d=11322−x−δ/2−5y into (10). The result is

    30f₆ ≥ 193806−35R
           +162x+641δ+7670y+35F+37M₂+4M₃.

The independently replayed ordinary full-six classification gives
30f₆ ≤ 160x. At K=61, R=6084, so

    2x+641δ+7670y+35F+37M₂+4M₃ ≤ 19134.                 (11)

Every term is nonnegative. Since F is integral,

    F ≤ 546.

The credited earlier bound F ≥ 53J for the number J of partially
saturated dense classes gives J ≤ 10. Hence at least 61−10=51
dense apex-radius classes have size exactly 36.

## 6. A short common-palette obstruction to all full radii being distinct

Let L be the number of distinct radii having a full fan at some apex.
Every one of those radii is present at every apex: the full 2-regular
link has two edges incident to each of the other 36 vertices.

Assume L ≥ 51. At an apex a let k_a be its total number of dense
radius classes, including partial classes, and use the exact
checkpoint loss definitions

    Q_a = Σ_(thin classes) m(12−m),
    D_a = Σ_(dense classes) (36−m)(m+24),
    F_a = Q_a+D_a−36 ≥ 0.

The name D_a here denotes the dense packing loss, not the global
bad-four-set count d. Its exact dense summand must be retained; it
is not equal to m(36−m).

At least 51−k_a of the palette's radii are thin at a, each with
multiplicity between 2 and 12. Their total mass is at most
630−Σ_dense m. For each such thin multiplicity,

    m(12−m) ≥ 2(12−m).

It follows that

    Q_a ≥ 2[12(51−k_a)−630+Σ_dense m]
        = −36+2Σ_dense(m−12).

For dense 13 ≤ m ≤ 36, the exact loss has the useful lower bound

    (36−m)(m+24) ≥ m(36−m),
    2(m−12)+m(36−m)
      = 48+(36−m)(m−2) ≥ 48.

Consequently

    F_a ≥ 48k_a−72.

If k_a ≤ 1, nonnegativity gives F_a ≥ 24(k_a−1).
If k_a ≥ 2, the last inequality gives the same conclusion because
48k_a−72 ≥ 24k_a−24. Summing over the 37 apices,

    F ≥ 24Σ_a k_a−24·37
      = 24·61−24·37
      = 576.

This contradicts F ≤ 546. Therefore L ≤ 50, while there are at
least 51 full apex-radius classes. At least one radius is full
at two different apices.

The argument accounts for every apex's complete 630-triangle
partition and all 61 dense classes. It does not assume that a
partial dense radius belongs to the common full-radius palette.
It also does not require a numerical optimization of the 37 local
partitions.

## 7. The new remaining geometric configuration

In the hypothetical K = 61 configuration, there are now both:

- two distinct full radii at some one apex, because at least 51
  full classes are distributed over 37 apices;
- one full radius at two distinct apices, because those full
  classes use at most 50 radii.

The second configuration was previously forced only in the special
F = 0 scalar barrier. The coefficient-31 charge and palette argument
extend it throughout the K = 61 endpoint.

If a and b are the two full apices of one radius r, the shared chord
ab has exactly two r-completions c,d. Deleting b from the a-link
and a from the b-link leaves a c–d path and disjoint cycles in each
graph. Three-face closure shows that cd is an edge in one link
exactly when it is an edge in both; that case makes abcd a
monochromatic four-set.

Finiteness by itself does not make either path the single edge cd.
An independent geometric review supplied a concrete four-point
warning: a=(-1,0), b=(1,0), c=(7/5,6/5), d=(1,-2) are in general
position and satisfy R²(abc)=R²(abd)=2, while R²(acd)=26/9 and
R²(bcd)=26. Reflection of the two shared-chord circumcenters
therefore does not identify their third vertices or force the
remaining two face radii.

That four-point example is not a counterexample to the two-full
37-point configuration. It identifies why a further geometric
argument must control the longer c–d paths and their interaction.
No such contradiction, and no conclusion for every K ≥ 62, is
claimed here.
