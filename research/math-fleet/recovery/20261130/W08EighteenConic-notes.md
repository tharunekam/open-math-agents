# W08: eighteen points on one branch and a monic sextic

Date: 2026-11-30 UTC. Status: **independently reviewed mathematical derivation, not formalized**. This document preserves the eighteen-point improvement to the common rectangular-conic argument. It contains no Lean declaration, new axiom, catalogue submission, or assertion that the remaining geometric and counting bridges have passed a kernel check.

The proposed geometric consequence is:

> Thirty-five planar points in the original general position, all lying on one nondegenerate rectangular hyperbola, contain five points with pairwise distinct triangle circumradii.

Its intended fan consequence is:

> In a hypothetical no-rainbow configuration of thirty-seven points in the original general position, a supported four-set has at most thirty external fan apices.

Both consequences still require the formal geometric realization, same-branch selection, and counting arguments detailed below. This derivation does not put an arbitrary configuration on one common conic, and it does not claim the full Erdős 827 target.

The derivation is separate from the frozen `W08ConicRows.lean` quartic module. That module addresses constant rows at one apex on nineteen same-branch points. The argument here uses eighteen same-branch points, forces one global color palette, and derives a sextic from constant sums over all triangles incident with each apex. No existing source was changed to assert this new route.

## 1. Geometric input and the abstract coloring problem

Suppose a set of points lies on a nondegenerate rectangular hyperbola. A justified Euclidean translation and orthogonal coordinate change give

\[
P(t)=\left(t,\frac{\kappa}{t}\right),\qquad \kappa\ne0,
\]

with distinct nonzero parameters. An arbitrary affine or projective change of coordinates is insufficient because it need not preserve circumradii.

Select eighteen parameters of the same sign. The radius factorization and the positive-product circle identity in [W08ConicBranch-notes.md](W08ConicBranch-notes.md) imply that two distinct triangles sharing an edge cannot have the same circumradius: equality forces the four points to be concyclic. The original general-position hypothesis excludes that possibility.

Thus the abstract combinatorial input is a finite set `X` of size eighteen and a color function on its three-subsets satisfying:

1. Every four-subset is rainbow: its four triangular faces have pairwise different colors.
2. No five-subset is rainbow.

The second condition is the contradiction hypothesis. The coloring argument below is independent of the radius formula until its final application. In particular, it does not assume `d4 = 0` as an unrelated budget premise, a bound on the number of dense radii, or a one-dense condition.

## 2. Proper link colorings and exact collision saturation

Fix an apex `a ∈ X`. Color the edges `{b,c}` of the complete graph on `X \ {a}` by the color of the triangle `{a,b,c}`. Two edges meeting at `b` correspond to two triangles sharing the original edge `{a,b}`. The four-set rainbow condition makes their colors different. The link coloring is therefore proper.

For a color `r`, let `m(a,r)` be the number of edges of that color in the apex link. Each such class is a matching on seventeen vertices, so

\[
0\le m(a,r)\le8.
\]

The finite global palette is the image of the valid three-subsets of `X` under the color function. Summing over that palette permits zero-size classes and involves no infinite color sum.

Let

\[
J=\sum_{a\in X}\sum_r\binom{m(a,r)}2.
\]

Each unordered pair of distinct edges from one link color class consists of disjoint edges. Together with its apex, it determines a five-set and an unordered equal-color pair of triangles whose intersection is that apex.

Conversely, any non-rainbow five-set contains distinct equal-color triangles. Their intersection cannot have size two, because that would contradict the four-set rainbow condition. Two three-subsets of a five-set intersect, so their intersection has exactly one point, their union is the whole five-set, and the collision is counted at its unique apex. Consequently the collision-to-five-set map is surjective and

\[
\binom{18}{5}=8568\le J.
\]

For every integer `0 ≤ m ≤ 8`,

\[
2\binom m2=m(m-1)\le7m,
\]

with equality exactly when `m = 0` or `m = 8`. Here the displayed product identity can be interpreted over the integers; the corresponding natural-number identity also holds at `m = 0` with truncated subtraction.

Each apex link contains

\[
\binom{17}{2}=136
\]

edges. Therefore

\[
17136
=2\binom{18}{5}
\le2J
\le7\sum_{a,r}m(a,r)
=7\cdot18\cdot136
=17136.
\]

Both ends are equal. Every class-level slack is nonnegative, so each must vanish. **Every nonempty link color class has exactly eight edges.** It is a matching covering sixteen of the seventeen link vertices, with one omitted vertex.

The unordered convention matters: `J` uses `choose(m,2)`, whereas the equality above uses `2J = Σ m(m−1)`. There is no additional factor of two in the apex or five-set indexing.

## 3. The active-vertex divisibility argument

Fix a color `r` in the finite global triangle palette. Call a vertex active if it belongs to at least one triangle of color `r`, and let `k` be the number of active vertices.

At an active vertex, the incident color class has exactly eight edges by saturation. Its matching uses sixteen distinct other vertices. Every one of those vertices is also active, because it belongs to one of the same color-`r` triangles. Hence

\[
17\le k\le18.
\]

Let `t_r` be the number of triangles of color `r`. Count vertex-triangle incidences for this color. Each active vertex has degree eight, each inactive vertex has degree zero, and every triangle has exactly three vertices. Thus

\[
8k=3t_r.
\]

Since `gcd(8,3)=1`, it follows that `3` divides `k`. The only multiple of three between seventeen and eighteen is eighteen. Therefore

\[
k=18,\qquad t_r=48.
\]

**Every global triangle color appears at every apex**, and it appears in exactly eight incident triangles there. At any apex, the 136 link edges are divided into eight-edge classes, so the common global palette has exactly

\[
136/8=17
\]

colors. As a consistency check, seventeen global classes of forty-eight triangles account for all

\[
17\cdot48=816=\binom{18}{3}
\]

triangles.

This inference does not assume identical palettes at different apexes. The active-vertex argument proves that equality. It is the additional ingredient unavailable from the mere statement that every link is a near-perfect-matching decomposition.

## 4. Constant apex sums

Give the global palette any fixed real weight function `w`. Because each color appears in exactly eight triangles at every apex,

\[
\sum_{\substack{T\subseteq X,\ |T|=3\\a\in T}}w(c(T))
=8\sum_{r\text{ in the global palette}}w(r)
\]

is independent of `a`.

For the geometric application, the color is the actual nonnegative circumradius and the weight is `w(r)=r²`. Write

\[
C=\sum_{r\text{ in the global palette}}r^2,
\qquad H=8C.
\]

Then the sum of the squared circumradii of all 136 triangles incident with an apex is the same real number `H` at every apex.

Each incident triangle is indexed once by an **unordered** pair of the other seventeen vertices. A double sum over ordered pairs would be twice this quantity and must not be substituted without adjusting the coefficients.

## 5. Squared parameters and the exact apex expansion

Let `V` be the set of the eighteen squared parameters on the chosen branch and put

\[
K=\kappa^2>0.
\]

The set `V` has eighteen distinct positive elements because squaring is injective on a fixed-sign branch. For an apex parameter `a`, write `A=a²∈V`. Define the constants

\[
S=\sum_{v\in V}v,
\qquad
T=\sum_{v\in V}\frac1v,
\]

\[
E_2=\sum_{\{u,v\}\in\binom V2}uv,
\qquad
F_2=\sum_{\{u,v\}\in\binom V2}\frac1{uv}.
\]

Both pair sums are over unordered two-element subsets. They are independent of the chosen apex.

For the triangle with squared parameters `A,u,v`, the exact radius formula is

\[
R(A,u,v)^2=
\frac{(Au+K)(Av+K)(uv+K)}{4KAuv}.
\]

All denominator factors are nonzero. Expanding gives

\[
4K R(A,u,v)^2
=Auv+K(A+u+v)
+K^2\left(\frac1A+\frac1u+\frac1v\right)
+\frac{K^3}{Auv}.
\]

Put `W=V\{A}`. Then `|W|=17`, and deleting the pairs involving `A` gives

\[
\sum_{\{u,v\}\in\binom W2}uv
=E_2-A(S-A),
\]

\[
\sum_{\{u,v\}\in\binom W2}\frac1{uv}
=F_2-\frac1A\left(T-\frac1A\right).
\]

Each element of `W` occurs in sixteen unordered pairs of `W`, so

\[
\sum_{\{u,v\}\in\binom W2}(u+v)=16(S-A),
\qquad
\sum_{\{u,v\}\in\binom W2}\left(\frac1u+\frac1v\right)
=16\left(T-\frac1A\right).
\]

Summing the radius expansion over the 136 unordered pairs yields

\[
\begin{aligned}
4K\sum_{\{u,v\}\in\binom W2}R(A,u,v)^2
={}&A^3-SA^2+(E_2+120K)A\\
&+16KS+16K^2T\\
&+\frac{120K^2+K^3F_2}{A}
-\frac{K^3T}{A^2}+\frac{K^3}{A^3}.
\end{aligned}
\tag{1}
\]

The coefficient `120` is exactly `136−16`. In particular, the coefficient of the `K A` term and that of the `K²/A` term come from the same exclusion calculation. No natural-number subtraction is used when rearranging these real identities.

## 6. The monic sextic contradiction

The apex sum in (1) is the constant `H=8C`. Multiply the equality by `A³`. Every `A∈V` is a root of

\[
\begin{aligned}
P(Z)={}&Z^6-SZ^5+(E_2+120K)Z^4\\
&+(16KS+16K^2T-4KH)Z^3\\
&+(120K^2+K^3F_2)Z^2-K^3TZ+K^3.
\end{aligned}
\tag{2}
\]

Substituting `H=8C` gives the cubic coefficient

\[
16KS+16K^2T-32KC.
\]

The polynomial is **monic of degree six**. Its leading coefficient is exactly one, independent of every geometric parameter and all finite sums. It therefore cannot have eighteen distinct real roots. This contradicts the no-rainbow-five-set hypothesis for the eighteen same-branch points.

The pinned Mathlib theorem

```lean
Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
```

can supply the eventual finite-root contradiction: prove the polynomial has natural degree at most six, prove all eighteen evaluations vanish, and conclude that it is zero. Its coefficient of degree six would then say `1 = 0`. This is a proposed formalization route, not a completed Lean application for the sextic.

## 7. Thirty-five common-conic points and the fan-apex bound

A nondegenerate rectangular hyperbola has two parameter-sign branches. Among thirty-five nonzero parameters, at least eighteen have the same sign. General position is inherited by a subset and preserved by an isometry. The preceding argument would therefore give a rainbow five-set among any thirty-five such common-conic points.

For the original fan application, fix a four-set `Q` and its set of external fan apices. The pinned original `OMA.FanHyperbola.on_hyp` is label-free: after fixing two suitable labels in `Q`, it places every fan apex and all four vertices of `Q` on the same quadratic equation. The source's `label` and `nondeg` results certify a nonzero trace-zero quadratic part for that chosen equation.

If `Q` had at least thirty-one external apices, their union with `Q` would contain at least thirty-five distinct points. A trace-zero nonzero quadratic part has an invertible indefinite symmetric matrix. After translating to its center, the only degenerate case is a pair of perpendicular lines. The original no-three-collinear hypothesis allows at most four points on those two lines, so that degeneration cannot contain this thirty-five-point subset. The remaining locus can be normalized isometrically to a nondegenerate rectangular hyperbola.

Thus the proposed common-conic theorem would contradict the original no-rainbow hypothesis whenever the number of external apices is at least thirty-one. The resulting bound is

\[
\#\{a\in X:a\notin Q\text{ and }\operatorname{FanCycle}(a,Q)\}\le30.
\]

This implication concerns one supported four-set and its own fan conic. It does not require all thirty-seven points to be on that conic. It also does not establish a contradiction for all no-rainbow configurations by itself; integrating the stronger apex cap into the remaining global argument is a separate step.

## 8. Exact provenance and remaining proof obligations

The original fan-conic source is

`proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean`

at project commit `9022c04362ddea54f83818720ab39cf3251986c7`, Git blob `038270f2f0f784441c5e29905911ccc56f85c6d0`. Its `on_hyp`, `cf`, `label`, and `nondeg` statements were the source-level basis for the fan consequence. Original geometric and center-count work is credited to `@bnb9001`, with the source's reused chord geometry credits retained in the recovery modules. [Exact source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean).

The finite-root API was inspected at Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, file `Mathlib/Algebra/Polynomial/Roots.lean`, Git blob `d1eebd0d5f407427175cc06bb87e7cc1eb73861e`. [Pinned source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Roots.lean).

The remaining formal obligations are explicit:

1. Normalize the actual original trace-zero quadratic equation by an isometry and exclude its two-line case using original general position.
2. Connect the displayed rational expression to the original `Erdos827.OnCircleOfRadius` predicate, including uniqueness of the nonnegative radius and the positive-product four-point-circle implication.
3. Select eighteen same-sign parameters, prove the four-set rainbow condition, and prove cardinality/injectivity for their squared-parameter set.
4. Formalize the surjective collision count, matching cap, and equality saturation for eighteen points.
5. Formalize the active-vertex degree count `8k=3t_r` and derive the global palette equality.
6. Reindex the geometric apex sums over unordered parameter pairs and derive the exact finite-pair identities used in (1).
7. Construct the sextic, establish its evaluations and coefficient bounds, and apply the pinned polynomial root theorem.
8. Translate the resulting rainbow property back to the original five-point geometric conclusion and then derive the fan-apex bound with all containment conditions.

The nineteen-point saturation source and the quartic `W08ConicRows` source do not automatically prove items 4--7 for this eighteen-point route. They may supply reusable patterns, but their hypotheses and counting mechanisms differ.

## 9. Independent validation record

The combinatorial argument was independently rederived, including the active-vertex lower bound and the divisibility step. Exact integer checks give

\[
2\binom{18}{5}=17136=7\cdot18\binom{17}{2},
\qquad
\{k\in\mathbb Z:17\le k\le18,\ 3\mid8k\}=\{18\}.
\]

Symbolic checks of the direct unordered-pair expansion against (1), and of (2) against `A³` times the difference from `32KC`, both simplify exactly to zero. The resulting polynomial has degree six and leading coefficient one. These checks preserve the independently reviewed algebra and catch transcription errors; they are not Lean compilation or geometric realization evidence.

No Lean file is introduced or modified by this document. All existing frozen sources retain their prior validation status. In particular, neither a successful arithmetic helper nor a source-reviewed sextic establishes the unformalized geometric/counting bridges or the catalogue target.
