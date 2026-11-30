# A 19-point branch argument for the common rectangular-conic case

## Status and provenance

This is a standalone mathematical research derivation, **not a Lean proof, kernel-checked theorem, or catalogue result**. It preserves the same-fork recovery discussion and the independently checked algebra and counting argument. No new axiom or declaration is supplied by this document.

The proposed conclusion is:

> If 37 planar points are in the original general position and lie on one nondegenerate rectangular hyperbola, then some five of them have pairwise distinct triangle circumradii.

The argument does not require `d4 = 0`, a bound on the number of dense radius classes, or a one-dense hypothesis. It also does not establish that every hypothetical no-rainbow configuration lies on one conic. Obtaining a common conic is a separate geometric reduction.

The 19-point counting/row-sum route was proposed during the `tharunekam/open-math-agents` recovery work and independently checked against the previously derived rectangular-hyperbola radius identity. The positive-product circle identity, quartic coefficients, exact binomial counts, and equality sizes were also checked by symbolic arithmetic. These checks are evidence for the derivation, not a replacement for formalization.

The relevant existing project source is the pinned H3 proof

`proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean`

at commit `9022c04362ddea54f83818720ab39cf3251986c7`, Git blob `038270f2f0f784441c5e29905911ccc56f85c6d0`. Its `on_hyp`, `cf`, `nondeg`, and `label` statements supply the original conic data. Its original geometric and center-count arguments are credited to `@bnb9001`, with the source's cited reused counting and geometry credits preserved in the recovery support modules. [Exact original H3 source](https://github.com/tharunekam/open-math-agents/blob/9022c04362ddea54f83818720ab39cf3251986c7/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H2.R1.H2.R1.H3.lean).

## 1. What the original conic facts do and do not supply

The original `on_hyp` puts the fan apex and the four fan vertices on a common quadratic equation. The coefficient vector `cf` has opposite coefficients for the two square terms, so its quadratic part has trace zero. The original `nondeg` and `label` certify that this quadratic part is nonzero.

That fact alone is not an irreducibility theorem. A complete geometric bridge must still exclude the two-line case and justify a Euclidean normalization.

Write the common quadratic equation as

\[
A(x^2-y^2)+Bxy+Dx+Ey+F=0,
\qquad (A,B)\ne(0,0).
\]

Its symmetric quadratic matrix is

\[
M=\begin{pmatrix}A&B/2\\B/2&-A\end{pmatrix},
\qquad \det M=-A^2-B^2/4<0.
\]

Thus it has a unique center, obtained by translating away the linear terms. Its two eigenvalues are nonzero and opposite. An orthogonal coordinate change gives

\[
\lambda(s^2-t^2)+C=0,\qquad \lambda>0.
\]

If `C = 0`, the locus is the union of two perpendicular lines. The original no-three-collinear condition allows at most two points on each line, so this cannot contain 37 points. Hence `C ≠ 0`.

A further orthogonal 45-degree coordinate change then gives

\[
xy=\kappa,\qquad \kappa\ne0.
\]

Only a translation and orthogonal changes are used. An arbitrary affine or projective normalization would not preserve circumradii and would leave a serious gap.

The normalized points therefore have unique nonzero parameters

\[
P(t)=\left(t,\frac{\kappa}{t}\right).
\]

The two signs of `t` are the two branches. At least 19 of 37 parameters have the same sign; choose exactly 19 such points and call the resulting set `Y`. General position is inherited by `Y` and preserved by the isometry.

## 2. Exact circumradius and circle identities

For three distinct nonzero parameters `u,v,w`, the determinant of the two edge vectors is

\[
\det(P(v)-P(u),P(w)-P(u))
=\frac{\kappa(v-u)(w-u)(w-v)}{uvw},
\]

which is nonzero. Thus the three points have a unique circumcircle.

The squared chord length is

\[
|P(u)-P(v)|^2
=\frac{(u-v)^2(u^2v^2+\kappa^2)}{u^2v^2}.
\]

Substituting these expressions in the circumradius formula gives

\[
R(u,v,w)^2=
\frac{(u^2v^2+\kappa^2)(u^2w^2+\kappa^2)(v^2w^2+\kappa^2)}
{4\kappa^2u^2v^2w^2}.
\tag{1}
\]

It is also possible to avoid an imported area formula: direct subtraction of squared distances verifies the circumcenter

\[
O(u,v,w)=\frac12\left(
u+v+w+\frac{\kappa^2}{uvw},
\frac{\kappa}{u}+\frac{\kappa}{v}+\frac{\kappa}{w}
+\frac{uvw}{\kappa}
\right),
\]

and expanding `|P(u)-O|²` yields (1).

For four distinct parameters, subtraction factors as

\[
R(u,v,w)^2-R(u,v,z)^2=
\frac{(u^2v^2+\kappa^2)(w^2-z^2)
\bigl(u^2v^2w^2z^2-\kappa^4\bigr)}
{4\kappa^2u^2v^2w^2z^2}.
\tag{2}
\]

All denominator factors are nonzero, and `u²v²+κ² > 0`.

The positive-product case has a stronger conclusion than merely equal face radii. If

\[
uv wz=\kappa^2,
\]

then `z = κ²/(uvw)` and direct substitution in the displayed center gives

\[
|P(z)-O(u,v,w)|^2=|P(u)-O(u,v,w)|^2.
\]

Thus all four points lie on the same circle. Equivalently, restricting any circle equation to `xy=κ` and clearing `t²` gives a monic quartic with constant term `κ²`; its four parameter roots have product `κ²`.

The sign matters. Product `-κ²` leads to an orthocentric equal-radius alternative, not the same-circle conclusion. The same-branch selection is what excludes that alternative below.

## 3. Every four-subset of the chosen branch is rainbow

Suppose triangles with parameters `{u,v,w}` and `{u,v,z}` in `Y` have the same circumradius. Equation (2) implies

\[
w^2=z^2\quad\text{or}\quad (uv wz)^2=\kappa^4.
\]

Because `w,z` have the same sign and are distinct, their squares differ. The product of all four parameters is positive, so the second alternative implies `uv wz = κ²`. The four points are then concyclic, contradicting the original no-four-concyclic hypothesis.

Therefore two distinct triangles in `Y` sharing an edge always have different circumradii. Any two of the four triangular faces of a four-set share an edge, so every four-subset of `Y` is rainbow.

This step uses the actual circumradius function, justified by the original realization equivalence or by the direct noncollinearity argument. It is not a claim about an arbitrary coloring with unspecified geometric meaning.

## 4. Exact counting under the assumption of no rainbow five-set

Assume for contradiction that no five-subset of `Y` is rainbow.

Fix an apex `a ∈ Y`. On the other 18 vertices, color each edge `{b,c}` of the complete graph by the circumradius of `{a,b,c}`. Two link edges meeting at `b` correspond to triangles sharing the original edge `{a,b}`; by the previous step their colors differ. Thus this is a proper edge coloring of `K18`.

Every color class is a matching and has size `m ≤ 9`. Two distinct edges of one class are disjoint. Together with the apex they determine exactly a five-set and an unordered equal-radius pair of triangles whose intersection is the apex.

Conversely, every non-rainbow five-set contains two equal-radius triangles. They cannot share an edge, because all four-subsets are rainbow. Since two three-subsets of a five-set intersect, their intersection has exactly one point and their union is the five-set. This collision is counted at its unique apex.

Let

\[
J=\sum_{a\in Y}\sum_r\binom{m_{a,r}}2,
\]

where the inner sum is over the finite color palette at that apex. The collision-to-five-set map is surjective under the no-rainbow assumption, so

\[
\binom{19}{5}\le J.
\]

This lower bound does not presume that each five-set has a unique collision. Multiple collisions would only increase `J`.

For `0 ≤ m ≤ 9`,

\[
\binom m2\le4m,
\]

with equality exactly for `m = 0` or `m = 9`. Each apex has `C(18,2)=153` link edges. Therefore

\[
J\le19\cdot153\cdot4=11628=\binom{19}{5}.
\tag{3}
\]

There is no factor-of-two ambiguity: `C(m,2)` counts unordered pairs of link edges, and the corresponding two triangles are also unordered. Their unique shared apex prevents duplication between apex sums.

Both ends of (3) are equal. Every nonnegative class-level slack must therefore vanish. Each nonempty class has exactly nine edges and hence is a perfect matching on the 18 link vertices. At each apex there are exactly `153/9 = 17` nonempty colors.

## 5. The equality case forces identical row sums

Fix one apex with parameter `a`. Every one of the other 18 vertices is incident with exactly one edge of every perfect matching. Hence the 17 radii

\[
\{R(a,b,c):c\in Y\setminus\{a,b\}\}
\]

have the same multiset for every choice of `b`: the fixed apex's 17-color palette. In particular there is a real constant `C` such that

\[
\sum_{c\in Y\setminus\{a,b\}}R(a,b,c)^2=C
\]

for all 18 choices of `b`.

No equality between the palettes at different apexes is needed. One apex and its 18 row sums suffice.

## 6. The exact quartic contradiction

Put

\[
A=a^2>0,\qquad K=\kappa^2>0,
\]

and let `U` be the set of 18 squared parameters of the other vertices. Its members are distinct positive numbers because the original parameters are distinct and all have the same sign. Define

\[
S_1=\sum_{v\in U}v,
\qquad S_{-1}=\sum_{v\in U}\frac1v.
\]

Expanding (1), with `u=b²` and `v=c²`, gives

\[
4K R^2=Auv+K(A+u+v)
+K^2\left(\frac1A+\frac1u+\frac1v\right)
+\frac{K^3}{Auv}.
\tag{4}
\]

For any `u ∈ U`, sum (4) over the other 17 values. The exact result is

\[
\begin{aligned}
4KC={}&-Au^2+(AS_1+16K)u\\
&+K(17A+S_1)+\frac{17K^2}{A}+K^2S_{-1}\\
&+\frac{16K^2+K^3S_{-1}/A}{u}
-\frac{K^3}{Au^2}.
\end{aligned}
\tag{5}
\]

The coefficients 17 and 16 come from excluding the current row variable: the sum has 17 terms, while `Σ(v≠u) v = S1-u` and `Σ(v≠u) 1/v = Sminus1-1/u`.

Multiply (5) by `u²`. Every member of `U` is a root of

\[
\begin{aligned}
P(u)={}&-Au^4+(AS_1+16K)u^3\\
&+\left(K(17A+S_1)+\frac{17K^2}{A}
+K^2S_{-1}-4KC\right)u^2\\
&+\left(16K^2+\frac{K^3S_{-1}}A\right)u
-\frac{K^3}A.
\end{aligned}
\tag{6}
\]

Its leading coefficient is `-A ≠ 0`, so `P` has degree exactly four. It cannot have 18 distinct real roots. This contradiction proves that `Y`, and therefore `X`, contains a rainbow five-set.

The pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` already provides `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'` in `Mathlib/Algebra/Polynomial/Roots.lean`. It accepts a finite set of roots whose cardinality exceeds the polynomial's natural degree and concludes that the polynomial is zero. After proving the displayed polynomial has degree at most four and vanishes at the 18 distinct members of `U`, that theorem would force the coefficient `-A` to be zero, a contradiction. This identifies an existing formalization tool; no application of it has yet been compiled for this argument. [Pinned Mathlib source](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Polynomial/Roots.lean).

Symbolic verification confirmed (2), the positive-product fourth-point circle identity, (4)--(6), degree four, leading coefficient `-A`, and constant coefficient `-K³/A`. The exact counts in (3) and equality sizes `{0,9}` were also checked.

## 7. What remains to be formalized

The following steps remain explicit obligations; none is supplied by this document:

1. Obtain the common conic for all relevant points from the exact original fan/support hypotheses. A nonzero quadratic part is not itself a proof of a common irreducible hyperbola.
2. Prove the center translation and orthogonal normalization, excluding the two-line degeneration using no three collinear points.
3. Define or identify the exact circumradius function on valid triples and prove the displayed radius and same-circle identities against `Erdos827.OnCircleOfRadius`.
4. Select 19 same-sign parameters and prove squared-parameter injectivity on that selected branch.
5. Formalize the surjective collision count, the matching upper bound, and the equality argument forcing every nonempty class to have size nine.
6. Convert perfect matchings into identical radius palettes at a fixed apex and the constant squared-radius row sum.
7. Construct the quartic with the exact coefficients, prove the 18 evaluations vanish, and apply the polynomial root bound.
8. Convert the obtained color-rainbow five-set back to the original `HasDistinctCircumradii` predicate, retaining containment and cardinality.

This route addresses the common-conic case. It does not justify bypassing the unresolved reduction that puts an arbitrary no-rainbow configuration on such a conic, nor does it convert source-level reasoning into a catalogue proof. The existing aggregate scalar witnesses remain witnesses only for aggregate arithmetic constraints; they do not assert geometric realizations.
