# Excluding the zero-slack, forty-nine-full-radius palette

## Result and status

Under the actual GP37 no-rainbow counting setup, assume exactly 61 dense
apex-radius pairs, exact packing slack `F=0`, and exactly 49 distinct radii
that are full at at least one apex. These three scalar conditions are
incompatible with the original geometry.

The proof below does not assume that every apex has a full radius. It
derives that fact in this branch, then identifies a radius that is full
at every point of a thirteen-point support. A published theorem of Rom
Pinchasi excludes that support.

This is an ordinary mathematical argument with an explicit literature
dependency. It is not a Lean theorem, a catalogue acceptance, a proof
for `F>0`, or an exclusion of the cases with at most 48 distinct full
radii. No accepted Lean source or frozen research packet was changed.

## 1. The external theorem and its exact geometric application

The external input is:

**Rom Pinchasi, “Gallai–Sylvester theorem for pairwise intersecting unit
circles,” Discrete & Computational Geometry 28(4), 607–624 (2002),
DOI [10.1007/s00454-002-2892-3](https://doi.org/10.1007/s00454-002-2892-3).**

The [official Technion publication record](https://cris.technion.ac.il/en/publications/gallai-sylvester-theorem-for-pairwise-intersecting-unit-circles/)
states that a finite family of at least five pairwise intersecting unit
circles has an intersection incident to exactly two members. Its stated
hypotheses and bibliographic details were independently checked against
that primary abstract. The paper's proof is not reproduced or formalized
here.

### Lemma: no all-full support with at least five points

Let `Y` be a finite original planar point set in GP, with `n=|Y|≥5`.
Suppose an actual radius `r` has exactly `n−1` triangles through every
apex in `Y`, using only vertices of `Y`.

At an apex `a`, make the radius-`r` link on `Y\{a}`: the edge `uv` means
that the actual triangle `auv` has circumradius `r`. Its maximum degree
is two. Indeed, a fixed chord has at most two radius-`r` centers, and
GP permits at most one further point of `Y` on each of the corresponding
circles. The link has `n−1` edges on `n−1` vertices. Its total degree
therefore equals twice its vertex count, so every degree is two.

It follows that for every pair `a,b` in `Y`, there are two distinct
radius-`r` completions `c,d` in `Y\{a,b}`. The radius is positive: a
nondegenerate triangle with three distinct vertices cannot lie on a
zero-radius circle.

Now form the family of circles of radius `r` centered at the original
points of `Y`. The circumcenter of `abc` lies on the three circles
centered at `a,b,c`; similarly the circumcenter of `abd` lies on the
three circles centered at `a,b,d`. These two circumcenters are distinct.
If they were equal, the four distinct original points `a,b,c,d` would
lie on one circle, contrary to GP.

Two distinct equal-radius circles have at most two intersection points.
Thus these two circumcenters exhaust the intersections of the circles
centered at `a,b`. Every such intersection is incident to a third circle
of the family. This holds for every pair, so the family is pairwise
intersecting and has no intersection incident to exactly two members.
Scaling by `1/r` contradicts Pinchasi's theorem.

This lemma uses only original GP, the actual fixed radius and fullness
relative to `Y`. It does not need no-rainbow. The four-point orthocentric
example is outside the theorem's cardinality threshold and is retained.

## 2. Actual local counts in the zero-slack branch

Return to the 37-point set `X`. For each apex `a` and each realized
radius `r`, let `m_(a,r)` be the number of triangles of `X` through `a`
with that radius. Its positive values partition the 630 triangles
through `a`, and the fixed-chord cap gives `m_(a,r)≤36`.

A dense class has `m≥13`; a full class has `m=36`. Let `K_a` count the
dense classes at `a`. The retained packing notation is

\[
Q_a=\sum_{m\le12}m(12-m),\qquad
D_a=\sum_{m\ge13}(36-m)(m+24),\qquad
F_a=Q_a+D_a-36\ge0,
\]

with `F=Σ_a F_a`. These are the actual local radius multiplicities from
the same-fork packing chain, as recorded in
[W08ThirdShadow-notes.md](W08ThirdShadow-notes.md) and its cited packing
sources. No abstract replacement color is used.

Because `F=0`, every `F_a` is zero. A partial dense class alone has loss
at least 59, attained at `m=35`; it would give `F_a≥59−36>0`. Thus every
dense class is full, so `Σ_a K_a=61` counts full apex-radius pairs.

The remaining thin loss is exactly `Q_a=36`. A positive non-twelve
thin part contributes one of

\[
11,20,27,32,35,36.
\]

A sum of these values equals 36 only by using the single value 36.
That value occurs only at `m=6`. Hence at every apex the actual radius
classes consist of:

- `K_a` full classes of size 36;
- exactly one class of size 6;
- all remaining classes of size 12.

If there are `t_a` classes of size 12, then

\[
36K_a+12t_a+6=630,
\qquad t_a=52-3K_a.
\]

Therefore the exact number of realized radii at `a` is

\[
C_a=K_a+t_a+1=53-2K_a.\tag{1}
\]

## 3. The full-radius palette occurs at every apex

Let `P` be the set of actual radii that are full at at least one apex
of `X`, and assume `|P|=49`. This is a set of radius values, so a radius
full at several apices is counted only once in `P`.

Every radius in `P` occurs at every apex. If it is full at `b`, then
for any different `a`, the degree of `a` in the full link at `b` is
two. The resulting two radius-`r` triangles contain `a`, so its radius
class at `a` is nonempty. At `b` the assertion is immediate.

Consequently `C_a≥49`. Equation (1) implies `K_a≤2` for every `a`.
Let `n_i` count apices with `K_a=i`. Then

\[
n_0+n_1+n_2=37,\qquad n_1+2n_2=61,
\]

so

\[
n_2=24+n_0,\qquad n_1=13-2n_0.\tag{2}
\]

In particular `0≤n_0≤6`. No positivity assumption on `K_a` has been made.

Call a realized radius outside `P` an extra radius. At an apex with
`K_a=2`, equation (1) gives exactly 49 realized radii, all already in
`P`; there is no extra radius there. Thus every extra radius is
supported entirely on the point set

\[
W=\{a\in X:K_a\le1\},\qquad |W|=n_0+n_1=13-n_0.\tag{3}
\]

Here support means all original vertices lying in any triangle of that
radius. If a triangle of an extra radius contained a point outside `W`,
that radius would be realized at an apex with `K_a=2`, which has just
been excluded. This verifies the required actual support restriction.

## 4. Exclude zero-full-color vertices

Suppose `n_0>0`. Then `|W|≤12`. At any apex in the support of an extra
radius, its link uses only the other vertices of `W`. A simple graph
of maximum degree two on at most eleven vertices has at most eleven
edges. Therefore an extra class cannot have size 12.

It cannot have size 36 either: that would put the radius in `P`.
The exact local partition above therefore forces every extra class
to have size 6.

Choose an apex with `K_a=0`, which exists by the assumption. Its 53
realized radii include all 49 members of `P`, leaving four distinct
extra radii. All four would be classes of size 6, contradicting the
fact that this apex has exactly one size-six class.

Hence

\[
n_0=0,\qquad n_1=13,\qquad n_2=24.\tag{4}
\]

The missing positivity premise has now been proved. Write `Y=W` for
the thirteen apices with one full class.

## 5. Exactly two extra radii are supported on all thirteen points

At each point of `Y`, equation (1) gives 51 realized radii. Exactly
49 are in `P`, so there are exactly two distinct extra radii, each
with class size 6 or 12. At most one can have size 6. Thus at every
point of `Y`, at least one extra class has size 12.

Choose one such radius `r` at one apex. Its entire support is contained
in `Y`. A size-twelve class, with maximum link degree two, needs at
least twelve other vertices. Its support therefore has at least
thirteen points, and must be all of `Y`.

Every point of `Y` now realizes `r` and exactly one other extra radius.
The supports of these other extra radii form a partition of `Y`:
they cover it, and two different such supports cannot overlap because
an overlapping apex would realize three extra radii.

Each nonempty support in this partition has at least seven points.
At any one of its apices, the positive class has size at least six,
and a degree-two link on that support requires at least six other
vertices. Two disjoint supports of size at least seven cannot fit
inside `Y`. Hence there is exactly one other extra radius `s`, also
supported on all thirteen points.

At each point of `Y`, the two multiplicities for `r,s` are in `{6,12}`,
and they cannot both be 6.

## 6. One of the two radii must be full at every support point

For either color, size 12 is fullness relative to `Y`, since
`|Y\{a}|=12`. A size-twelve link has maximum degree two and is therefore
2-regular on all those twelve points.

Suppose the radius `r` has a size-six class at some point `v`.
Let `f_r` be the number of points whose radius-`r` class has size 12.
For every such point `u`, fullness of its link on `Y` gives exactly
two radius-`r` triangles containing the pair `u,v`.

These two triangles give degree two at the vertex `u` of the
radius-`r` link at `v`. That link has six edges and total degree 12.
Summing only over the `f_r` full points yields

\[
2f_r\le12,\qquad f_r\le6.
\]

Since all thirteen points are in the support and their multiplicities
are 6 or 12, at least seven points must have radius-`r` multiplicity 6.
The same conclusion holds for `s` if it has even one size-six point.

But the two sets of size-six points are disjoint: each apex has only
one size-six class in its complete local partition. Two disjoint
sets of size at least seven cannot fit inside thirteen points.
Therefore at least one of `r,s` has no size-six point at all. It is
full, with twelve triangles, at every apex of the actual set `Y`.

Section 1 excludes this all-full thirteen-point support by Pinchasi's
published theorem. This contradicts the branch assumptions.

## 7. What has and has not been established

The conclusion is exactly:

\[
\text{GP37 retained setup},\quad K=61,\quad F=0,\quad |P|=49
\quad\Longrightarrow\quad\bot.
\]

The proof does not require a new conic-cover inference, does not assume
that a radius full at only two apices is impossible, and does not
replace a color support with the whole 37-point configuration.
The literature theorem is applied only after one actual radius is
shown full at every point of the actual thirteen-point support.

The root and a separate reviewer independently checked the two-color
argument, the exclusion of `K_a=0`, the support partition, and the
degree-sum calculation. The desk reviewer independently checked the
external theorem's stated hypotheses against the official primary
abstract and verified the geometric circle-family construction.

The published theorem remains an external ordinary input. No Lean
acceptance is claimed for it or for this palette argument. Positive
slack, smaller full-radius palettes, and the full remaining catalogue
obligation are still separate tasks.
