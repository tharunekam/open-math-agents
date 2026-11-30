# A finite budget obstruction for complementary clones and added originals

**Status:** ordinary mathematical proof with a separate candidate Lean appendix. Acceptance of that appendix requires an actual kernel run. The general result concerns an actual cover with an independent original set whose complementary old-vertex count equals the clone count, together with any number b of added original vertices. The one-added-vertex partial-clone rule is a special case. The result does not prohibit pruning additional clones or changing the cardinal shape.

## Graph premises

Fix a palette q≥2. Let h_q be the literal minimum order of a finite triangle-free graph of chromatic number exactly q. The previously verified existence and minimum-attainment results make this a nonempty natural minimum.

Let G be a finite triangle-free graph of chromatic number exactly q, with n vertices. Choose an independent set S of size s. Add a new original vertex z adjacent exactly to S, obtaining a base F on n+1 vertices.

For each original vertex v outside S, retain exactly one clone and give it the neighborhood

\[
I_v=N_G(v)\cup\bigl(\{z\}\text{ if }v\notin S\cup N_G(S)\bigr).
\]

There are r=n−s clones. Add an apex adjacent to all clones to obtain E on n+r+2 vertices. Each I_v is independent because G is triangle-free, S is independent, and a vertex outside S∪N_G(S) has no neighbor in S.

The essential success premise is that this family is an actual independent cover at palette q. By the verified cover criterion, this is equivalent to E being non-q-colorable. No unverified sufficient condition for success is assumed.

## Clone-count lower bound

Apply the actual independent-set incidence inequality to the independent original set S in the base F:

\[
h_q+s\le |V(F)|+r=n+1+r.
\]

Since n=s+r, cancel s to obtain

\[
\boxed{h_q\le 2r+1.}
\]

This also has a direct graph interpretation. Remove S together with the apex from E. The removed set is independent. The remaining graph consists of r original vertices outside S, the vertex z, and r clones, hence has 2r+1 vertices. It cannot be (q−1)-colorable: one additional color for the removed independent set would otherwise q-color E. Extracting an exact q-chromatic triangle-free subgraph yields the same literal-minimum bound.

## Total-order lower bound

The actual input G witnesses h_q≤n. Combine twice this inequality with h_q≤2r+1:

\[
3h_q\le 2n+2r+1.
\]

Adding 3 gives the integral statement

\[
\boxed{3h_q+3\le 2(n+r+2)=2|V(E)|.}
\]

Thus every successful unpruned output has order at least the ceiling of (3h_q+3)/2. This is a finite obstruction for every palette q≥2. It does not depend on an asymptotic estimate for h_q.

In particular, this exact construction shape cannot supply outputs whose order divided by h_q approaches 1. The scope is the order of these outputs. It is not a lower bound of 3/2 for the true consecutive minimum ratio: other constructions, or substantially smaller subgraphs of these outputs, may perform better.

## A sharper count at the added original vertex

Let T=V(G)\(S∪N_G(S)). In F the vertex z has degree s. Exactly |T| clone neighborhoods contain z. Apply the original-vertex incidence inequality at z:

\[
h_q+s+|T|\le n+1+r.
\]

Cancel s using n=s+r:

\[
\boxed{h_q+|T|\le 2r+1.}
\]

The size of T therefore strengthens the necessary clone budget. It does not turn any of the failed recoloring premises into a sufficient cover condition.

## Candidate formal statements

The separate PartialCloneBudgetAppend.lean deliberately states a more general finite shape result. Let F be any finite triangle-free base with an actual independent cover indexed by a finite type of size r, and let S be any independent original set. For an arbitrary natural b, including zero, assume

\[
|V(F)|=|S|+r+b.
\]

The actual graph incidence inequality h_q+|S|≤|V(F)|+r gives

\[
\boxed{h_q\le 2r+b.}
\]

The second statement supplies an explicit finite triangle-free exact-q input H of order n, together with the cardinal equalities |V(F)|=n+b and n=|S|+r. Membership of n in the literal minimum set gives h_q≤n. Combining twice this inequality with the clone-count bound, and then adding b+2, gives

\[
3h_q+b+2
\le 2n+2r+2b+2
=2\bigl(|V(F)|+r+1\bigr).
\]

Thus the formal conclusion is

\[
\boxed{3h_q+b+2\le 2|V(\operatorname{extension}(F,I))|.}
\]

Taking b=1 recovers the one-added-vertex bound above. Taking b=0 is also valid. Allowing arbitrarily many added original vertices cannot remove this obstruction while the independent-set/complementary-clone cardinal shape is preserved: the additive b term only strengthens the displayed lower bound on output order.

These are graph-dependent claims, not detached arithmetic lemmas. They preserve the actual coloring quantifiers through the cover premise. The source requires no new Mathlib import and does not edit any frozen or previously accepted packet.
