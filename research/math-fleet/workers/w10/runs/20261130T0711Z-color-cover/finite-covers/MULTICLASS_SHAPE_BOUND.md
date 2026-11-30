# A finite shape bound for several deletion colors

**Status:** complete ordinary mathematical derivation. This is not an additional Lean acceptance claim. It extends the interpretation of the single-independent-set shape bound and does not construct a small cover or settle an asymptotic ratio.

Let h_j denote the literal minimum order of a finite triangle-free graph of chromatic number exactly j. The checked finite existence and extraction results justify these minima and the minimum comparisons used below.

## Actual cover and a colorable removed set

Fix integers q>p≥1. Let F be a finite triangle-free base, and let I be an actual independent color cover at palette q, indexed by a finite type of size r. Let E be its clone-and-apex extension. The checked cover criterion says that E is not q-colorable; the independent neighborhoods make E triangle-free.

Suppose S is a set of original vertices whose induced graph admits a proper p-coloring. Suppose also that, for some natural b,

\[
|V(F)|=|S|+r+b.
\]

Remove S together with the apex from E. The removed induced graph is p-colorable: use the supplied p-coloring on S, and give the apex any one of those colors. This is valid because the apex has no original neighbors and p≥1.

The residual graph has precisely 2r+b vertices: it contains all r clones and all original vertices outside S, whose number is r+b. If it admitted a proper (q−p)-coloring, use disjoint palettes for that coloring and the removed p-coloring. Every cross edge then has differently colored endpoints, producing a proper q-coloring of E. This is impossible.

Thus the residual triangle-free graph is not (q−p)-colorable. Since q−p≥1, the checked exact-chromatic extraction principle gives a triangle-free graph of chromatic number q−p+1 on at most its order. Therefore

\[
\boxed{h_{q-p+1}\le 2r+b.}
\]

The success premise is the actual cover condition. No unproved graph-construction criterion is substituted for it.

## An explicit preceding-level input

Suppose there is also an explicit triangle-free exact-q input graph on n vertices, with

\[
n=|S|+r,\qquad |V(F)|=n+b.
\]

That input witnesses h_q≤n. Combine twice this inequality with the residual minimum bound, then add b+2:

\[
\boxed{
2h_q+h_{q-p+1}+b+2
\le 2n+2r+2b+2
=2|V(E)|.
}
\]

For p=1, the preceding minimum is h_q itself, giving the candidate formal bound 3h_q+b+2≤2|V(E)|. For p=2 it becomes h_{q−1}. This identifies exactly how the numerical restriction changes when the deleted union needs two colors instead of one.

## Applying the premise to several independent classes

If S is the union of p independent sets, then it is p-colorable: assign each vertex the first class containing it. The classes need not be disjoint for this argument. Conversely, an actual p-coloring partitions S into at most p independent color classes.

In the audited two-pair augmentation, the deleted union {16,17,10,11} is bipartite; its internal edges are 11–16 and 11–17. In the audited three-pair augmentation, the deleted union {16,17,10,11,6,8} is also bipartite, with parts {16,17,10} and {11,6,8}. Thus p=2 is available for both, although the latter construction originally used three separate added neighborhoods.

This last fact does not say that the three actual gadget vertices can be replaced by two while preserving noncolorability. Changing the partition changes the new-original-to-clone edges, so the resulting graph must be checked independently. A coloring of the deleted union is sufficient for the lower-bound argument, not for such a construction-preservation assertion.

The inequalities constrain only the stated finite shape. They do not give a global lower bound for arbitrary higher-chromatic graphs, and they do not infer a uniform consecutive-minimum ratio from numerical growth estimates.
