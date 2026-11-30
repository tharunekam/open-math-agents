# An exact three-color partial-clone criterion

**Status:** complete ordinary mathematical proof, independently reviewed. This document is not a Lean verification artifact. It concerns the specified construction; it makes no claim about the unrestricted existential order bound or the remaining asymptotic problem.

## Definitions and exact statement

Let G be a triangle-free graph of chromatic number exactly 3. Let S be any independent set. There is no cardinality restriction on S. Write

\[
R=V(G)\setminus S,\qquad
T=V(G)\setminus\bigl(S\cup N_G(S)\bigr),
\]

where N_G(S) is the union of the open neighborhoods of the vertices in S. Assume T is independent. Equivalently, the induced graph on T admits a one-coloring; this includes empty T.

Construct F from G by adjoining a new vertex z with neighborhood exactly S. For each v in R, form

\[
I_v=N_G(v)\cup
\begin{cases}
\{z\},&v\in T,\\
\varnothing,&v\notin T.
\end{cases}
\]

Construct E from F by adding a clone v* for each v in R, joining v* to every member of I_v, and adding an apex w joined to all clones. There are no other new edges.

Then E is triangle-free, and the following are equivalent:

1. E is three-colorable.
2. G−S has a proper two-coloring that is monochromatic on T.
3. The unique one-coloring of T extends to a proper two-coloring of G−S, with the palette named so that the prescribed color is the first one.

Moreover, E always has chromatic number either 3 or 4. It has chromatic number 3 exactly when these equivalent conditions hold, and chromatic number 4 exactly when they fail. If G is finite on n vertices and |S|=s, then E has exactly 2n+2−s vertices.

## Triangle-freeness and the upper chromatic bound

F is triangle-free because G is triangle-free and S is independent. Each old neighborhood N_G(v) is independent. If v belongs to T, then N_G(v) is disjoint from S; consequently adjoining z to N_G(v) introduces no edge inside I_v. Thus every I_v is independent. The clones are pairwise nonadjacent, and w has only clones as neighbors. These observations exclude every possible new triangle in E.

Choose any proper three-coloring of G. Give each retained clone v* the same color as its original vertex v. Give both z and the apex w a fresh fourth color. Each clone differs from its old original neighbors because the original coloring is proper. Every edge incident to z or w joins the fresh color to one of the three old colors, and z and w are nonadjacent. Thus this is a proper four-coloring of E, for arbitrary S. Since E contains G, its chromatic number is at least 3.

## From a three-coloring of E to a monochromatic-T extension

Suppose c properly three-colors E. Let a=c(w) and d=c(z).

First a and d must be different. If a=d, every vertex of S avoids a because it is adjacent to z. Every original vertex colored a therefore lies in R and has a clone. Recolor each such original vertex v with c(v*), leaving all other originals unchanged. The recolored vertices formed one independent color class; each replacement color differs from the old color of every neighbor of v because v* is adjacent to those original neighbors. The new coloring is therefore proper. Every replacement color also differs from a because every clone is adjacent to w. This produces a two-coloring of G, contrary to its chromatic number 3.

Let b be the third color, distinct from a and d. Every clone t* with t in T is adjacent to both z and w, so c(t*)=b. Therefore every original vertex adjacent to a vertex of T avoids b: it is also adjacent to the corresponding b-colored clone.

## The only problematic T vertices are isolated

We claim that any t in T with c(t)=d is globally isolated in G.

Suppose x is a neighbor of such a t. Because t has color d and t* has color b, the original vertex x must have color a. The definition of T excludes x from S, and independence of T excludes x from T. Hence x lies in N_G(S). Choose s in S adjacent to x. The vertex s avoids d because it is adjacent to z, and it avoids a because it is adjacent to x; consequently c(s)=b.

The clone x* exists because x is outside S. It is adjacent to the original vertices t and s and to the apex w, which have the three distinct colors d, b, and a. No color is available for x*, a contradiction. This proves the isolation claim.

## Producing the forbidden extension

Restrict attention to G−S. Recolor every original vertex v with c(v)=a by the color c(v*) of its clone, and leave every other original vertex unchanged. The same single-color-class recoloring argument proves that the result is a proper coloring using only b and d.

On T, an originally a-colored vertex now has color b, since its clone has color b. An originally b-colored vertex keeps b. An originally d-colored vertex keeps d at this stage, but the preceding claim shows that it is globally isolated. Recolor every such isolated vertex to b. This preserves properness and makes every vertex of T have color b.

Rename b as the first color and d as the second. The resulting proper two-coloring of G−S extends the unique one-coloring of T. This proves implication 1 to 2 and, after renaming, implication 1 to 3.

## The explicit converse coloring

Suppose G−S has a proper coloring f with colors 1 and 2, and every vertex of T has color 1. Such a naming is available for any two-coloring monochromatic on T, including when T is empty.

Color the entire construction as follows:

| Vertices | Color |
| --- | --- |
| Every original vertex in S | 0 |
| Every original vertex v outside S | f(v) |
| The new original vertex z | 2 |
| Every clone v* | f(v) |
| The apex w | 0 |

Edges between originals outside S are proper by f. Edges from S to its complement join color 0 to colors 1 or 2, and there are no edges inside S. Every z–S edge joins colors 2 and 0. A clone v* differs from each old neighbor outside S because f is proper, and from each old neighbor in S because its own color is 1 or 2. If a clone is adjacent to z, its index belongs to T, so it has color 1 and differs from z's color 2. Finally every apex–clone edge joins 0 to 1 or 2. These are all edge types. Thus the displayed coloring is a proper three-coloring of E.

This proves implication 2 to 1. Conditions 2 and 3 differ only by naming the two colors. The equivalence and the exact chromatic classification follow.

## The converse works for larger palettes too

There is a valid one-directional statement for every palette q≥2. Suppose G−S has a proper (q−1)-coloring f and some color d in that palette is absent from T. Choose a new color a. Color S and the apex a; color the other originals and their clones by f; color z by d. The same edge-by-edge check gives a proper q-coloring of E.

Equivalently, any extension of a (q−2)-coloring of T to a (q−1)-coloring of G−S supplies a q-coloring of the constructed graph, after a palette renaming. The general upper bound also persists: copying an original q-coloring onto the retained clones and giving both z and the apex a fresh color properly (q+1)-colors E.

The reverse implication proved above is specific to q=3 and independent T. No reverse implication for larger palettes is claimed.

## Scope and boundaries

The argument treats empty T correctly: the resulting two-coloring is still an extension of its unique empty one-coloring. No restriction on |S| is used. Independence of S is used for triangle-freeness and the converse coloring. The forward recoloring argument uses the non-two-colorability of G and independence of T. Triangle-freeness is required for the intended triangle-free construction, but not for the coloring equivalence itself.

The independence of T repairs the specific failure seen in the C9 example. In that example T contains an edge, so the new hypothesis fails. For the entire odd-cycle/two-vertex family, the only cases with independent T have arc lengths (2,3) or (3,4), and their one-colorings do extend; accordingly these cases yield three-colorable outputs. The general proof above handles all inputs satisfying its hypotheses, not just cycles.

No corresponding claim for larger chromatic palettes is made here. The three-color argument relies on the uniqueness of the third color b.

