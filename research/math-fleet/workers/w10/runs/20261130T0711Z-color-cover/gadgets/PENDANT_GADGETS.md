# A complete small-gadget test: pendant attachments to C5

## Result

Let C be the five-cycle, with colors drawn from {0,1,2}, and let tau denote
the independent color-cover minimum defined in the current Lean source.

If F is obtained from C by adjoining exactly one new vertex z, retaining
all old edges and remaining triangle-free, then:

| Neighbors of z in C | tau(F,3) | Order(F) + tau(F,3) |
|---|---:|---:|
| Empty | 5 | 11 |
| One vertex | 4 | 10 |
| Two vertices | 5 | 11 |

These are all possibilities. Consequently this complete one-vertex
gadget family cannot strictly improve the extension cost over
|C|+tau(C,3)=10.

There is also an explicit two-leaf gadget on seven vertices with cover
minimum three. It changes the cover minimum by two, but its total
base-plus-cover cost is again ten. These are exact finite statements,
not an assertion about the eventual construction needed for R2.H2.

## Definitions and an elementary extension fact

An independent family I_1,...,I_r covers a graph G at palette size three
when, for every proper three-coloring c and every apex color a, some I_j
contains both colors different from a.

Its associated extension retains G, adds one independent clone for each
I_j, and adds an apex adjacent to all clones. This extension is not
three-colorable exactly when the family covers: once c and the apex
color a are fixed, clone j can be colored if and only if some color is
missing from c(I_j) together with a.

The full Mycielski graph M(C) is four-chromatic without any appeal to its
minimum order among other graphs. For a hypothetical three-coloring,
let a be the apex color. Every clone avoids a. Recolor each original
vertex initially colored a with the color of its corresponding clone.
This is a proper two-coloring of C: a changed vertex has a clone adjacent
to each unchanged original neighbor, and adjacent original vertices
could not both have had color a. The resulting contradiction proves the
lower chromatic bound. Four colors suffice by giving all clones a new
color and the apex any old color.

Thus exhibiting an isomorphism from one of our extensions to M(C)
certifies its color-cover property.

## The original cycle has tau(C,3)=5

Number the cycle vertices 0,1,2,3,4 modulo five. Its five maximal
independent sets are the pairs D_i={i,i+2}.

Fix i. Color vertex i with 2, and the successive vertices
i+1,i+2,i+3,i+4 with 0,1,0,1. Choose apex color 0. A covering independent
set must contain color 2, so it contains i. Among the vertices of color 1,
only i+2 is nonadjacent to i. Therefore the set must be precisely D_i.

The five choices of i force five distinct independent sets. Conversely,
the five full neighborhoods give the Mycielski cover. Hence tau(C,3)=5.

## One pendant vertex has tau=4

Attach vertex 5 only to vertex 0. The complete list of maximal
independent sets is

- M0={0,2};
- M1={0,3};
- M2={1,3,5};
- M3={1,4,5};
- M4={2,4,5}.

Here is a lower certificate. Tuples list colors in order 0,...,5.

| Proper coloring | Apex color | Unique eligible maximal independent set |
|---|---:|---|
| (0,1,0,1,2,1) | 1 | M4 |
| (0,1,0,1,2,2) | 2 | M1 |
| (0,1,0,2,1,1) | 0 | M2 |
| (0,1,2,0,1,1) | 1 | M0 |

Every row is a proper coloring. Checking the five displayed maximal
independent sets gives exactly the indicated eligible set. An arbitrary
independent set can be enlarged to a maximal one. If one original set
could satisfy two rows, a maximal superset would satisfy both, contrary
to the distinct unique choices. Thus every cover has at least four
members.

The four sets M0,M1,M2,M4 form a cover. An explicit proof is supplied
by the extension isomorphism below.

Label M(C) in the usual way: original vertices v0,...,v4, clones
u0,...,u4, and old apex w. Map the six base vertices as

| Base vertex | Vertex of M(C) |
|---|---|
| 0 | w |
| 1 | u2 |
| 2 | v3 |
| 3 | v2 |
| 4 | u3 |
| 5 | u0 |

Map the four new clones, in order M0,M1,M2,M4, to u4,u1,v1,v4.
Map the new apex to v0. Every edge and nonedge agrees, and all eleven
vertices occur exactly once. The extension is therefore M(C), proving
the cover upper bound and tau=4.

## Two leaves at adjacent hosts have tau=3

Start with the cycle a-b-c-d-e-a. Add x adjacent only to c and y adjacent
only to d. The following independent sets form a cover:

A={a,c,y}, B={a,d,x}, C'={b,e,x,y}.

Map a,b,c,d,e,x,y to v0,u1,v2,v3,u4,u3,u2 respectively in M(C).
Map the three new clones A,B,C' to v1,v4,w, and the new apex to u0.
This is again an exact graph isomorphism. Hence tau is at most three.

For the matching lower bound, fix any cycle vertex v. Give v a unique
color 2, and two-color the remaining four-vertex path with colors 0,1.
Both leaves can be colored with 0 or 1, avoiding their respective hosts.
Thus v remains the unique vertex of color 2.

For either old color chosen as the apex color, a valid cover must use a
set containing v. Since this argument applies to each of the five cycle
vertices, the cover sets, restricted to the cycle, cover its vertices.
If there were at most two sets, assign each cycle vertex to one containing
set. Independence would give a two-coloring of an odd cycle. This is
impossible, so tau is at least three.

The exact costs are therefore

| Base | Order | tau at palette 3 | Base order plus tau |
|---|---:|---:|---:|
| C5 | 5 | 5 | 10 |
| C5 with one leaf | 6 | 4 | 10 |
| C5 with two leaves at adjacent hosts | 7 | 3 | 10 |

## Completion of the one-vertex classification

Triangle-freeness forces the new vertex's neighborhood in C to be
independent. Since every independent set of C has size at most two,
the three cases in the result table exhaust all one-vertex additions.

With no neighbors, color the isolated vertex with the chosen apex color.
Any cover of the enlarged graph restricts to a cover of C, because the
isolated vertex contributes no required color. A cover of C also works
in the enlarged graph, so tau remains five.

Every independent pair in C is exactly the open neighborhood of another
cycle vertex. A new vertex adjacent to that pair is a false twin of this
existing vertex. The surjective-comap invariance theorem therefore keeps
tau equal to five. Its elementary image/preimage proof also gives the
same conclusion directly.

With one neighbor, all choices are isomorphic to the pendant case just
proved, so tau is four.

## What this tests and what it does not

This proves a complete obstruction for the simplest base and a precise
family of modifications. It also exhibits a real mechanism for decreasing
the cover minimum: pendant attachments can replace required cover sets.
In these examples every unit saved in cover size is paid back in extra
base order.

The general assertion that every pendant attachment satisfies
tau(G) <= tau(G+leaf)+1 remains unproved here. A focused check of 121
independent C5 blowups of base order at most nine found tau=4 after
one pendant addition in every case; this finite search is not a
substitute for the general statement.

The repository already contains a stronger successful gadget at the
next palette: adding one vertex adjacent to clone vertices 5 and 7 of
the eleven-vertex Grötzsch base reduces tau from eleven to nine. Its
total extension order is twenty-two. That is existing repository work,
not a new result of this note. The present complete C5 classification
explains why the analogous one-vertex attempt cannot achieve a net
saving at palette three.

Related repository source:
[COLOR_COVER.md](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/COLOR_COVER.md),
blob 40d0dc94456d688dfce1dee5e89c11d1c29eaa78.

The reconstruction through independent neighborhoods is also the
maximum-degree extension method described in Section 2.2 of
[Goedgebeur, On minimal triangle-free 6-chromatic graphs](https://arxiv.org/pdf/1707.07581).
That source supplies construction context; none of its externally
computed minimum-order bounds is needed for the proofs above.

## Reproduction and verification status

The self-contained exact checker is `verify_pendant_gadgets.py`, using
the local exhaustive coloring and independent-set routines in
`pendant_blowup_probe.py`. It verifies all literal forcing rows, both
eleven-vertex extension isomorphisms, all color-cover requirements, and
the minima 5,4,3. Its result is `pendant_gadgets_verified.json`.

There are respectively 5,10,20 proper three-colorings up to color-name
permutation and 5,5,6 maximal independent sets for the three displayed
bases. All colorings use all three colors because each graph contains C5,
so checking one representative per color permutation and all apex colors
covers every requirement.

The four-row pendant certificate and its complete cover were also checked
by a separate reviewer. This is ordinary finite mathematics and
computation; no Lean kernel verification of these specific small graphs
is claimed.

