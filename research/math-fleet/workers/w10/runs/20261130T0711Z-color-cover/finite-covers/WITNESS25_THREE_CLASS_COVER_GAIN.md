# Three independent deletion classes give exact cover minimum sixteen

## Exact finite result

From the frozen 22-vertex graph G, add three independent new originals
with neighborhoods

    S1={16,17},       S2={10,11},       S3={6,8}.

Their new labels are 22,23,24 respectively. The resulting base F has
25 vertices, 76 edges, chromatic number five, and

    tau(F,5)=16.

Therefore the minimum independent-clone-and-apex extension order over
this particular base is 25+16+1=42. The certificate contains an actual
42-vertex, 225-edge, triangle-free, six-chromatic extension attaining it.

This continues the verified fixed-base cost sequence:

| Added neighborhoods | Base order | Exact cover minimum | Extension order |
|---|---:|---:|---:|
| None | 22 | 22 | 45 |
| S1 | 23 | 20 | 44 |
| S1,S2 | 24 | 18 | 43 |
| S1,S2,S3 | 25 | 16 | 42 |

Every exact cover minimum permits arbitrary independent subsets of the
base. No global minimum order for six-chromatic triangle-free graphs
is inferred from these four fixed-base statements.

## Literal construction

The old graph is the repository's [witness_22.json](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/witness_22.json),
blob `fd32c37c435b28f8ea52cbf240649e74e5f2f4bc`. All old edges remain.
Each S_i is independent, and the three added originals are mutually
nonadjacent, so the base remains triangle-free. Its five-coloring is
the stored coloring of G with color 0 assigned to each added vertex.
The retained five-chromatic G supplies the reverse chromatic bound.

Keep a clone for each old vertex outside S1 union S2 union S3. There
are sixteen such indices. For each index v choose the independent set

    I_v = N_G(v) union {21+i : N_G(v) avoids S_i, for i=1,2,3}.

This notation gives new labels 22,23,24. Each added original belongs
to I_v only when it has no neighbor in the old part N_G(v). The old
part is independent by triangle-freeness, and the added originals have
no edges between them. Hence every I_v is independent.

Adjoin those sixteen clones and one apex adjacent exactly to the
clones. The certificate lists every set and every edge of the resulting
42-vertex graph H.

## Matching upper and lower bounds

For the upper bound, a complete five-coloring search rejects H in
1,027,012 nodes. The portable verifier repeats the search without a
node or time cutoff and without importing the discovery oracle.
It recomputes forbidden colors directly from the adjacency sets and
identifies only interchangeable unused color names. Every used
available color is tried.

If the displayed family failed a five-coloring/apex-color requirement,
each clone could be assigned a missing non-apex color, producing a
proper five-coloring of H. The complete rejection therefore proves
the universal cover property. A proper six-coloring is explicit:
use the five-coloring of F, give every clone the fresh sixth color,
and give the apex color 0. Thus chi(H)=6 and tau(F,5)≤16.

For the lower bound, the verifier enumerates all 14,120 independent
subsets of F and exactly 108 maximal independent sets. Sixteen proper
five-coloring/apex-color requirements in the certificate have nonempty,
pairwise-disjoint sets of eligible maximal independent sets. Any
independent set extends to a maximal one and retains every color it
already meets. Therefore one independent set can satisfy at most one
of these sixteen requirements. Every cover needs at least sixteen
members, proving tau(F,5)≥16 and hence equality.

The lower certificate consists entirely of literal finite colorings
and exact set checks. Its validity does not rely on the numerical
optimizer used to discover the requirements.

## The stronger seed families that failed

Before using S3={6,8}, the search tested every independent third class
of size four or three among the eighteen remaining old clone indices,
while keeping S1 and S2 fixed and using the same literal neighborhood
rule. There were 443 quadruples and 298 triples. Every one of their
proposed 40- or 41-vertex extension graphs has an explicit proper
five-coloring.

`verify_third_class_failures.py` verifies all 741 actual colorings and
checks that the list includes every class in that stated finite search
space. This excludes those particular candidate families. It does not
exclude different independent covers over the resulting bases, or
changing the earlier added neighborhoods.

## Reproduction and scope

`witness25_cover_optimum_certificate.json` contains the exact base
constructor, all base and extension edges, all 108 maximal independent
sets, sixteen lower-bound requirements, and the upper family. The
standard-library verifier `verify_augmented_cover_optimum.py` reads
that certificate and the exact frozen input, then writes
`witness25_cover_optimum_verified.json`. The failed larger-class seeds
and their separate verification report are retained as additional
finite evidence.

This is an exact ordinary finite graph result. The general cover theory
is kernel-checked, but this particular graph certificate has not been
submitted as a Lean proof. No claim of graph-order novelty, a global
six-chromatic minimum, catalog acceptance, or a solution of R2.H2 is
made.
