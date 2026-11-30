# Two independent deletion classes give an exact 43-vertex extension

## Result

Start with the same frozen 22-vertex five-chromatic graph G. Add

- vertex 22 adjacent exactly to S1={16,17};
- vertex 23 adjacent exactly to S2={10,11}.

Call the resulting graph F. The exact unrestricted cover minimum is

    |F|=24,       chi(F)=5,       tau(F,5)=18.

The minimum independent-clone-and-apex extension order over this fixed
base is therefore 24+18+1=43. An explicit extension attaining that
order is triangle-free and exactly six-chromatic.

This completes a sequence of exact finite cover costs:

| Base modification | Base order | Exact cover minimum | Extension order |
|---|---:|---:|---:|
| Frozen G | 22 | 22 | 45 |
| Add a vertex at {16,17} | 23 | 20 | 44 |
| Also add a vertex at {10,11} | 24 | 18 | 43 |

Each minimization permits every independent vertex set as a possible
cover member. The equalities are not limited to the particular
neighborhood family used for the upper bounds.

## This uses two different independent classes

Both S1 and S2 are independent in G. Their union is not independent:
vertex 11 is adjacent to both 16 and 17. Thus this construction is not
a single independent deleted set relabeled as two sets.

This changes the structural hypothesis used in the earlier obstruction
for retaining all clones outside one independent deletion class. It
does not establish an asymptotic improvement or violate a numerical
bound outside that obstruction's scope. The present result is the
explicit finite gain from extension order 44 to 43.

## Literal construction and independence

The input is the existing repository [witness_22.json](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/witness_22.json),
Git blob `fd32c37c435b28f8ea52cbf240649e74e5f2f4bc`. All old edges are
retained. The two added vertices have no edge between them. This gives
a 24-vertex base with 74 edges. It is triangle-free because both added
neighborhoods are independent. The stored five-coloring extends by
giving each added vertex color 0; the retained G proves the matching
chromatic lower bound.

For each old vertex v outside S1 union S2, take

    I_v = N_G(v)
          union {22, if N_G(v) avoids S1}
          union {23, if N_G(v) avoids S2}.

There are eighteen indices. Every original neighborhood is independent.
An added vertex is included only when none of that neighborhood is
adjacent to it. The two added vertices are mutually nonadjacent.
Therefore every displayed I_v is independent in F. The exact sets
are stored in the certificate.

Adjoin eighteen clones with those neighborhoods and one apex adjacent
to every clone. The resulting graph H has 43 vertices and 226 edges.
Triangle-freeness follows from the independence just checked.

## Upper bound: the actual extension is six-chromatic

The complete five-coloring oracle rejects H in 589,025 search nodes.
The portable verifier independently repeats the complete search using
only Python's standard library, recomputing each forbidden color set
from the actual graph. It has no node cutoff or time cutoff. Fixing
the apex color and identifying unused color names are the only symmetry
normalizations; every used available color is tried at every step.

An uncovered base-coloring/apex-color requirement would assign each
clone a missing non-apex color and hence give a proper five-coloring
of H. The exhaustive rejection therefore proves that the eighteen
independent sets are a valid cover for every proper five-coloring of F.

For the other direction, retain the explicit five-coloring of F, give
every clone a fresh sixth color, and give the apex color 0. This
proper six-coloring is checked on every edge. Thus chi(H)=6 and
tau(F,5)≤18.

## Lower bound: every independent cover needs eighteen sets

The verifier exhausts all 8,962 independent subsets of F, obtaining
exactly 92 maximal independent sets. The certificate gives eighteen
explicit proper five-coloring/apex-color requirements. For every one,
the verifier computes the complete set of eligible maximal independent
sets. These eighteen eligible families are nonempty and pairwise
disjoint.

Every independent set extends to a maximal one, and enlargement
preserves the colors that it meets. Consequently an arbitrary
independent set can satisfy at most one of the eighteen requirements:
otherwise its maximal extension would belong to two of the disjoint
eligible families. A cover satisfying all eighteen requirements needs
at least eighteen members. Hence tau(F,5)≥18, proving equality.

This lower certificate is an integer argument from literal colorings.
It does not rely on the objective value returned by a numerical
optimizer, or on a complete enumeration of all five-colorings.

## Reproducibility and limits

`witness24_cover_optimum_certificate.json` contains the exact input
construction, base and extension edges, all 92 maximal independent
sets, all eighteen lower-bound requirements, and the upper family.
Run `verify_augmented_cover_optimum.py` on that certificate, passing
`witness24_cover_optimum_verified.json` as the report path. The checker
also reads the exact frozen `repository_witness_22.json` and verifies
its source identity.

The finite graph calculation is an ordinary exact proof by exhaustive
checks and the cover correspondence. The surrounding general cover
theory has Lean verification, but this particular graph certificate
has not been submitted as a Lean proof. No global minimum for
six-chromatic triangle-free graphs, novelty claim for the graph order,
catalog acceptance, or solution of R2.H2 is asserted.
