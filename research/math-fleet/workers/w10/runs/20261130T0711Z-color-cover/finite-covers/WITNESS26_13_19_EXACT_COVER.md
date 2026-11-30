# The fourth addition at {13,19} has exact cover minimum fifteen

## Exact result and the failed target

Begin with the frozen 22-vertex repository graph G and add four new
vertices, in order, with neighborhoods

    {16,17}, {10,11}, {6,8}, {13,19}.

The new labels are 22,23,24,25. For this specific 26-vertex base F,

    chi(F)=5,       tau(F,5)=15.

Its least independent-clone-and-apex extension raising the chromatic
number to six has order 26+15+1=42. Thus this fourth addition does not
improve the preceding 25-vertex base's extension cost of 42. In
particular, the target tau(F,5)≤14, which would give 41 vertices, is
false for this F even when all independent sets are allowed.

This is an exact negative result for the specified base choice. It
does not rule out a different fourth neighborhood, changing the earlier
neighborhoods, or a different base altogether.

## Input and actual unrestricted upper family

The source is [witness_22.json](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/witness_22.json),
blob `fd32c37c435b28f8ea52cbf240649e74e5f2f4bc`. Every old edge is
retained. The four added neighborhoods are independent; there are no
edges between added vertices. Hence F remains triangle-free. It has
78 edges. The stored five-coloring extends to the added vertices,
while the retained five-chromatic G proves the matching lower bound.

The initial formula that simply retained one clone for each undeleted
old vertex proposed fourteen sets and failed: its actual extension
has a proper five-coloring. The subsequent search allowed every
maximal independent set of F. It found a fifteen-member cover whose
members are listed literally in the final certificate. They are not
assumed to correspond to retained old vertex indices.

The resulting extension H has 42 vertices and 230 edges. The verifier
checks each family member's independence and reconstructs every edge
of H. A complete five-coloring search rejects H in 1,047,457 nodes,
with no cutoff. A proper six-coloring is explicit: keep the base
five-coloring, give every clone the new sixth color, and give the apex
color 0. Thus chi(H)=6 and tau(F,5)≤15.

The upper-cover conclusion follows from the exact cover correspondence:
if some proper base coloring and apex color were uncovered, assigning
each clone a missing non-apex color would produce a proper
five-coloring of H, contradicting the complete rejection.

## Exact lower certificate

The portable verifier independently enumerates all 20,840 independent
subsets of F. Exactly 137 are maximal. Fifteen explicit proper
five-coloring/apex-color requirements have nonempty, pairwise-disjoint
eligible families among those maximal independent sets.

Every independent set extends to a maximal one, and extension
preserves every color that it meets. Consequently no arbitrary
independent set can satisfy two of the fifteen listed requirements.
Any valid cover must satisfy them all and therefore has at least
fifteen members. This proves tau(F,5)≥15 and, with the upper family,
the exact equality.

The lower argument uses only actual colorings, exact eligible-set
calculations, and a counting argument. It does not rely on the
numerical optimizer's objective value or on a complete enumeration
of all five-colorings.

## Files and scope

- `witness26_13_19_optimum_certificate.json`: full graph constructor,
  all 137 maximal independent sets, fifteen proper requirements, and
  the literal unrestricted upper family.
- `verify_augmented_cover_optimum.py`: standard-library-only checker,
  unchanged from the earlier frozen F24 and F25 certificates.
- `witness26_13_19_optimum_verified.json`: passed report, including
  the independent-set and complete coloring-search counts.

The discovery requirements and oracle journal are preserved under
the `witness26_13_19_unrestricted` prefix. The short final verifier
does not import the discovery solver. The finite instance is an
ordinary exact computation and has not been submitted as a Lean proof.
No global six-chromatic order minimum or conclusion about R2.H2 is
asserted.
