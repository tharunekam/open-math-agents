# Four exact unrestricted-cover boundaries for a fourth added vertex

## The four finite answers

Begin with the verified 25-vertex base obtained from the frozen G22
by adding vertices at {16,17}, {10,11}, and {6,8}. Its exact cover
minimum is sixteen and its best clone/apex extension has order 42.

Add a fourth vertex, labeled 25, at one of the pairs below. In every
case the new base has 26 vertices, 78 edges, chromatic number five,
and the following exact unrestricted cover minimum:

| Fourth neighborhood | Exact tau at palette five | Minimum extension order | Edges in the certified upper extension |
|---|---:|---:|---:|
| {13,19} | 15 | 42 | 230 |
| {12,18} | 15 | 42 | 228 |
| {5,14} | 16 | 43 | 234 |
| {9,19} | 16 | 43 | 237 |

Thus none of these four choices reaches the 41-vertex target, which
would require at most fourteen cover members. This is a statement
about four explicit bases. Other fourth neighborhoods, other earlier
gadgets, and other starting graphs are not excluded.

Every minimization permits all independent sets, rather than only
the original neighborhoods or the initial deletion-class seed family.
The source graph remains the exact repository
[witness_22.json](https://github.com/tharunekam/open-math-agents/blob/d8effeb0081765561a56872267dbde2c8e870aee/research/math-fleet/workers/w02/runs/20261130T035641Z/remaining_core/next_step/witness_22.json),
blob `fd32c37c435b28f8ea52cbf240649e74e5f2f4bc`.

## A weighted integer lower-bound principle

Let a finite list of actual proper-coloring/apex-color requirements
have nonnegative integer weights w_i. Let W be their total weight.
Suppose every independent vertex set can satisfy requirements of
total weight at most D. Then any cover with m members satisfies

    W ≤ D*m.

Indeed, every requirement is met by at least one cover member. Sum
its weight over those members that meet it. This counts each weight
at least once, so the sum is at least W. Each member contributes at
most D, so the same sum is at most D*m.

For a finite graph it is enough to check the capacity on every
maximal independent set. Every independent set extends to a maximal
one, and such extension can only add met requirements. Therefore
the same capacity bound holds for all independent sets.

The certificates implement this principle using literal integers.
For each requirement they store the complete proper color row,
apex color, integer weight, and all eligible maximal-set indices.
The verifier recomputes those indices and checks the exact summed
weight at every maximal independent set. No floating-point
optimization result is part of the verification.

## The case {12,18}: total weight 427, capacity 29

The base has 20,376 independent subsets and 143 maximal independent
sets. The certificate has 61 weighted requirements. Their weights
sum to 427, and the total weight that any one maximal independent
set can satisfy is at most 29. Hence every independent cover has

    427 ≤ 29*m.

Since 29*14=406<427, at least fifteen members are necessary. The
actual fifteen-member upper family has a 42-vertex, 228-edge
extension. A complete five-coloring search rejects that graph in
1,026,292 nodes, with no cutoff; its explicit six-coloring is checked.
Thus the family is a true cover and tau is exactly fifteen.

## The case {5,14}: total weight 13080, capacity 841

The base has 22,768 independent subsets and 138 maximal independent
sets. The certificate has 67 weighted requirements, of total weight
13,080. Each maximal independent set satisfies weight at most 841.
Therefore

    13080 ≤ 841*m.

But 841*15=12615<13080, so at least sixteen members are necessary.
The literal sixteen-member upper family gives a 43-vertex,
234-edge extension whose five-colorability is completely rejected
in 1,060,980 nodes. The supplied six-coloring proves the matching
upper chromatic bound, and tau is exactly sixteen.

## The other two lower bounds

For {13,19}, fifteen requirements have pairwise-disjoint eligible
families among all 137 maximal independent sets. For {9,19},
sixteen requirements have that property among all 138 maximal
independent sets. These are the unit-capacity special case of the
same counting argument. Their literal upper families have fifteen
and sixteen members respectively and pass complete coloring checks.

The {13,19} case is also described separately in
`WITNESS26_13_19_EXACT_COVER.md`. The {9,19} verifier enumerates
21,560 independent subsets and rejects five colors for its upper
extension in 1,245,525 search nodes.

## Why the upper checks prove the full cover condition

Every displayed family consists of independent sets. If a proper
base coloring and an apex color were not covered, each clone could
take a missing color different from the apex color. This would
produce a proper five-coloring of the associated extension graph.
The complete rejection rules out every such failed requirement.

The base is explicitly five-colorable. Giving all clones a fresh
sixth color and the apex color 0 gives a proper six-coloring,
checked on every edge. The extension therefore has exact chromatic
number six, so its family is an actual independent cover.

## Portable verification

The final certificate and report for each pair have the names
`witness26_PAIR_optimum_certificate.json` and
`witness26_PAIR_optimum_verified.json`, where PAIR is `13_19`,
`12_18`, `5_14`, or `9_19`.

The two weighted cases use the separate standard-library verifier
`verify_weighted_cover_optimum.py`. The unit-capacity cases use
the unchanged `verify_augmented_cover_optimum.py`. Each checker
enumerates all independent sets, recomputes the complete eligible
supports, verifies the exact integer lower bound, rebuilds the
upper graph, and performs the complete five-coloring search.

These are ordinary exact finite graph proofs. The surrounding
general cover theory has Lean verification, but these particular
finite certificates have not been submitted as Lean proofs. No
global six-chromatic order minimum or solution of R2.H2 is inferred.
