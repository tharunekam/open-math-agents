# Independent mathematical review of the remaining upper-ratio problem

Both notes pass ordinary mathematical source review at the following SHA-256 digests. Neither establishes R2.H2.

| Note | SHA-256 |
|---|---|
| RATIO_EXCEPTIONS.md | `8ac4d89a263156ba069b3d2538e022f95e608c8683183d3acc40005c7d73af3e` |
| MYCIELSKI_OBSTRUCTION.md | `7cf6caf26a45dc1d70284c8714451148f7a2e31e7cd2305d7dae9e689907d14d` |

## Exceptional indices

The product of successive ratios telescopes. Every nonexceptional ratio is at least 1, and every exceptional ratio exceeds 1 + 1/m. Combining the logarithmic count with a polynomial order bound proves zero natural density of each fixed exceptional set. For a real tolerance ε choose 1/m < ε so that violations including equality at ε are counted. This gives density convergence and liminf 1.

For the claimed polynomial envelope I checked the constants directly. With t = 4k, the choices N = t⁶, p = t⁻⁴ satisfy N³p³ = N and pN = 16k². The union-bound exponent for independent sets is at least N. The two failure probabilities have sum less than 2/3. Deleting one vertex per original triangle leaves more than N/2 vertices and independence number strictly less than N/(2k), forcing chromatic number greater than k. The induced-vertex filtration reaches exactly k. The dyadic counterexample is strictly increasing because its maximum term is nondecreasing and its additive linear term strictly increases. Its dyadic ratio tends to four, while the ratio at entry into each sufficiently late dyadic block tends to 3/2. These results leave open whether the actual graph sequence has only finitely many exceptional indices for every m.

## Mycielski construction

The recolouring with one omitted clone uses vertex criticality of a minimum-order witness. If a nonadjacent pair's combined neighbourhood were independent, identifying that pair would yield a smaller triangle-free graph of chromatic number at least k. An induced subgraph would then have chromatic number exactly k. This proves the claimed three-edge path for nonadjacent endpoints. Applied to a two-edge path, the alternate three-edge path must have disjoint interior, since an intersection would create a triangle. Every chord of the resulting five-cycle creates a triangle. Counting its five two-edge paths establishes the claimed incidence inequality, and minimum degree at least k − 1 gives the stated numerical bound.

For a partition with independent combined neighbourhoods, a k-colouring of the extension restricts to a contradiction after replacing each apex-coloured original by its designated clone's colour. Every recoloured original has only unrecoloured neighbours, and its clone is adjacent to each of them. Contracting one block at a time as a separate comparison with the original graph yields |B| ≤ t + 1. Consequently r ≥ ⌈(h + t)/(t + 1)⌉ and the displayed AM–GM lower bound on the construction's overhead follows, including h = 1. This reasoning puts a cost on this particular construction and supplies no lower bound for the optimum gap. A suitable near-minimizing family is still missing.

The assessment is independent of authorship. It is an ordinary mathematical argument review with no Lean or official-checker evidence for either note and no external priority assessment.
