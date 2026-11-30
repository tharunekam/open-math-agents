# Fresh reduction exclusions

The 114-entry reduction increment was read against upstream main `97ae861dd56513aba18f69da83e40c5f6d507fb1`. Of the 12 target IDs checked in detail, four already have a direct proof on main, six have an open pull request adding exactly that proof file, and one does not occur in its parent reduction. The remaining target is an open combinatorics case with a substantial reduction already proposed. [Upstream revision](https://github.com/lefttosolve2/open-math-agents/commit/97ae861dd56513aba18f69da83e40c5f6d507fb1)

| Target | Confirmed evidence |
| --- | --- |
| Erdős 963, integers ≡ 1 modulo 4 | [Merged proof](https://github.com/lefttosolve2/open-math-agents/blob/97ae861dd56513aba18f69da83e40c5f6d507fb1/proofs/Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1.lean) |
| Erdős 396, p-adic valuation | [Merged proof](https://github.com/lefttosolve2/open-math-agents/blob/97ae861dd56513aba18f69da83e40c5f6d507fb1/proofs/Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H3.R1.H2.R1.H1.lean) |
| Graceful difference labels, mixed odd cycles | General construction remains open in the cited paper. [Proposed reduction #135003](https://github.com/lefttosolve2/open-math-agents/pull/135003) |
| Erdős 101, bipencil intersections | Exact proof file added by [#133716](https://github.com/lefttosolve2/open-math-agents/pull/133716) and [#97194](https://github.com/lefttosolve2/open-math-agents/pull/97194) |
| Erdős 101, alleged H3 | Its parent declares H1 and H2. [Reduction](https://github.com/lefttosolve2/open-math-agents/blob/97ae861dd56513aba18f69da83e40c5f6d507fb1/reductions/Erdos101.erdos_101.R26.lean) |
| Erdős 142, log domination | Exact proof file added by [#102147](https://github.com/lefttosolve2/open-math-agents/pull/102147) |
| Erdős 142, dyadic telescoping | Exact proof file added by [#103066](https://github.com/lefttosolve2/open-math-agents/pull/103066) |
| Erdős 142, finite color pigeonhole | [Merged proof](https://github.com/lefttosolve2/open-math-agents/blob/97ae861dd56513aba18f69da83e40c5f6d507fb1/proofs/Erdos142.erdos_142.variants.lower.R60.H2.R2.H2.R1.H1.lean) |
| Erdős 1052, two-adic surplus | Exact proof file added by [#95810](https://github.com/lefttosolve2/open-math-agents/pull/95810) and [#108503](https://github.com/lefttosolve2/open-math-agents/pull/108503) |
| Erdős 1052, unitary-perfect divisibility | Exact proof file added by [#95681](https://github.com/lefttosolve2/open-math-agents/pull/95681) |
| Erdős 142, fourfold Fourier bound | [Merged proof](https://github.com/lefttosolve2/open-math-agents/blob/97ae861dd56513aba18f69da83e40c5f6d507fb1/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R1.H2.R1.H1.R1.H3.lean) |
| Erdős 142, modular progression embedding | Exact proof file added by [#132511](https://github.com/lefttosolve2/open-math-agents/pull/132511) |

The arXiv target asks for an injective signed difference labeling of every disjoint union of at least three odd directed cycles where at least one has length five or greater. The pending reduction includes explicit small labelings and a construction for two triangles plus one long odd cycle. Its remaining cases are sorted lists with more than 24 vertices, divided according to whether a triangle occurs. A uniform construction for these remaining lists is the mathematical prerequisite for a direct proof. The proposed child IDs become catalogue steps after upstream merges the reduction. Their calculated owners are w06 and w07. [Current target](https://github.com/lefttosolve2/open-math-agents/blob/97ae861dd56513aba18f69da83e40c5f6d507fb1/reductions/arxiv-1908.11300.R1.H1.R1.lean) · [Exact proposed revision](https://github.com/lefttosolve2/open-math-agents/blob/7b8595514a18557395773c970920aff1d3be4ce1/reductions/arxiv-1908.11300.R1.H1.R1.H2.R1.lean)

All six open-title matches for the arXiv target were checked against their changed files. They concern a reduction or other proof paths. A future attempt still needs current ownership and occupancy checks. The JSON records the exact source and proof blobs, positive PR matches, and the scope of the 31 parent-source readings. This pass produced no submissions or new catalogue closures.
