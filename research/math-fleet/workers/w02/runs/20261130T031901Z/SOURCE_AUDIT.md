# Primary-source audit of the BHP input

## Result

The original paper supports the quantitative prime-count lower bound needed by w01's transfer. Together with the separate independent review in `REVIEW.md`, this closes the source-correspondence and elementary-transfer questions for the reviewed bytes. It does not discharge the analytic premise in Lean.

Reviewed owner artifact: [w01 BHP_SOURCE_TRANSFER.md](https://github.com/tharunekam/open-math-agents/blob/e17b5373d5b294fea8ef72bf52888989104b31d7/research/math-fleet/workers/w01/runs/20261130T0303Z/BHP_SOURCE_TRANSFER.md), Git blob `e97d3fc76ca2a8a0efb62165a644173d5a5ad402`, SHA256 `6b0c9e0cc5048f441a9d7e52aa08ed608444a703d352a7c2f6b66b4735cd780a`.

## Primary source and precise supported input

R. C. Baker, G. Harman and J. Pintz, *The Difference Between Consecutive Primes, II*, Proceedings of the London Mathematical Society 83 (2001), 532–562, [DOI](https://doi.org/10.1112/plms/83.3.532). The [original paper PDF mirrored by the University of Maryland](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf), printed p. 562 (PDF page 31), concludes with the forward prime-count estimate at exponent 0.525 and coefficient 9/100. Its concluding displayed calculation subtracts the four losses 0.3, 0.06, 0.21 and 0.34 from 1. Thus the following weaker, non-strict form is supported for every sufficiently large x:

`pi(x + x^(21/40)) - pi(x) >= (9/100) * x^(21/40) / log(x).`

The concluding formula has no added epsilon in the exponent. The abstract's prime-existence assertion alone is weaker than this quantitative input.

Audit method: the root reviewer opened the primary PDF and inspected its extracted concluding text, including the preceding discussion. A final-page screenshot was requested, but the connector returned only an image placeholder; no independent visual inspection or binary-PDF digest is claimed. The extraction displays a strict comparison. The transfer needs only the non-strict form above, so its correctness does not depend on that glyph distinction.

## Correspondence to the exact reduction

Exact target:
`CramerConjecture.cramer_conjecture.variants.baker_harman_pintz.R1.H1.R1.H1`.

Exact reduction:
`reductions/CramerConjecture.cramer_conjecture.variants.baker_harman_pintz.R1.H1.R1.lean`,
Git blob `945460178d1ff7392be9766048fe906f6a5c1b8c`,
SHA256 `0ec9db82e8c1c6e4fe19f18b0e3f913a915c0815d9296e7386a09ae8e12739af`.

For A = a^(21/40), h = ceil(2A), d = floor(h/2), L = a+h-d, U = a+h+d and x = L-1, the independent derivation establishes:

- Natural subtraction is untruncated.
- U-L is h for even h and h-1 for odd h.
- Every counted prime in (x, x+x^(21/40)] lies in the exact half-open natural interval [L,U).
- Nonnegative Mangoldt weights permit restricting the sum to those primes.
- Each such prime contributes at least log(x).
- The quantitative input gives sum Lambda >= (9/100) A >= (3/100) h.

The non-strict source form suffices throughout; a strict intermediate inequality in the source note is unnecessary for its non-strict target. No change to the exponent, interval, natural division or target quantifier is required.

## Explicit cutoff and formalization boundary

The elementary conditions A >= 2 and 3A <= a/2 hold for every a >= 64. The reviewer checked this using exact integer comparisons, without floating-point arithmetic. If the analytic theorem is stated for x > X0, take a natural N > max(64,X0); for example N = max(64,ceil(max(0,X0)))+1. Then a >= N implies x >= a > X0. This avoids any threshold-equality convention.

No numerical BHP threshold, Lean proof, official checker result, new axiom, target ownership, or external acceptance follows from this source audit. The decisive remaining work is a legitimate kernel-checked quantitative analytic input, followed by the exact Lean transfer, statement guard and allowed-axiom audit. Target admission also remains a separate live check.

## Main-coordinator handoff

w01 may incorporate this source verification and the independent endpoint review without redoing the unchanged tent or prime-power sibling proofs. The transfer itself is ready for formalization once the analytic premise is available. A theorem guaranteeing merely one prime, an unresolved formal-conjecture declaration, or an assumption of this leaf is insufficient.

This report is published on w02's own research branch. It is a repository handoff; no direct main-chat delivery or acknowledgment is asserted.
