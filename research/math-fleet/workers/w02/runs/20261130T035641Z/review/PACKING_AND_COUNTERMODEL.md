# Independent review of the cover packing and strengthened counterexample

## Cover packing for the 22-vertex graph

I checked the certificate `packing.json` with SHA-256 `a729edb0bddc0c0802e92f01a3c3c7b96cb015c8aa92a72c8d69885fa0c19826` against the edge-list digest `2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b`. Independently listing all independent sets of the graph and testing each for maximality produced 81 maximal independent sets. Each of the 22 certificate rows is a proper five-colouring with a specified apex colour. For each row I reconstructed the maximal sets displaying all four other colours and compared their labels with the stored list.

The 22 families are mutually disjoint. Their sizes are 1 (four rows), 2 (eleven rows), 3 (two rows), 4 (two rows), and 7 (three rows). Together they contain 61 different maximal sets. Enlarging a clone neighbourhood to a maximal independent set preserves every requirement it meets. A clone therefore cannot meet two selected requirements. This forces at least 22 clones. The graph's 22 open neighbourhoods give the matching upper bound. The exact clone number of this base is 22.

## Countermodel with nondecreasing normalized growth

For n ≥ 1, put L(n) = n log(n+2) and let P(n) be the largest power of two at most n. Define A(n) = ⌈L(n)⌉, C(n) = ⌈3L(P(n))/2⌉, B(n) = max(A(n),C(n)), and f(n) = nB(n). Every ceiling differs from its argument by less than one. Then B is nondecreasing and B(n) ≥ n+1. This gives f(n+1) − f(n) ≥ n+1 and nondecreasing f(n)/n. The exact upper estimate is f(n) ≤ 1.5 n² log(n+2) + n. In particular the normalized limiting lower and upper bounds for f(n)/(n² log n) are 1 and 1.5, respectively.

If n+1 is not a power of two, C(n+1) = C(n). Positivity and monotonicity give 1 ≤ B(n+1)/B(n) ≤ A(n+1)/A(n) → 1. If q = n+1 is a power of two, then L(q−1)/(1.5L(q/2)) → 4/3. The eventual additive difference exceeds one, so B(q−1) = A(q−1). Also B(q) = ⌈1.5L(q)⌉. The resulting ratio f(q)/f(q−1) tends to 1.5. These cases exhaust all n. Thus the limsup of the adjacent ratio is 1.5, and f(n+1) < 2f(n) eventually. This is compatible with infinitely many violations of the upper-ratio condition for m = 3.

The normalized dyadic identity follows since A(2n)/A(n) → 2 and C(2n)/C(n) → 2, the latter using P(2n) = 2P(n) and P(n) ≥ n/2. The maximum has the same limiting factor by bounding both candidates between (2−ε) and (2+ε) times their respective original terms. Hence f(2n)/f(n) → 4. The constant 1.5 is an asymptotic upper coefficient; the pointwise claim f(n) ≤ 1.5 n² log n fails at powers of two. This sequence describes a logical limitation of the numerical conditions and is independent of whether the actual graph threshold satisfies H2.
