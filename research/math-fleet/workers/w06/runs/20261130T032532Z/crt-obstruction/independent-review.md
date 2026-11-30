# Independent review: progression obstruction for Erdős 396

**Verdict: the universal ordinary mathematical proof is correct. The Lean extension remains uncompiled.**

Reviewer: `/root/github_status`; author: `/root/crt_research`.

## Exact reviewed artifacts

- Full Lean draft SHA256: `3bb28ba81ef9d59092f47730996d4c3e40ea43e31227d2da151f3cd2b47dc739`
- Appended extension SHA256: `87ab47f4377a822cfb1bd8fe5e3399202e0096065646bad24722e976992db886`
- Ordinary proof notes SHA256: `34ca9b90d24340ac96c7720f40b1cf62b0e9a6c34efe2d851ec401991fdce3c8`
- Guard/axiom audit source SHA256: `20d2a002e7a087c7cc87d2246ae9e459c6627289ef0325c94734d7b737669cb4`

All hashes in `MANIFEST.json` match the current files. The first 2,705 bytes of the full draft are exactly the previously checked helper, SHA256 `8bb0aa7722e2546d59603209c8ff846363ed2d23f80d6ca705e7bd6c34ba6801`, Git blob `31845ce9df14ea89b6b1d3c8f93ad4651456651a`. I recomputed its Git blob hash and checked that the full draft is this unchanged prefix followed by the reviewed extension. Prior verification of the prefix does not certify the new theorems.

## Mathematical conclusion

For every positive modulus `A`, positive window length `L`, residue `a` and threshold `B`, there is an endpoint `n>B`, `n>=L`, with `n=a mod A`, for which `n(n-1)...(n-L+1)` does not divide `binomial(2n,n)`.

Choose a prime `q>max(B,2max(A,L))`. Since `q>A`, multiplication by `q` is invertible modulo `A`. Choose `t` in `1,...,A` with `qt=a mod A`, using `t=A` for the zero residue, and set `n=qt`.

The prime `q` divides the first descending factor exactly once and none of the remaining factors. Meanwhile `2t<q`, so doubling the base-`q` expansion `(t,0)` creates no carry. The binomial coefficient has `q`-valuation zero. This proves failed divisibility and the arbitrary-threshold assertion. The modulus-one, zero-residue and width-one boundary cases all work. Positive modulus and width are necessary.

Any predicate already established for every sufficiently large endpoint of that residue class is preserved at the constructed endpoint. In particular, payment of finitely many selected primes can coexist with failure at a fresh larger prime. The mixed CRT example's payment arguments for `2,3,5,7` are correct, including the exact exponent-two appearance at offset one for prime seven.

## Independent checks

I independently constructed 624 cases with `A=1,...,12`, every residue, and `L=1,...,8`. The construction used brute modular representative search, not the author's modular-inverse routine. For each case I computed the full descending product and `math.comb(2*n,n)` directly. Every asserted divisibility failure passed. I also checked the primality, endpoint multiplication, residue constraints and carry-free base-prime digits for all three large mixed-CRT examples.

The draft faithfully instantiates the older prime-power obstruction with `p=q`, `e=1`, `j=0`, `k=L-1`, `n=qt`. Its audit file includes four root-qualified statement guards and four axiom-print requests. No extra axioms, `sorry`, `admit`, unsafe declarations or native proof shortcuts were found. These are source-review findings; they do not establish that the pinned APIs or tactics compile.

## Scope

This resolves a specific method question: a fixed arithmetic progression, or a nonempty periodic union of such classes, cannot guarantee eventual global divisibility for all accepted endpoints. It does not exclude successful endpoints within a class, infinitely many successes, adaptive CRT arguments, or a carefully selected nonperiodic subset. It neither proves nor refutes Erdős 396 and closes no catalog obligation.

A guarded Lean run, actual allowed-axiom audit and preserved logs remain required before any kernel-checked claim. No compiler or official-checker execution is claimed in this review.
