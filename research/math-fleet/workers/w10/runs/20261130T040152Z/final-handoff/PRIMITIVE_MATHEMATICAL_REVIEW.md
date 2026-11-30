# Independent review of the catalogue primitive reduction

## Decision and reviewed boundary

The ordinary homogeneity, primitive convolution, squarefree-support restriction,
formal generating-function identity, and integer transforms are correct within
the stated normalization. They give a concrete sufficient sign target. They do
not prove that target or the catalogue's general nonnegativity assertion.

Reviewed packet manifest SHA256:
`1680ef876ea3a32bfa8bff1becf9296365ffe068108ae76873a704c1d3242867`.
Reviewed proof SHA256:
`47d5cc416095256b2c0d6417010b2ca00dbff19ff09c58252c495cdace693556`.
The author packet is frozen; this review adds no Lean declaration.

## Mathematical checks

For a partition obtained by multiplying all parts of a partition of m by g,
every nonzero divisor contribution has g dividing d. Substituting d=g*d'
preserves all quotients entering the Euler exponents and contributes exactly
the factor 1/g from the divisor weight. The remaining divisor range is

\[
M_{gm}/g=M_m\prod_{m<p\le gm}p.
\]

The added primes exceed every part of the smaller partition and are coprime
to its original divisor range. An added squarefree divisor therefore changes
all relevant Mobius exponents by one common sign. The complete symmetric pair
of Euler products is invariant under that sign change. Its divisor weights
sum to the product of (1+1/p), exactly canceled by the change in normalization.
This establishes the per-partition identity, including its factor 1/g, without
an arbitrary-modulus or positivity assumption.

Partition gcd classes are disjoint and exhaustive. Summing the identity over
each class gives e_n=sum_{g|n} a_(n/g)/g. Multiplication by n reduces its inverse
to ordinary divisor-sum Mobius inversion. The formal logarithmic identity
uses the same finite divisor set in every coefficient; it needs no analytic
convergence assertion.

For a nonzero Euler-partition term, each quotient d/j must be squarefree.
Their least common multiple equals d/G, where G is the gcd of the parts.
Consequently L/G is squarefree, with L their least common multiple. When G=1,
all parts are squarefree. This restricts the support but leaves signed terms:
at degree three the (2,1) partition contributes -1/3 and (1,1,1) contributes
1/2. Termwise positivity is not being substituted for the unresolved sum.

With Q_n=product_{p<=n}(p+1), each Q_n/Q_m for m dividing n is a positive
integer. The reviewed formulas

\[
A_n=\sum_{g\mid n}\mu(g)\frac{Q_n}{Q_{n/g}}b_{n/g},
\qquad
b_n=\sum_{g\mid n}\frac{Q_n}{Q_{n/g}}A_{n/g}
\]

therefore imply integrality of A_n from the separately checked integrality of
b_n, and would imply nonnegativity of b_n if every A_n were nonnegative.
The converse sign implication does not follow from the signed inverse.

The zero values at degree one are confined to the normalized symmetric-series
extension. They are not a claim about the literal catalogue formula at its
excluded endpoint. At a prime index, a_p=e_p, so the prime-index difficulty
remains. Positivity for moduli with few prime factors is a different result
and cannot be substituted for positivity at a large prime-power index.

The positive ordinary Euler all-even block at degree 14 and the earlier
negative logarithmic all-even block concern different expansions. The proof
keeps them separate; their different values are consistent.

## Exact arithmetic and source binding

The input certificate was independently fetched from immutable commit
`cc574d7f96c489e1baa4f93555c774268323b32c` in the selected repository.
Its content exactly matches the included input, with Git blob
`b19d85024213bdd4189a8416df292bd6d7250ef4` and SHA256
`a9ed376a88c570ad263cc58859b5ac36074f6a6efc1b67801de3eb3f5fc97692`.

An independent calculation used the triangular recurrence
a_n=e_n-sum_{d|n,d<n}(d/n)*a_d, rather than executing the author's Mobius
transform script. All 13 existing rows for degrees 2 through 14 agree,
including both scaled integer sequences. The original coefficient values
were not recomputed and no range was extended. The accompanying
`PRIMITIVE_ARITHMETIC_REVIEW.json` records these exact checks.

## Handoff

The remaining sufficient assertion is A_n>=0 for every n>=2, across the
complete primitive squarefree-part sum. The existing positive rows are
bounded evidence only. The exact original obligation remains the sign of
the catalogue coefficient, and a different proof of that obligation would
also suffice. No general sign theorem, complete catalogue acceptance,
historical novelty, or new native-kernel result is claimed here.
