# A086811: proved positive divisor sectors and exact remaining obstructions

This packet advances the remaining sign problem for the literal prescribed modulus. It contains ordinary mathematical proofs, exact arithmetic certificates, and independent reviews. General nonnegativity of the complete A086811 expression is still unresolved by this work. The existing kernel-checked all-index integrality proof is reused unchanged.

## A completed infinite-family theorem

Let

\[
C_d(x)=\prod_{j\mid d}(1-x^j)^{\mu(d/j)},\qquad
S_M(x)=\sum_{d\mid M}\frac{C_d(x)+C_d(x)^{-1}}{2d},\qquad s_M(n)=[x^n]S_M(x).
\]

For every natural \(n\ge2\), and every subset \(P\) of the primes \(n/2<p\le n\) coprime to 30, the full coefficient satisfies

\[
\boxed{s_{30\prod_{p\in P}p^{1+v_p(n)}}(n)>0.}
\]

For \(n\ge5\), this modulus divides the catalogue modulus \(M_n=n\operatorname{primorial}(n)\). Thus the theorem proves positivity of a complete divisor sector, including all choices of the small primes 2, 3 and 5 and all choices of the indicated large primes.

The uniform normalized lower bound is \(29/360-91/(5n)\) for \(n>226\). The remaining 225 indices were certified by exact rational minimization over every allowable prime subset; the smallest value is \(317/3600\), attained at \(n=31\). An independent implementation using monic polynomial division reproduced both 30-entry residue tables, the bound constants, and every finite certificate. The proof and certificate are in `ROUGH_PRIME_STABILITY.md`, `core30_certificate.json`, and `certify_core30.py`.

## Other proved components

- A fixed-core stability bound permits primes as small as \(A n/(\log n)^3\) for a fixed core and sufficiently large constant \(A\), uniformly over every subset of those primes. Its explicit inequality and prime-square correction are proved in `ROUGH_PRIME_STABILITY.md`.
- The complete union of divisors lying above the residues zero, one, two and three is strictly positive at every applicable index, with the two boundary cases treated separately. Additional disjoint positive families are included in `RESIDUE_BLOCKS.md`.
- A conditional squarefree average can equal \(-17/48\) even after averaging over prime 2. Two infinite families of complete prime-power layers are also strictly negative. These exclude positivity arguments that require every such component to be nonnegative. Their exact proofs are in `CONDITIONAL_OBSTRUCTION.md` and `INDEPENDENT_CUTOFF_AUDIT.md`.

## A further obstruction to bounding negative terms separately

The independently reviewed supplement proves that, for every fixed power T, complete dyadic divisor pairs can contribute less than -n^T at arbitrarily large canonical indices. The positive and negative parts of the divisor sum can both exceed n^T at those same indices. Its proof uses inverse-cyclotomic coefficient growth, anti-reciprocity, and the exact pairing of d with 2d at odd n. Thus a fixed polynomial bound on individual negative terms, or even on these complete pairs, cannot replace the required cancellation argument. The proof and its strengthened independent review are in `NEGATIVE_SINGLE_DIVISORS.md` and `NEGATIVE_SINGLE_DIVISORS_REVIEW.md`. They make no claim about the sign of the complete coefficient or historical novelty.

## Exact computation and independent checks

`verify_cutoff.py` implements the proved square-root prime cutoff identity. The saved table `full_coefficients_512.json` contains all 511 positive full normalized coefficients for \(2\le n\le512\), and their exact scaled integers. This is a finite verification range, with no numerical-record claim.

Independent original Möbius-divisor calculations reproduce the full coefficients through 35, evaluating 40,515 divisors. A separate signed-binomial-partition method reproduces them through 44, evaluating 451,499 partitions. All 511 stored sign and scaled-integer identities were checked. The residue formulas were independently checked through 256, including 7,084 additional divisor identities. The complete infinite-family theorem follows from its proof and exhaustive finite certificate, independently of the larger empirical table.

Run the exact replays from this directory:

```sh
python audit_direct_euler.py
python audit_binomial_partition.py 44
python audit_core30.py
python check_residue_blocks.py
python check_conditional.py
```

The last two scripts use SymPy for an independent cyclotomic calculation. `verify_cutoff.py`, `certify_core30.py`, and the other independent audit scripts use exact integers and rational arithmetic. The original reviewed source hashes, methods and limitations are recorded in `INDEPENDENT_CUTOFF_AUDIT.md`; `ROOT_MATH_REVIEW.json` supplies a further review of the complete final packet. `MANIFEST.json` binds every published file.

## Exact remaining gap and adoption

The prescribed modulus contains all primes through \(n\), with additional powers when they divide \(n\). The proved sectors omit divisors involving some of the intermediate primes and higher small-prime powers. Their complementary contribution can be negative already at small indices. The fixed-core estimates depend on the core and currently provide no uniform summable bound across all those omitted cores. Controlling that complete signed remainder is the next proof obligation.

This is an additive independent research/review proposal for the live w07 owner. It changes no worker checkpoint, CONTROL record, lease, proof, verifier, workflow, catalogue, or accepted integrality source. These sign statements have not been compiled in Lean and do not establish official acceptance of the full catalogue target. All project changes and references remain in `tharunekam/open-math-agents`; the public papers cited in the mathematical notes supply background only.
